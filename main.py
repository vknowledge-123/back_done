
from __future__ import annotations

import os
import json
import tempfile
import logging
from datetime import datetime, date
from pathlib import Path
from typing import Any, Dict, List, Optional, Literal

import redis.asyncio as redis
from fastapi import FastAPI, HTTPException, Query
from fastapi.responses import FileResponse, HTMLResponse, JSONResponse
from fastapi.middleware.cors import CORSMiddleware
from pydantic import BaseModel, Field

from backtest_engine import run_backtest, DhanSession
from stock_index_mapping import STOCK_INDEX_MAPPING  # dict: symbol -> index/sector

# -------------------------------------------------
# Logging
# -------------------------------------------------
logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [MAIN] %(message)s",
    datefmt="%Y-%m-%d %H:%M:%S",
)
logger = logging.getLogger("main")

# -------------------------------------------------
# Paths
# -------------------------------------------------
BASE_DIR = Path(__file__).resolve().parent
DATA_DIR = BASE_DIR / "data"
DATA_DIR.mkdir(exist_ok=True)

INDEX_HTML = BASE_DIR / "index.html"
SESSION_FILE = DATA_DIR / "session.json"

# Symbol JSON candidates (optional)
SYMBOLS_FILE_CANDIDATES = [
    BASE_DIR / "nse_eq_instruments.json",
    BASE_DIR / "symbols.json",
    DATA_DIR / "nse_eq_instruments.json",
    DATA_DIR / "symbols.json",
]

# Mapping fallback (keys only)
DEFAULT_SYMBOLS = sorted({str(k).strip().upper() for k in STOCK_INDEX_MAPPING.keys() if str(k).strip()})

# -------------------------------------------------
# Redis
# -------------------------------------------------
REDIS_URL = os.getenv("REDIS_URL", "redis://127.0.0.1:6379/0")
SESSION_KEY = "dhan:session:active"


def _redis() -> redis.Redis:
    return redis.from_url(REDIS_URL, decode_responses=False)


# -------------------------------------------------
# Models
# -------------------------------------------------
class SessionIn(BaseModel):
    client_id: str = Field(..., min_length=1)
    access_token: str = Field(..., min_length=1)


class BacktestIn(BaseModel):
    start_date: str
    end_date: str
    symbols: List[str]

    # Optional params supported by your backtest_engine (from File 1)
    force_refresh: bool = False
    vol_sma_days: int = 20
    vol_mult_min: float = 0.0  # 0 disables daily vol filter


# -------------------------------------------------
# Helpers
# -------------------------------------------------
def _today_str() -> str:
    return date.today().isoformat()


def _read_json(path: Path) -> Any:
    with open(path, "r", encoding="utf-8") as f:
        return json.load(f)


def _atomic_write_json(path: Path, payload: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path: Optional[str] = None
    try:
        with tempfile.NamedTemporaryFile("w", delete=False, encoding="utf-8", dir=str(path.parent)) as tf:
            json.dump(payload, tf, ensure_ascii=False, indent=2)
            tf.flush()
            os.fsync(tf.fileno())
            tmp_path = tf.name
        os.replace(tmp_path, path)
    finally:
        if tmp_path and os.path.exists(tmp_path):
            try:
                os.remove(tmp_path)
            except Exception:
                pass


def _json_loads(b: Optional[bytes]) -> Any:
    if not b:
        return None
    try:
        return json.loads(b.decode("utf-8"))
    except Exception:
        return None


def _json_dumps(obj: Any) -> bytes:
    return json.dumps(obj, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def _mapping_symbols() -> List[str]:
    return DEFAULT_SYMBOLS


def _load_symbols_from_file() -> List[str]:
    sym_path = next((p for p in SYMBOLS_FILE_CANDIDATES if p.exists()), None)
    if not sym_path:
        return []

    data = _read_json(sym_path)
    symbols: List[str] = []

    if isinstance(data, dict):
        # { "symbols": [...] }
        if isinstance(data.get("symbols"), list):
            symbols = [str(x).upper() for x in data["symbols"] if str(x).strip()]

        # { "data": [ {...}, {...} ] }  (some dumps use this)
        elif isinstance(data.get("data"), list):
            for row in data["data"]:
                if isinstance(row, dict):
                    s = row.get("symbol") or row.get("tradingsymbol") or row.get("name")
                    if s:
                        symbols.append(str(s).upper())

        else:
            # dict of dicts OR keys-as-symbols
            for k, v in data.items():
                if isinstance(v, dict):
                    s = v.get("symbol") or v.get("tradingsymbol") or v.get("name")
                    if s:
                        symbols.append(str(s).upper())
                elif isinstance(k, str) and k.strip():
                    symbols.append(k.upper())

    elif isinstance(data, list):
        # ["TCS", "INFY"] OR [{"symbol":"TCS"}] OR [{"tradingsymbol":"TCS"}]
        for row in data:
            if isinstance(row, str) and row.strip():
                symbols.append(row.upper())
            elif isinstance(row, dict):
                s = row.get("symbol") or row.get("tradingsymbol") or row.get("name")
                if s:
                    symbols.append(str(s).upper())

    # unique + sorted
    return sorted({s for s in symbols if s})


async def _get_session() -> Dict[str, Any]:
    """
    Session source priority:
    1) Redis (SESSION_KEY)
    2) data/session.json (backup)
    """
    # Try Redis first
    try:
        r = _redis()
        blob = await r.get(SESSION_KEY)
        obj = _json_loads(blob)
        if isinstance(obj, dict) and obj.get("client_id") and obj.get("access_token"):
            return obj
    except Exception as e:
        logger.warning(f"Redis session read failed, falling back to file: {e}")

    # Fallback to file
    if not SESSION_FILE.exists():
        return {}
    try:
        obj = _read_json(SESSION_FILE)
        return obj if isinstance(obj, dict) else {}
    except Exception as e:
        logger.warning(f"File session read error: {e}")
        return {}


async def _set_session(client_id: str, access_token: str) -> None:
    payload = {
        "day": _today_str(),
        "client_id": client_id,
        "access_token": access_token,
        "saved_at": datetime.now().isoformat(timespec="seconds"),
    }

    # Write Redis (best-effort)
    try:
        r = _redis()
        await r.set(SESSION_KEY, _json_dumps(payload))
    except Exception as e:
        logger.warning(f"Redis session write failed, using file only: {e}")

    # Always write backup file (atomic)
    _atomic_write_json(SESSION_FILE, payload)


# -------------------------------------------------
# FastAPI App
# -------------------------------------------------
app = FastAPI(title="Dhan 1m Breakout Backtester (Merged)")

app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"],
    allow_credentials=True,
    allow_methods=["*"],
    allow_headers=["*"],
)


@app.get("/", response_class=HTMLResponse)
async def home():
    if INDEX_HTML.exists():
        return FileResponse(str(INDEX_HTML))
    return HTMLResponse("<h3>index.html not found next to main.py</h3>", status_code=404)


@app.get("/api/symbols")
async def api_symbols(
    source: Literal["auto", "file", "mapping"] = Query("auto", description="auto=file if exists else mapping"),
) -> JSONResponse:
    """
    - auto: use JSON file if present else mapping keys
    - file: only from JSON file (can be empty if no file)
    - mapping: only from STOCK_INDEX_MAPPING keys
    """
    try:
        if source == "mapping":
            syms = _mapping_symbols()
        elif source == "file":
            syms = _load_symbols_from_file()
        else:  # auto
            syms = _load_symbols_from_file() or _mapping_symbols()

        return JSONResponse({"symbols": syms, "source": source})
    except Exception as e:
        logger.exception("symbols error")
        raise HTTPException(status_code=500, detail=f"symbols error: {e}")


@app.get("/api/session")
async def api_session_get() -> JSONResponse:
    sess = await _get_session()
    if sess and sess.get("client_id") and sess.get("access_token"):
        return JSONResponse({"ok": True, "client_id": sess.get("client_id", "")})
    return JSONResponse({"ok": False})


@app.post("/api/session")
async def api_session_set(body: SessionIn) -> JSONResponse:
    client_id = body.client_id.strip()
    access_token = body.access_token.strip()
    if not client_id or not access_token:
        raise HTTPException(status_code=400, detail="client_id and access_token required")

    await _set_session(client_id, access_token)
    return JSONResponse({"ok": True})


@app.post("/api/backtest")
async def api_backtest(body: BacktestIn) -> JSONResponse:
    # Validate dates
    start_s = body.start_date.strip()
    end_s = body.end_date.strip()

    try:
        start_d = date.fromisoformat(start_s)
        end_d = date.fromisoformat(end_s)
    except Exception:
        raise HTTPException(status_code=400, detail="Invalid date format. Use YYYY-MM-DD.")

    if end_d < start_d:
        raise HTTPException(status_code=400, detail="end_date must be >= start_date")

    # Session
    sess = await _get_session()
    if not sess or not sess.get("client_id") or not sess.get("access_token"):
        raise HTTPException(status_code=401, detail="No Dhan session. Save credentials first.")

    session = DhanSession(client_id=str(sess["client_id"]), access_token=str(sess["access_token"]))

    # Normalize symbols (unique, keep order)
    syms: List[str] = []
    for s in body.symbols or []:
        if not s:
            continue
        syms.append(str(s).strip().upper())
    syms = list(dict.fromkeys(syms))

    if not syms:
        raise HTTPException(status_code=400, detail="symbols list required")

    # Redis required for engine cache (File 1 signature)
    r = _redis()
    try:
        await r.ping()
    except Exception as e:
        raise HTTPException(status_code=500, detail=f"Redis not reachable for backtest engine: {e}")

    out = await run_backtest(
        r=r,
        session=session,
        symbols=syms,
        start_d=start_d,
        end_d=end_d,
        force_refresh=bool(body.force_refresh),
        vol_sma_days=int(body.vol_sma_days),
        vol_mult_min=float(body.vol_mult_min),
    )
    return JSONResponse(out)
