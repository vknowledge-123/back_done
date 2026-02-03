# backtest_engine.py
# Dhan 1m Breakout/Breakdown Backtester Engine
# + FULL trade simulation: Entry/Exit/Trailing SL/PnL + Entry/Exit time
#
# Fixes included (as in your pasted version):
# - ✅ Stockwise SL was blank: emit `sl` (initial SL) + `tr_sl` (final/trailing SL)
# - ✅ "Volume SMA" value: compute 1875-window intraday volume SMA at signal candle even if entry_logic doesn't provide it
# - ✅ Rename outputs: `volume_sma` and `volume_multiplier` (keeps old keys too for compatibility)
# - ✅ Exit reason: if SL hit after SL moved by trailing => "TRSL"
# - ✅ Adds `capital_used` per trade = entry * qty (for Datewise total capital)
# - ✅ Replace report/trades `pct_change` with breakout-time PDH-PDL% (previous day range%)
# - ✅ Keep old "after breakout follow-through %" as `pct_after_break`
# - ✅ entry_time + trade.entry_dt use actual entry_dt (not signal_dt)
#
# NEW FIX (your latest request):
# - ✅ Entry आधी exit/SL लागणे stop:
#     1) Trade simulation STARTS from actual entry candle (entry_dt) — not from signal candle
#     2) Safety guard: entry_dt च्या आधीचे candles trade update करत नाहीत
#
from __future__ import annotations

import asyncio
import csv
import hashlib
import io
import json
import logging
import math
import os
import time
import zlib
from collections import defaultdict, deque
from dataclasses import dataclass
from datetime import date, datetime, timedelta, timezone
from typing import Any, Dict, List, Optional, Tuple, Set

import httpx
from fastapi import HTTPException

logger = logging.getLogger("dhan_backtest_engine")

# ============================================================
# TIMEZONE (IST) — Python 3.8 compatible (no zoneinfo required)
# ============================================================
TZ = timezone(timedelta(hours=5, minutes=30), name="IST")

# ============================================================
# CONFIG
# ============================================================
DHAN_BASE_URL = "https://api.dhan.co/v2"

INSTRUMENT_CSV_COMPACT = "https://images.dhan.co/api-data/api-scrip-master.csv"
INSTRUMENT_CSV_DETAILED = "https://images.dhan.co/api-data/api-scrip-master-detailed.csv"
DHAN_INSTRUMENT_URLS = [INSTRUMENT_CSV_DETAILED, INSTRUMENT_CSV_COMPACT]

INSTRUMENT_MAP_KEY = "dhan:instruments:nse_eq:v5"

CACHE_TTL_INSTRUMENTS_SEC = 7 * 24 * 3600
CACHE_TTL_DAILY_SEC = 180 * 24 * 3600
CACHE_TTL_INTRADAY_SEC = 180 * 24 * 3600

DATA_API_RPS = 10

DEFAULT_VOL_SMA_DAYS = 20
DEFAULT_VOL_MULT_MIN = 1.0

MARKET_OPEN = "09:15:00"
MARKET_CLOSE = "15:30:00"

VOL_SMA_1875_WINDOW = 1875

REQUIRE_OPEN_LOW_BELOW_PDH = True

# filters (env configurable)
PDH_PDL_MAX_GAP_PCT = float(os.getenv("PDH_PDL_MAX_GAP_PCT", "10.0"))
EARLY_CANDLES_N = int(os.getenv("EARLY_CANDLES_N", "375"))  # controls "first N candles"
EARLY_VOL_MULT_MIN = float(os.getenv("EARLY_VOL_MULT_MIN", "1.0"))

# Trade simulation config
PER_TRADE_RISK_RS = float(os.getenv("PER_TRADE_RISK_RS", "1000"))
RR_VAL = float(os.getenv("RR_VAL", "10.0"))               # 1:10
TSL_RATIO = float(os.getenv("TSL_RATIO", "1.5"))          # 1:1.5 trigger
EXIT_BUFFER_PCT = float(os.getenv("EXIT_BUFFER_PCT", "0.0001"))
MAX_SL_PCT = float(os.getenv("MAX_SL_PCT", "0.5"))        # 0.5%

# Dot-candle filter
DOT_CANDLE_VOL_MAX = float(os.getenv("DOT_CANDLE_VOL_MAX", "200"))
DOT_CANDLE_MAX_PCT = float(os.getenv("DOT_CANDLE_MAX_PCT", "80"))
DOT_CANDLE_FILTER_ENABLED = os.getenv("DOT_CANDLE_FILTER_ENABLED", "1").strip() not in ("0", "false", "False", "no", "NO")

# ============================================================
# ENTRY LOGIC (external file)
# ============================================================
try:
    from entry_logic import BreakoutEntryLogic, EntryConfig  # type: ignore
except Exception:
    BreakoutEntryLogic = None  # type: ignore
    EntryConfig = None  # type: ignore

# ============================================================
# UTILS
# ============================================================
def zlib_json_dumps(obj: Any) -> bytes:
    raw = json.dumps(obj, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return zlib.compress(raw, level=6)


def zlib_json_loads(blob: Optional[bytes]) -> Any:
    if not blob:
        return None
    raw = zlib.decompress(blob)
    return json.loads(raw.decode("utf-8"))


def norm_symbol(sym: str) -> str:
    return sym.strip().upper().replace(" ", "").replace("&", "").replace("-", "").replace(".", "")


def md5_key(*parts: str) -> str:
    h = hashlib.md5()
    for p in parts:
        h.update(p.encode("utf-8"))
        h.update(b"|")
    return h.hexdigest()


def cache_key(prefix: str, security_id: str, from_s: str, to_s: str, extra: str = "") -> str:
    h = md5_key(prefix, security_id, from_s, to_s, extra)
    return f"dhan:cache:{prefix}:{security_id}:{h}"


def safe_float(x: Any, default: float = 0.0) -> float:
    try:
        v = float(x)
        if not math.isfinite(v):
            return default
        return v
    except Exception:
        return default


def safe_round(x: Any, nd: int = 4, default: float = 0.0) -> float:
    v = safe_float(x, default=default)
    try:
        return round(v, nd)
    except Exception:
        return round(default, nd)


def compute_volume_sma(volumes: List[float]) -> float:
    if not volumes:
        return 0.0
    return sum(volumes) / len(volumes)


def market_dt(d: date, hhmmss: str) -> datetime:
    t = datetime.strptime(hhmmss, "%H:%M:%S").time()
    return datetime.combine(d, t, tzinfo=TZ)


def candle_size_pct(cndl: dict) -> float:
    o = safe_float(cndl.get("open"), 0.0)
    h = safe_float(cndl.get("high"), 0.0)
    l = safe_float(cndl.get("low"), 0.0)
    if o == 0:
        return 0.0
    return ((h - l) / o) * 100.0


# ✅ NEW: entry_dt च्या candle index साठी helper
def find_first_candle_index_at_or_after(candles: List[dict], dt0: datetime) -> Optional[int]:
    for i, c in enumerate(candles):
        cdt = c.get("_dt")
        if isinstance(cdt, datetime) and cdt >= dt0:
            return i
    return None


# ============================================================
# RATE LIMITER
# ============================================================
class AsyncRateLimiter:
    def __init__(self, rate_per_sec: int):
        self.rate = max(1, int(rate_per_sec))
        self._lock = asyncio.Lock()
        self._hits = deque()

    async def acquire(self) -> None:
        while True:
            async with self._lock:
                now = time.monotonic()
                while self._hits and (now - self._hits[0]) >= 1.0:
                    self._hits.popleft()

                if len(self._hits) < self.rate:
                    self._hits.append(now)
                    return

                wait_for = 1.0 - (now - self._hits[0])
            await asyncio.sleep(max(0.001, wait_for))


# ============================================================
# DHAN CLIENT
# ============================================================
@dataclass
class DhanSession:
    client_id: str
    access_token: str


class DhanClient:
    def __init__(self, session: DhanSession, limiter: AsyncRateLimiter):
        self.session = session
        self.limiter = limiter
        self._client = httpx.AsyncClient(
            base_url=DHAN_BASE_URL,
            timeout=httpx.Timeout(30.0, connect=10.0),
            headers={
                "Accept": "application/json",
                "Content-Type": "application/json",
                "access-token": session.access_token,
                "client-id": session.client_id,
            },
        )

    async def close(self) -> None:
        await self._client.aclose()

    async def post(self, path: str, payload: dict, *, max_retries: int = 6) -> dict:
        for attempt in range(max_retries):
            await self.limiter.acquire()

            try:
                resp = await self._client.post(path, json=payload)
            except httpx.HTTPError as e:
                if attempt == max_retries - 1:
                    raise HTTPException(status_code=502, detail=f"Dhan network error: {e}")
                await asyncio.sleep(min(2.0, 0.3 * (2**attempt)))
                continue

            if resp.status_code == 429:
                await asyncio.sleep(min(3.0, 0.35 * (2**attempt)))
                continue

            try:
                data = resp.json()
            except Exception:
                data = {"raw": resp.text}

            if 200 <= resp.status_code < 300:
                return data

            err_msg = data.get("errorMessage") or data.get("message") or resp.text
            err_code = data.get("errorCode") or data.get("errorType") or resp.status_code

            if resp.status_code in (401, 403):
                raise HTTPException(status_code=401, detail=f"Dhan auth failed ({err_code}): {err_msg}")

            if resp.status_code >= 500 and attempt < max_retries - 1:
                await asyncio.sleep(min(2.5, 0.4 * (2**attempt)))
                continue

            raise HTTPException(status_code=resp.status_code, detail=f"Dhan error ({err_code}): {err_msg}")

        raise HTTPException(status_code=429, detail="Dhan rate limit: too many retries")


# ============================================================
# INSTRUMENT RESOLVER
# ============================================================
def _pick_field(fieldnames: List[str], candidates: List[str]) -> Optional[str]:
    if not fieldnames:
        return None
    lower_map = {f.lower(): f for f in fieldnames}
    for c in candidates:
        if c.lower() in lower_map:
            return lower_map[c.lower()]
    return None


def _row_score(exch: str, seg: str, instr: str, series: str) -> int:
    score = 0
    exch_u = (exch or "").upper()
    seg_u = (seg or "").upper()
    instr_u = (instr or "").upper()
    series_u = (series or "").upper()

    if "NSE" in exch_u:
        score += 40
    if seg_u in ("EQ", "EQUITY", "NSE_EQ", "E"):
        score += 40
    if seg_u.endswith("_EQ"):
        score += 35
    if "EQUITY" in instr_u:
        score += 35
    if series_u == "EQ":
        score += 50

    if any(x in seg_u for x in ("FNO", "FUT", "OPT", "DERIV")):
        score -= 50
    if any(x in instr_u for x in ("FUT", "OPT", "F&O", "DERIV")):
        score -= 50

    return score


def _parse_instruments_csv(text: str, wanted_norm: Set[str]) -> Dict[str, str]:
    reader = csv.DictReader(io.StringIO(text))
    if not reader.fieldnames:
        return {}

    headers = reader.fieldnames

    sym_col = _pick_field(
        headers,
        ["SYMBOL_NAME", "TRADING_SYMBOL", "TRADINGSYMBOL", "SEM_TRADING_SYMBOL", "SYMBOL",
         "customSymbol", "SEM_CUSTOM_SYMBOL", "tradingSymbol", "tradingsymbol"],
    )
    disp_col = _pick_field(headers, ["DISPLAY_NAME", "SEM_CUSTOM_SYMBOL", "customSymbol"])

    sec_col = _pick_field(
        headers,
        ["SECURITY_ID", "securityId", "SECURITYID", "SEM_SMST_SECURITY_ID", "SEM_SECURITY_ID", "SEC_ID", "security_id"],
    )
    if not sec_col:
        return {}

    exch_col = _pick_field(headers, ["EXCH_ID", "SEM_EXM_EXCH_ID", "exchange", "EXCHANGE", "exchangeSegment"])
    seg_col = _pick_field(headers, ["SEGMENT", "SEM_SEGMENT", "segment", "exchangeSegment"])
    instr_col = _pick_field(headers, ["INSTRUMENT", "SEM_INSTRUMENT_NAME", "instrument"])
    series_col = _pick_field(headers, ["SERIES", "SEM_SERIES", "series"])

    best: Dict[str, Tuple[int, str]] = {}

    for row in reader:
        sid = (row.get(sec_col) or "").strip()
        if not sid:
            continue

        exch = (row.get(exch_col) or "").strip() if exch_col else ""
        seg = (row.get(seg_col) or "").strip() if seg_col else ""
        instr = (row.get(instr_col) or "").strip() if instr_col else ""
        series = (row.get(series_col) or "").strip() if series_col else ""

        candidates: List[str] = []
        if sym_col:
            candidates.append((row.get(sym_col) or "").strip())
        if disp_col and disp_col != sym_col:
            candidates.append((row.get(disp_col) or "").strip())

        for k in ("SEM_TRADING_SYMBOL", "TRADING_SYMBOL", "SYMBOL_NAME", "DISPLAY_NAME", "customSymbol", "SEM_CUSTOM_SYMBOL"):
            v = (row.get(k) or "").strip()
            if v:
                candidates.append(v)

        score = _row_score(exch, seg, instr, series)

        for cand in candidates:
            if not cand:
                continue

            k_norm = norm_symbol(cand)
            variants = {k_norm}
            if k_norm.endswith("EQ"):
                variants.add(k_norm[:-2])
            for vnorm in list(variants):
                if vnorm.endswith("EQ"):
                    variants.add(vnorm[:-2])

            for vnorm in variants:
                if vnorm in wanted_norm:
                    prev = best.get(vnorm)
                    if (prev is None) or (score > prev[0]):
                        best[vnorm] = (score, sid)
                    break

    return {k: v[1] for k, v in best.items()}


async def _download_symbol_to_security_id_map(
    access_token: Optional[str],
    client_id: Optional[str],
    wanted_norm: Set[str],
) -> Dict[str, str]:
    headers: Dict[str, str] = {}
    if access_token:
        headers["access-token"] = access_token
    if client_id:
        headers["client-id"] = client_id

    last_err: Optional[Exception] = None
    async with httpx.AsyncClient(timeout=120.0, follow_redirects=True) as c:
        for url in DHAN_INSTRUMENT_URLS:
            try:
                resp = await c.get(url, headers=headers)
                resp.raise_for_status()
                text = (resp.text or "").strip()
                if not text:
                    continue
                out = _parse_instruments_csv(text, wanted_norm=wanted_norm)
                if out:
                    return out
            except Exception as e:
                last_err = e
                continue

    raise RuntimeError(f"Instrument list download failed. Last error: {last_err}")


class InstrumentResolver:
    def __init__(self):
        self._map: Dict[str, str] = {}
        self._loaded = False
        self._lock = asyncio.Lock()

    async def ensure_loaded(
        self,
        r: Any,
        *,
        access_token: Optional[str],
        client_id: Optional[str],
        wanted_norm: Set[str],
        force: bool = False,
    ) -> None:
        async with self._lock:
            if not force and not self._loaded:
                blob = await r.get(INSTRUMENT_MAP_KEY)
                if blob:
                    self._map = zlib_json_loads(blob) or {}
                    self._loaded = True

            if force:
                self._loaded = False
                self._map = {}

            if not self._loaded:
                self._loaded = True

            if not wanted_norm:
                return

            missing = {k for k in wanted_norm if k not in self._map}
            if not missing and not force:
                return

            try:
                new_map = await _download_symbol_to_security_id_map(
                    access_token=access_token,
                    client_id=client_id,
                    wanted_norm=missing if missing else wanted_norm,
                )
                if new_map:
                    self._map.update(new_map)
                    await r.set(INSTRUMENT_MAP_KEY, zlib_json_dumps(self._map), ex=CACHE_TTL_INSTRUMENTS_SEC)
            except Exception as e:
                logger.warning(f"Instrument refresh failed: {e}")

    def resolve(self, symbol: str) -> Optional[str]:
        k = norm_symbol(symbol)
        sid = self._map.get(k)
        if sid:
            return sid
        if k.endswith("EQ"):
            return self._map.get(k[:-2])
        return None


instrument_resolver = InstrumentResolver()

# ============================================================
# CACHE + DATA FETCH
# ============================================================
async def cache_get_json(r: Any, key: str) -> Optional[dict]:
    blob = await r.get(key)
    return zlib_json_loads(blob) if blob else None


async def cache_set_json(r: Any, key: str, obj: dict, ttl: int) -> None:
    await r.set(key, zlib_json_dumps(obj), ex=ttl)


def candles_to_rows(resp: dict) -> List[dict]:
    ts = resp.get("timestamp") or []
    o = resp.get("open") or []
    h = resp.get("high") or []
    l = resp.get("low") or []
    c = resp.get("close") or []
    v = resp.get("volume") or []
    n = min(len(ts), len(o), len(h), len(l), len(c), len(v))
    out = []
    for i in range(n):
        out.append({"ts": int(ts[i]), "open": o[i], "high": h[i], "low": l[i], "close": c[i], "volume": v[i]})
    return out


def rows_by_date(rows: List[dict]) -> Dict[str, List[dict]]:
    by = defaultdict(list)
    for r0 in rows:
        dt = datetime.fromtimestamp(int(r0["ts"]), tz=TZ)
        r0["_dt"] = dt
        by[dt.date().isoformat()].append(r0)
    for k in by:
        by[k].sort(key=lambda x: x["_dt"])
    return dict(by)


async def fetch_daily(
    dhan: "DhanClient",
    r: Any,
    security_id: str,
    from_date: date,
    to_date_exclusive: date,
    force: bool = False,
) -> dict:
    from_s = from_date.isoformat()
    to_s = to_date_exclusive.isoformat()
    key = cache_key("daily", security_id, from_s, to_s)

    if not force:
        cached = await cache_get_json(r, key)
        if cached:
            return cached

    payload = {
        "securityId": str(security_id),
        "exchangeSegment": "NSE_EQ",
        "instrument": "EQUITY",
        "expiryCode": 0,
        "oi": False,
        "fromDate": from_s,
        "toDate": to_s,
    }
    data = await dhan.post("/charts/historical", payload)
    await cache_set_json(r, key, data, CACHE_TTL_DAILY_SEC)
    return data


def chunk_intraday_range(start_dt: datetime, end_dt: datetime) -> List[Tuple[datetime, datetime]]:
    chunks = []
    cur = start_dt
    while cur < end_dt:
        nxt = min(cur + timedelta(days=90), end_dt)
        chunks.append((cur, nxt))
        cur = nxt
    return chunks


async def fetch_intraday_1m(
    dhan: "DhanClient",
    r: Any,
    security_id: str,
    start_dt: datetime,
    end_dt: datetime,
    force: bool = False,
) -> dict:
    merged = {"open": [], "high": [], "low": [], "close": [], "volume": [], "timestamp": []}

    for a, b in chunk_intraday_range(start_dt, end_dt):
        from_s = a.strftime("%Y-%m-%d %H:%M:%S")
        to_s = b.strftime("%Y-%m-%d %H:%M:%S")
        key = cache_key("intraday1m", security_id, from_s, to_s)

        chunk_data = None
        if not force:
            chunk_data = await cache_get_json(r, key)

        if not chunk_data:
            payload = {
                "securityId": str(security_id),
                "exchangeSegment": "NSE_EQ",
                "instrument": "EQUITY",
                "interval": "1",
                "oi": False,
                "fromDate": from_s,
                "toDate": to_s,
            }
            chunk_data = await dhan.post("/charts/intraday", payload)
            await cache_set_json(r, key, chunk_data, CACHE_TTL_INTRADAY_SEC)

        for k in merged.keys():
            merged[k].extend(chunk_data.get(k) or [])

    # dedupe timestamps (keep last)
    if merged["timestamp"]:
        dedup = {}
        for i, ts in enumerate(merged["timestamp"]):
            dedup[int(ts)] = i
        idxs = sorted(dedup.values())
        merged = {k: [merged[k][i] for i in idxs] for k in merged.keys()}

    return merged


# ============================================================
# INTRADAY SMA 1875 PREFIX
# ============================================================
def build_intraday_prefix(intr_rows: List[dict]) -> Tuple[List[int], List[float], List[float]]:
    intr_rows.sort(key=lambda x: x["_dt"])
    ts_list: List[int] = []
    vol_list: List[float] = []
    prefix: List[float] = [0.0]
    s = 0.0
    for r in intr_rows:
        ts = int(r["ts"])
        v = safe_float(r.get("volume"), 0.0)
        ts_list.append(ts)
        vol_list.append(v)
        s += v
        prefix.append(s)
    return ts_list, vol_list, prefix


def prev_sma(prefix: List[float], idx: int, window: int) -> float:
    if idx <= 0:
        return 0.0
    start = max(0, idx - window)
    count = idx - start
    if count <= 0:
        return 0.0
    total = prefix[idx] - prefix[start]
    return total / float(count)


# ============================================================
# DAILY MAP
# ============================================================
def daily_rows_map(daily_resp: dict) -> Dict[str, dict]:
    rows = candles_to_rows(daily_resp)
    out: Dict[str, dict] = {}
    for r0 in rows:
        d = datetime.fromtimestamp(int(r0["ts"]), tz=TZ).date().isoformat()
        out[d] = r0
    return out


# ============================================================
# TRADE LOGIC (pure)
# ============================================================
@dataclass
class Trade:
    side: str          # "bull" long, "bear" short
    qty: int
    entry: float
    sl: float                 # current SL (moves by trailing)
    init_sl: float            # initial SL (never changes)
    target: float
    init_risk: float
    trail_step: float
    rr_val: float
    tsl_ratio: float
    tsl_cost_done: bool = False
    status: str = "OPEN"  # OPEN/CLOSED
    pnl: float = 0.0
    exit_reason: Optional[str] = None
    exit_price: Optional[float] = None
    entry_dt: Optional[datetime] = None
    exit_dt: Optional[datetime] = None


def calc_pnl(entry: float, ltp: float, qty: int, side: str) -> float:
    entry = float(entry or 0.0)
    ltp = float(ltp or 0.0)
    q = int(qty or 0)
    if q <= 0 or entry <= 0:
        return 0.0
    if side == "bull":
        return round((ltp - entry) * q, 2)
    return round((entry - ltp) * q, 2)


def _clamp_sl_by_max_pct(side: str, entry: float, sl: float) -> float:
    entry = float(entry or 0.0)
    sl = float(sl or 0.0)
    if entry <= 0 or sl <= 0:
        return sl

    max_dist = entry * (MAX_SL_PCT / 100.0)
    dist = abs(entry - sl)
    if dist <= max_dist:
        return sl

    if side == "bull":
        return round(entry - max_dist, 2)
    return round(entry + max_dist, 2)


def build_trade_from_signal(*, side: str, entry: float, raw_sl: float, entry_dt: datetime) -> Optional[Trade]:
    side = (side or "").lower().strip()
    if side not in ("bull", "bear"):
        return None

    entry = float(entry or 0.0)
    raw_sl = float(raw_sl or 0.0)
    if entry <= 0 or raw_sl <= 0:
        return None

    if side == "bull" and raw_sl >= entry:
        raw_sl = round(entry * 0.999, 2)
    if side == "bear" and raw_sl <= entry:
        raw_sl = round(entry * 1.001, 2)

    sl0 = _clamp_sl_by_max_pct(side, entry, raw_sl)

    risk_per_share = abs(entry - sl0)
    if risk_per_share <= 0:
        return None

    qty = int(math.floor(PER_TRADE_RISK_RS / risk_per_share)) if PER_TRADE_RISK_RS > 0 else 0
    if qty <= 0:
        return None

    target = round(entry + (risk_per_share * RR_VAL), 2) if side == "bull" else round(entry - (risk_per_share * RR_VAL), 2)
    trail_step = float(risk_per_share * TSL_RATIO) if TSL_RATIO > 0 else float(risk_per_share)

    return Trade(
        side=side,
        qty=qty,
        entry=entry,
        sl=float(sl0),
        init_sl=float(sl0),
        target=float(target),
        init_risk=float(risk_per_share),
        trail_step=float(trail_step),
        rr_val=float(RR_VAL),
        tsl_ratio=float(TSL_RATIO),
        tsl_cost_done=False,
        status="OPEN",
        pnl=0.0,
        exit_reason=None,
        exit_price=None,
        entry_dt=entry_dt,
        exit_dt=None,
    )


def check_exit_reason(trade: Trade, ltp: float) -> Optional[str]:
    if trade.status != "OPEN":
        return trade.exit_reason

    ltp = float(ltp or 0.0)
    entry = float(trade.entry or 0.0)
    sl = float(trade.sl or 0.0)
    target = float(trade.target or 0.0)
    if entry <= 0 or trade.qty <= 0 or sl <= 0 or target <= 0:
        return "BAD_TRADE_STATE"

    is_bull = (trade.side == "bull")
    b = float(EXIT_BUFFER_PCT)

    if is_bull:
        target_hit = ltp >= (target * (1.0 - b))
        sl_hit = ltp <= (sl * (1.0 + b))
    else:
        target_hit = ltp <= (target * (1.0 + b))
        sl_hit = ltp >= (sl * (1.0 - b))

    if target_hit:
        return "TARGET"
    if sl_hit:
        return "SL"
    return None


def continuous_trail_sl(trade: Trade, ltp: float) -> Optional[float]:
    entry = float(trade.entry or 0.0)
    step = float(trade.trail_step or 0.0)
    ltp = float(ltp or 0.0)

    if entry <= 0 or step <= 0:
        return None

    is_bull = (trade.side == "bull")
    profit = (ltp - entry) if is_bull else (entry - ltp)

    if profit <= 0 or profit < step:
        return None

    if not trade.tsl_cost_done:
        trade.tsl_cost_done = True

    extra = max(0.0, profit - step)
    desired = (entry + extra) if is_bull else (entry - extra)
    return round(desired, 2)


def apply_trailing_if_any(trade: Trade, ltp: float) -> None:
    if trade.status != "OPEN":
        return
    new_sl = continuous_trail_sl(trade, ltp)
    if new_sl is None:
        return
    cur = float(trade.sl or 0.0)
    if trade.side == "bull":
        if new_sl > cur:
            trade.sl = float(new_sl)
    else:
        if new_sl < cur:
            trade.sl = float(new_sl)


# ✅ NEW FIX: entry_dt च्या आधी कोणताही exit/tsl/pnl update होऊ नये
def update_trade_on_candle_close(trade: Trade, candle: dict, *, fill_at_level: bool = True) -> None:
    if trade.status != "OPEN":
        return

    c_dt = candle.get("_dt")
    if isinstance(trade.entry_dt, datetime) and isinstance(c_dt, datetime) and c_dt < trade.entry_dt:
        return

    ltp = safe_float(candle.get("close"), 0.0)
    trade.pnl = calc_pnl(trade.entry, ltp, trade.qty, trade.side)

    reason = check_exit_reason(trade, ltp)
    if reason:
        trade.status = "CLOSED"
        trade.exit_reason = reason
        trade.exit_dt = c_dt

        if fill_at_level and reason in ("TARGET", "SL"):
            trade.exit_price = float(trade.target if reason == "TARGET" else trade.sl)
        else:
            trade.exit_price = float(ltp)

        trade.pnl = calc_pnl(trade.entry, float(trade.exit_price or ltp), trade.qty, trade.side)
        return

    apply_trailing_if_any(trade, ltp)


def _is_trailing_sl_hit(tr: Trade) -> bool:
    # If SL moved in favorable direction, and exit was SL, treat as TRSL
    if (tr.exit_reason or "") != "SL":
        return False
    if tr.side == "bull":
        return float(tr.sl or 0.0) > float(tr.init_sl or 0.0)
    return float(tr.sl or 0.0) < float(tr.init_sl or 0.0)


# ============================================================
# BACKTEST LOGIC
# ============================================================
async def run_backtest(
    r: Any,
    session: DhanSession,
    symbols: List[str],
    start_d: date,
    end_d: date,
    force_refresh: bool,
    vol_sma_days: int,
    vol_mult_min: float,
) -> Dict[str, Any]:
    limiter = AsyncRateLimiter(DATA_API_RPS)
    dhan = DhanClient(session, limiter)

    dot_days_skipped = 0
    dot_days_checked = 0

    entry_logic = None
    if BreakoutEntryLogic and EntryConfig:
        entry_logic = BreakoutEntryLogic(
            EntryConfig(
                early_candles_n=EARLY_CANDLES_N,
                require_open_low_below_pdh=REQUIRE_OPEN_LOW_BELOW_PDH,
                vol_sma_window=VOL_SMA_1875_WINDOW,
                early_vol_mult_min=EARLY_VOL_MULT_MIN,
            )
        )

    try:
        wanted_norm = {norm_symbol(s) for s in symbols}

        await instrument_resolver.ensure_loaded(
            r,
            access_token=session.access_token,
            client_id=session.client_id,
            wanted_norm=wanted_norm,
            force=bool(force_refresh),
        )

        report: List[Dict[str, Any]] = []
        trades: List[Dict[str, Any]] = []
        errors: List[Dict[str, Any]] = []

        start_dt = market_dt(start_d, MARKET_OPEN)
        end_dt = market_dt(end_d, MARKET_CLOSE) + timedelta(minutes=1)

        daily_from = start_d - timedelta(days=max(40, vol_sma_days + 10))
        daily_to_excl = end_d + timedelta(days=5)

        for sym in symbols:
            sid = instrument_resolver.resolve(sym)
            if not sid:
                await instrument_resolver.ensure_loaded(
                    r,
                    access_token=session.access_token,
                    client_id=session.client_id,
                    wanted_norm={norm_symbol(sym)},
                    force=False,
                )
                sid = instrument_resolver.resolve(sym)

            if not sid:
                errors.append({"symbol": sym, "error": "securityId not found in instrument master (NSE_EQ). Skipped."})
                continue

            try:
                daily_resp = await fetch_daily(dhan, r, sid, daily_from, daily_to_excl, force=force_refresh)
                intraday_resp = await fetch_intraday_1m(dhan, r, sid, start_dt, end_dt, force=force_refresh)
            except HTTPException as e:
                errors.append({"symbol": sym, "error": str(e.detail)})
                continue
            except Exception as e:
                errors.append({"symbol": sym, "error": f"Unexpected error: {e}"})
                continue

            dmap = daily_rows_map(daily_resp)
            if not dmap:
                errors.append({"symbol": sym, "error": "No daily data returned. Skipped."})
                continue

            daily_dates = sorted(dmap.keys())
            idx_by_date = {d: i for i, d in enumerate(daily_dates)}

            intr_rows = candles_to_rows(intraday_resp)
            intr_by_date = rows_by_date(intr_rows)

            intr_rows_all = [r0 for r0 in intr_rows if "_dt" in r0]
            if not intr_rows_all:
                continue

            ts_list, vol_list, prefix = build_intraday_prefix(intr_rows_all)
            idx_by_ts: Dict[int, int] = {ts: i for i, ts in enumerate(ts_list)}

            for d_str in daily_dates:
                d0 = date.fromisoformat(d_str)
                if d0 < start_d or d0 > end_d:
                    continue

                i = idx_by_date.get(d_str, -1)
                if i <= 0:
                    continue

                prev_d_str = daily_dates[i - 1]
                prev_day = dmap.get(prev_d_str)
                cur_day = dmap.get(d_str)
                if not prev_day or not cur_day:
                    continue

                prev_high = safe_float(prev_day.get("high"))
                prev_low = safe_float(prev_day.get("low"))

                # ✅ PDH-PDL % (previous day range %)
                pdh_pdl_gap_pct = 0.0
                if prev_low > 0:
                    pdh_pdl_gap_pct = ((prev_high - prev_low) / prev_low) * 100.0

                if PDH_PDL_MAX_GAP_PCT > 0 and pdh_pdl_gap_pct > PDH_PDL_MAX_GAP_PCT:
                    continue

                day_high = safe_float(cur_day.get("high"))
                day_low = safe_float(cur_day.get("low"))
                day_vol = safe_float(cur_day.get("volume"))

                start_i = max(0, i - vol_sma_days)
                hist_vols = []
                for j in range(start_i, i):
                    vv = safe_float(dmap[daily_dates[j]].get("volume"))
                    if vv > 0:
                        hist_vols.append(vv)
                daily_vol_sma = compute_volume_sma(hist_vols)
                daily_vol_mult = (day_vol / daily_vol_sma) if daily_vol_sma > 0 else 0.0
                if vol_mult_min and daily_vol_mult < float(vol_mult_min):
                    continue

                candles = intr_by_date.get(d_str) or []
                if not candles:
                    continue

                m_start = market_dt(d0, MARKET_OPEN)
                m_end = market_dt(d0, MARKET_CLOSE)
                candles = [c for c in candles if isinstance(c.get("_dt"), datetime) and (m_start <= c["_dt"] <= m_end)]
                if not candles:
                    continue

                day_dot_count = 0
                day_total_count = len(candles)
                if DOT_CANDLE_FILTER_ENABLED and day_total_count > 0:
                    for c in candles:
                        v = safe_float(c.get("volume"), 0.0)
                        if v < DOT_CANDLE_VOL_MAX:
                            day_dot_count += 1
                    day_dot_pct = (day_dot_count / float(day_total_count)) * 100.0
                    dot_days_checked += 1
                    if day_dot_pct > DOT_CANDLE_MAX_PCT:
                        dot_days_skipped += 1
                        continue
                else:
                    day_dot_pct = 0.0

                if entry_logic is None:
                    errors.append({"symbol": sym, "error": "entry_logic.py not found/import failed. Cannot run signal logic."})
                    break

                sigres = entry_logic.find_signal_for_day(
                    candles=candles,
                    prev_high=prev_high,
                    prev_low=prev_low,
                    prefix=prefix,
                    idx_by_ts=idx_by_ts,
                    day_high=day_high,
                    day_low=day_low,
                )
                if not getattr(sigres, "found", False):
                    continue

                # ✅ signal time (breakout candle time)
                bt: Optional[datetime] = getattr(sigres, "signal_dt", None)
                signal_time = bt.strftime("%H:%M") if isinstance(bt, datetime) else ""

                # ✅ entry time (actual trigger-break candle time)
                entry_dt_obj: Optional[datetime] = getattr(sigres, "entry_dt", None)
                entry_time = entry_dt_obj.strftime("%H:%M") if isinstance(entry_dt_obj, datetime) else signal_time

                # --- Volume SMA / Multiplier (fix: compute if missing) ---
                k = int(getattr(sigres, "k_index", 0) or 0)
                k = max(0, min(k, len(candles) - 1))
                cndl = candles[k]
                ts = int(cndl.get("ts") or 0)
                idx = idx_by_ts.get(ts, 0)
                vol_sma_calc = prev_sma(prefix, idx, VOL_SMA_1875_WINDOW)
                vol_sma = float(getattr(sigres, "vol_sma_1875", 0.0) or 0.0)
                if vol_sma <= 0:
                    vol_sma = float(vol_sma_calc or 0.0)
                vol = safe_float(cndl.get("volume"), 0.0)
                vol_mult_calc = (vol / vol_sma) if vol_sma > 0 else 0.0
                vol_mult = float(getattr(sigres, "vol_mult", 0.0) or 0.0)
                if vol_mult <= 0:
                    vol_mult = float(vol_mult_calc or 0.0)

                # ✅ old follow-through metric (kept separately)
                pct_after_break = getattr(sigres, "pct_change_after_break", 0.0)

                report.append(
                    {
                        "date": d_str,
                        "signal_time": signal_time,
                        "entry_time": entry_time,

                        # kept old keys for compatibility, but UI should use new names
                        "vol_sma_1875": vol_sma,
                        "vol_mult": vol_mult,
                        "volume_sma": vol_sma,
                        "volume_multiplier": vol_mult,

                        "volume_price": getattr(sigres, "volume_price", 0.0),
                        "candle_size_pct": getattr(sigres, "candle_size_pct", 0.0),

                        # ✅ PDH-PDL % (previous day range %)
                        "pdh_pdl_gap_pct": safe_round(pdh_pdl_gap_pct, 4),

                        "symbol": sym,

                        # ✅ FIX: replace old pct_change with PDH-PDL %
                        "pct_change": safe_round(pdh_pdl_gap_pct, 4),

                        # ✅ Keep the old metric separately
                        "pct_after_break": safe_round(pct_after_break, 4),

                        "sig": getattr(sigres, "sig", ""),
                        "day_dot_count": int(day_dot_count),
                        "day_total_candles": int(day_total_count),
                        "day_dot_pct": safe_round(day_dot_pct, 4),
                    }
                )

                entry = float(getattr(sigres, "entry", 0.0) or 0.0)
                raw_sl = float(getattr(sigres, "raw_sl", 0.0) or 0.0)
                side = (getattr(sigres, "side", "") or "").upper().strip()
                trade_side = "bull" if side == "LONG" else "bear"

                # ✅ FIX: use actual entry_dt if available
                tr_entry_dt = entry_dt_obj if isinstance(entry_dt_obj, datetime) else bt
                if not isinstance(tr_entry_dt, datetime):
                    # if signal_dt also missing, skip (cannot time-align safely)
                    continue

                tr = build_trade_from_signal(side=trade_side, entry=entry, raw_sl=raw_sl, entry_dt=tr_entry_dt)
                if tr is None:
                    continue

                # ✅ NEW FIX: simulation MUST start from entry candle, not signal candle
                start_idx = k  # fallback = signal candle index
                if isinstance(entry_dt_obj, datetime):
                    idx0 = find_first_candle_index_at_or_after(candles, entry_dt_obj)
                    if idx0 is None:
                        # entry_dt beyond available intraday candles
                        continue
                    start_idx = idx0

                    # align entry_dt to actual candle dt (so exit_time can never be earlier)
                    cdt0 = candles[start_idx].get("_dt")
                    if isinstance(cdt0, datetime):
                        tr.entry_dt = cdt0

                # start candle
                entry_cndl = candles[start_idx]

                # evaluate from ENTRY candle close
                update_trade_on_candle_close(tr, entry_cndl, fill_at_level=True)

                if tr.status != "CLOSED":
                    for nxt in candles[start_idx + 1:]:
                        update_trade_on_candle_close(tr, nxt, fill_at_level=True)
                        if tr.status == "CLOSED":
                            break

                if tr.status != "CLOSED":
                    last = candles[-1]
                    # if last candle is somehow before entry_dt, skip closing wrongly
                    if isinstance(tr.entry_dt, datetime) and isinstance(last.get("_dt"), datetime) and last["_dt"] < tr.entry_dt:
                        continue
                    tr.status = "CLOSED"
                    tr.exit_reason = "EOD"
                    tr.exit_dt = last.get("_dt")
                    tr.exit_price = float(safe_float(last.get("close"), 0.0))
                    tr.pnl = calc_pnl(tr.entry, float(tr.exit_price or 0.0), tr.qty, tr.side)

                # if SL was hit after trailing moved SL => TRSL
                if _is_trailing_sl_hit(tr):
                    tr.exit_reason = "TRSL"

                exit_dt = tr.exit_dt or tr.entry_dt or bt
                exit_time = exit_dt.strftime("%H:%M") if isinstance(exit_dt, datetime) else ""

                trades.append(
                    {
                        "date": d_str,
                        "signal_time": signal_time,
                        "symbol": sym,
                        "sig": getattr(sigres, "sig", ""),
                        "entry": safe_round(tr.entry, 2),
                        "entry_time": entry_time,

                        # ✅ for UI columns
                        "sl": safe_round(tr.init_sl, 2),         # initial SL
                        "tr_sl": safe_round(tr.sl, 2),           # final/trailing SL
                        "sl_final": safe_round(tr.sl, 2),        # backward compat

                        "exit": safe_round(float(tr.exit_price or 0.0), 2),
                        "exit_time": exit_time,
                        "exit_reason": tr.exit_reason or "",

                        "qty": int(tr.qty),
                        "pnl": safe_round(tr.pnl, 2),

                        # ✅ renamed fields (and keep old)
                        "vol_sma_1875": vol_sma,
                        "vol_mult": vol_mult,
                        "volume_sma": vol_sma,
                        "volume_multiplier": vol_mult,

                        "volume_price": getattr(sigres, "volume_price", 0.0),
                        "candle_size_pct": getattr(sigres, "candle_size_pct", 0.0),

                        # ✅ PDH-PDL %
                        "pdh_pdl_gap_pct": safe_round(pdh_pdl_gap_pct, 4),

                        # ✅ FIX: replace old pct_change with PDH-PDL %
                        "pct_change": safe_round(pdh_pdl_gap_pct, 4),

                        # ✅ Keep old follow-through separately
                        "pct_after_break": safe_round(pct_after_break, 4),

                        # ✅ per-trade capital used
                        "capital_used": safe_round(float(tr.entry) * float(tr.qty), 2),

                        "day_dot_count": int(day_dot_count),
                        "day_total_candles": int(day_total_count),
                        "day_dot_pct": safe_round(day_dot_pct, 4),
                    }
                )

                continue

        report.sort(key=lambda x: (x.get("symbol", ""), x.get("date", ""), x.get("signal_time", "")))
        trades.sort(key=lambda x: (x.get("symbol", ""), x.get("date", ""), x.get("signal_time", "")))

        return {
            "report": report,
            "trades": trades,
            "errors": errors,
            "meta": {
                "start_date": start_d.isoformat(),
                "end_date": end_d.isoformat(),
                "symbols_requested": len(symbols),
                "signal_rows": len(report),
                "trade_rows": len(trades),
                "vol_sma_days": int(vol_sma_days),
                "vol_mult_min": float(vol_mult_min),
                "vol_sma_1875_window": int(VOL_SMA_1875_WINDOW),
                "require_open_low_below_pdh": bool(REQUIRE_OPEN_LOW_BELOW_PDH),
                "pdh_pdl_max_gap_pct": float(PDH_PDL_MAX_GAP_PCT),
                "early_candles_n": int(EARLY_CANDLES_N),
                "early_vol_mult_min": float(EARLY_VOL_MULT_MIN),
                "per_trade_risk_rs": float(PER_TRADE_RISK_RS),
                "max_sl_pct": float(MAX_SL_PCT),
                "rr_val": float(RR_VAL),
                "tsl_ratio": float(TSL_RATIO),
                "dot_filter_enabled": bool(DOT_CANDLE_FILTER_ENABLED),
                "dot_candle_vol_max": float(DOT_CANDLE_VOL_MAX),
                "dot_candle_max_pct": float(DOT_CANDLE_MAX_PCT),
                "dot_days_checked": int(dot_days_checked),
                "dot_days_skipped": int(dot_days_skipped),
            },
        }

    finally:
        await dhan.close()
