# entry_logic.py
from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime
from typing import Any, Dict, List, Optional
import math


def safe_float(x: Any, default: float = 0.0) -> float:
    try:
        v = float(x)
        return v if math.isfinite(v) else default
    except Exception:
        return default


def safe_round(x: Any, nd: int = 4, default: float = 0.0) -> float:
    v = safe_float(x, default)
    try:
        return round(v, nd)
    except Exception:
        return round(default, nd)


def candle_size_pct(cndl: dict) -> float:
    o = safe_float(cndl.get("open"), 0.0)
    h = safe_float(cndl.get("high"), 0.0)
    l = safe_float(cndl.get("low"), 0.0)
    if o == 0:
        return 0.0
    return ((h - l) / o) * 100.0


def prev_sma(prefix: List[float], idx: int, window: int) -> float:
    if idx <= 0:
        return 0.0
    start = max(0, idx - window)
    count = idx - start
    if count <= 0:
        return 0.0
    total = prefix[idx] - prefix[start]
    return total / float(count)


def pct_change(base: float, new: float) -> float:
    base = safe_float(base, 0.0)
    new = safe_float(new, 0.0)
    if base == 0:
        return 0.0
    return (new - base) / base * 100.0


@dataclass(frozen=True)
class EntryConfig:
    early_candles_n: int = 375

    require_open_low_below_pdh: bool = True  # LONG साठी: breakout candle open+low < PDH
    require_close_confirm: bool = True       # breakout candle close > PDH (confirm)

    vol_sma_window: int = 1875
    early_vol_mult_min: float = 2.0

    # breakout candle नंतर किती minutes मध्ये trigger break झाला तरच entry
    entry_timeout_minutes: int = 6  # next 6 candles (1-min candles assumed)


@dataclass(frozen=True)
class SignalResult:
    found: bool
    reason: str

    # if found:
    side: Optional[str] = None        # "LONG" or "SHORT"
    sig: Optional[str] = None         # "G" or "R"

    # breakout (signal) candle
    k_index: Optional[int] = None
    signal_dt: Optional[datetime] = None

    # actual entry (trigger break) candle
    entry_k_index: Optional[int] = None
    entry_dt: Optional[datetime] = None

    # prices
    entry: Optional[float] = None     # entry price (trigger price)
    raw_sl: Optional[float] = None    # initial SL (breakout candle low/high)
    trigger_price: Optional[float] = None  # breakout candle high/low

    # metrics for report/trades
    vol_sma_1875: float = 0.0
    vol_mult: float = 0.0
    volume_price: float = 0.0
    candle_size_pct: float = 0.0

    # Breakout वेळेचा PDH-PDL% (Previous Day Range %)
    pdh_pdl_pct: float = 0.0

    # Existing metric (kept): breakout नंतर दिवसात max follow-through %
    pct_change_after_break: float = 0.0


class BreakoutEntryLogic:
    """
    Rule (तुझा):
    1) PDH breakout candle close confirm (close > PDH) / PDL breakdown confirm (close < PDL)
    2) त्या breakout candle चा HIGH (LONG) / LOW (SHORT) = trigger_price
    3) पुढच्या entry_timeout_minutes मिनिटांत जर price ने trigger break केलं तरच entry
       - entry price = trigger_price (stop entry)
    """

    def __init__(self, cfg: Optional[EntryConfig] = None):
        self.cfg = cfg or EntryConfig()

    def _find_entry_within_window_long(
        self,
        candles: List[dict],
        start_k: int,
        trigger_high: float,
        window: int,
    ) -> Optional[int]:
        """Return entry candle index j if within next window candles high breaks trigger_high."""
        end = min(len(candles) - 1, start_k + window)
        for j in range(start_k + 1, end + 1):
            hj = safe_float(candles[j].get("high"), 0.0)
            if hj > trigger_high:
                return j
        return None

    def _find_entry_within_window_short(
        self,
        candles: List[dict],
        start_k: int,
        trigger_low: float,
        window: int,
    ) -> Optional[int]:
        """Return entry candle index j if within next window candles low breaks trigger_low."""
        end = min(len(candles) - 1, start_k + window)
        for j in range(start_k + 1, end + 1):
            lj = safe_float(candles[j].get("low"), 0.0)
            if lj < trigger_low:
                return j
        return None

    def find_signal_for_day(
        self,
        *,
        candles: List[dict],         # intraday candles (open/high/low/close/volume/ts/_dt)
        prev_high: float,            # PDH
        prev_low: float,             # PDL
        prefix: List[float],         # intraday prefix sum for volume SMA
        idx_by_ts: Dict[int, int],   # timestamp -> index in prefix
        day_high: float,
        day_low: float,
        start_index: int = 0,        # ✅ NEW: start scanning from this candle index
    ) -> SignalResult:
        if not candles:
            return SignalResult(False, "NO_CANDLES")

        n_total = len(candles)

        # early scan window is absolute from day start
        scan_end = n_total
        limit = int(self.cfg.early_candles_n or 0)
        if limit > 0:
            scan_end = min(n_total, limit)

        k0 = max(0, int(start_index or 0))
        if k0 >= scan_end:
            return SignalResult(False, "NO_SIGNAL")

        window = max(0, int(self.cfg.entry_timeout_minutes))

        base_pdh_pdl_pct = pct_change(prev_low, prev_high)

        for k in range(k0, scan_end):
            cndl = candles[k]
            prev_price = (
                safe_float(cndl.get("open"), 0.0)
                if k == 0
                else safe_float(candles[k - 1].get("close"), 0.0)
            )

            close_px = safe_float(cndl.get("close"), 0.0)
            high_px = safe_float(cndl.get("high"), 0.0)
            low_px = safe_float(cndl.get("low"), 0.0)

            if self.cfg.require_close_confirm:
                is_breakout = (prev_price <= prev_high) and (close_px > prev_high)
                is_breakdown = (prev_price >= prev_low) and (close_px < prev_low)
            else:
                is_breakout = (prev_price <= prev_high) and (high_px > prev_high)
                is_breakdown = (prev_price >= prev_low) and (low_px < prev_low)

            if not (is_breakout or is_breakdown):
                continue

            side = "LONG" if is_breakout else "SHORT"
            sig = "G" if side == "LONG" else "R"

            if self.cfg.require_open_low_below_pdh and side == "LONG":
                o = safe_float(cndl.get("open"), 0.0)
                l = low_px
                if not (o < prev_high and l < prev_high):
                    continue

            bt: Optional[datetime] = cndl.get("_dt")
            b_ts = int(cndl.get("ts", 0))
            b_idx = idx_by_ts.get(b_ts, -1)

            vol_sma = prev_sma(prefix, b_idx, self.cfg.vol_sma_window) if b_idx >= 0 else 0.0
            breakout_vol = safe_float(cndl.get("volume"), 0.0)
            breakout_close = close_px
            vol_mult = (breakout_vol / vol_sma) if vol_sma > 0 else 0.0

            if self.cfg.early_vol_mult_min > 0 and vol_mult < self.cfg.early_vol_mult_min:
                continue

            volume_price = breakout_vol * breakout_close
            cdl_pct = candle_size_pct(cndl)

            breakout_ref = prev_high if side == "LONG" else prev_low
            points_earned_loss = (day_high - prev_high) if side == "LONG" else (prev_low - day_low)
            pct_earned_loss = pct_change(breakout_ref, breakout_ref + points_earned_loss)

            if side == "LONG":
                trigger_price = high_px
                entry_j = self._find_entry_within_window_long(
                    candles=candles,
                    start_k=k,
                    trigger_high=trigger_price,
                    window=window,
                )
                if entry_j is None:
                    # timeout -> scan पुढे चालू
                    continue

                entry_dt = candles[entry_j].get("_dt")
                entry = trigger_price
                raw_sl = low_px

            else:
                trigger_price = low_px
                entry_j = self._find_entry_within_window_short(
                    candles=candles,
                    start_k=k,
                    trigger_low=trigger_price,
                    window=window,
                )
                if entry_j is None:
                    continue

                entry_dt = candles[entry_j].get("_dt")
                entry = trigger_price
                raw_sl = high_px

            return SignalResult(
                found=True,
                reason="OK",
                side=side,
                sig=sig,
                k_index=k,
                signal_dt=bt,
                entry_k_index=entry_j,
                entry_dt=entry_dt,
                entry=entry,
                raw_sl=raw_sl,
                trigger_price=trigger_price,
                vol_sma_1875=safe_round(vol_sma, 2),
                vol_mult=safe_round(vol_mult, 4),
                volume_price=safe_round(volume_price, 2),
                candle_size_pct=safe_round(cdl_pct, 4),
                pdh_pdl_pct=safe_round(base_pdh_pdl_pct, 4),
                pct_change_after_break=safe_round(pct_earned_loss, 4),
            )

        return SignalResult(False, "NO_SIGNAL")
