from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import math
import numpy as np
import pandas as pd
import yfinance as yf

# 악재 뉴스 필터링용 키워드
NEGATIVE_KEYWORDS = [
    "dilution", "offering", "lawsuit", "sec investigation",
    "downgrade", "bankruptcy", "subpoena", "recall", "misses estimates"
]

# 타임프레임별 차트 조회 기간 및 자동 적용 오버레이 설정
TIMEFRAME_CONFIG = {
    "5m":  {"period": "5d",  "interval": "5m",  "overlay": "VWAP",   "color": "#38bdf8", "is_daily": False},
    "15m": {"period": "1mo", "interval": "15m", "overlay": "VWAP",   "color": "#38bdf8", "is_daily": False},
    "1h":  {"period": "3mo", "interval": "60m", "overlay": "SMA 20", "color": "#f59e0b", "is_daily": False},
    "1d":  {"period": "1y",  "interval": "1d",  "overlay": "SMA 20", "color": "#f59e0b", "is_daily": True},
}


def safe_float(val, default: float = 0.0) -> float:
    try:
        f = float(val)
        return default if (math.isnan(f) or math.isinf(f)) else f
    except Exception:
        return default


def fetch_market_regime() -> dict:
    """[조건 1] 시장 레짐 데이터(VIX, 미국 10년물 국채금리, SPY 20일 수익률) 조회"""
    regime = {
        "vix": 20.0,
        "us10y": 4.2,
        "us10y_chg": 0.0,
        "spy_ret_20d": 0.0,
        "status": "NORMAL",
        "regime_score": 10,
        "note": "정상 장세",
    }

    try:
        vix_hist = yf.Ticker("^VIX").history(period="5d")
        if not vix_hist.empty:
            regime["vix"] = round(safe_float(vix_hist["Close"].iloc[-1], 20.0), 2)

        tnx_hist = yf.Ticker("^TNX").history(period="5d")
        if len(tnx_hist) >= 2:
            curr_tnx = safe_float(tnx_hist["Close"].iloc[-1], 4.2)
            prev_tnx = safe_float(tnx_hist["Close"].iloc[-2], curr_tnx)
            regime["us10y"] = round(curr_tnx, 2)
            regime["us10y_chg"] = round(curr_tnx - prev_tnx, 3)

        spy_hist = yf.Ticker("SPY").history(period="2mo")
        if len(spy_hist) >= 21:
            spy_ret = (spy_hist["Close"].iloc[-1] / spy_hist["Close"].iloc[-21]) - 1
            regime["spy_ret_20d"] = round(safe_float(spy_ret) * 100, 2)
    except Exception:
        pass

    # 시장 레짐 점수 (최대 15점)
    score = 0
    vix = regime["vix"]
    if vix < 20.0:
        score += 10
        regime["status"] = "RISK_ON"
        regime["note"] = "안정 장세 (VIX 저변동)"
    elif vix < 28.0:
        score += 5
        regime["status"] = "CAUTION"
        regime["note"] = "경계 장세 (변동성 확대)"
    else:
        score += 0
        regime["status"] = "RISK_OFF"
        regime["note"] = "위험 장세 (VIX 28 이상 - 진입 보수적 접근)"

    if regime["us10y_chg"] < 0.15:
        score += 5

    regime["regime_score"] = score
    return regime


def _extract_news_headlines(ticker_obj: yf.Ticker) -> list[str]:
    """yfinance 구버전/신버전 뉴스 포맷을 모두 안전하게 파싱"""
    headlines = []
    try:
        raw_news = ticker_obj.news or []
        for item in raw_news[:5]:
            title = item.get("title")
            if not title and isinstance(item.get("content"), dict):
                title = item["content"].get("title")
            if title:
                headlines.append(str(title))
    except Exception:
        pass
    return headlines


def check_earnings_blackout(tk: yf.Ticker, blackout_days: int = 3) -> dict:
    """실적 발표 D-3 이내 진입 차단(어닝 블랙아웃) 판별"""
    try:
        cal = tk.calendar
        next_date = None

        if isinstance(cal, dict):
            dates = cal.get("Earnings Date")
            if isinstance(dates, (list, tuple)) and dates:
                next_date = dates[0]
            elif dates is not None:
                next_date = dates
        elif isinstance(cal, pd.DataFrame) and not cal.empty:
            if "Earnings Date" in cal.index:
                next_date = cal.loc["Earnings Date"].iloc[0]
            elif "Earnings Date" in cal.columns:
                next_date = cal["Earnings Date"].iloc[0]

        if next_date is not None:
            if isinstance(next_date, pd.Timestamp):
                next_date = next_date.date()
            elif isinstance(next_date, datetime):
                next_date = next_date.date()
            elif isinstance(next_date, str):
                next_date = datetime.fromisoformat(next_date[:10]).date()

            today = datetime.now(timezone.utc).date()
            days_left = (next_date - today).days
            if 0 <= days_left <= blackout_days:
                return {
                    "is_blackout": True,
                    "days_left": days_left,
                    "earnings_date": str(next_date),
                    "msg": f"어닝 D-{days_left} 블랙아웃 ({next_date})",
                }
            if days_left > blackout_days:
                return {
                    "is_blackout": False,
                    "days_left": days_left,
                    "earnings_date": str(next_date),
                    "msg": f"실적까지 {days_left}일 ({next_date})",
                }
    except Exception:
        pass

    return {
        "is_blackout": False,
        "days_left": None,
        "earnings_date": None,
        "msg": "임박한 실적 일정 없음",
    }


def detect_ttm_squeeze_and_poc(df_daily: pd.DataFrame, fallback_price: float) -> dict:
    """TTM 변동성 스퀴즈(BB < KC) + 최근 60거래일 매물대 중심(Volume Profile POC)"""
    close = df_daily["Close"]
    high = df_daily["High"]
    low = df_daily["Low"]

    sma20 = close.rolling(20).mean()
    std20 = close.rolling(20).std()
    bb_upper = sma20 + 2.0 * std20
    bb_lower = sma20 - 2.0 * std20

    tr = pd.concat([
        high - low,
        (high - close.shift(1)).abs(),
        (low - close.shift(1)).abs(),
    ], axis=1).max(axis=1)
    atr20 = tr.rolling(20).mean()
    kc_upper = sma20 + 1.5 * atr20
    kc_lower = sma20 - 1.5 * atr20

    squeeze_on = (bb_upper < kc_upper) & (bb_lower > kc_lower)
    is_squeezing_now = bool(squeeze_on.iloc[-1])

    prev_window = squeeze_on.iloc[-4:-1] if len(squeeze_on) >= 4 else squeeze_on.iloc[:-1]
    squeeze_fired_up = (
        bool(prev_window.any())
        and (not is_squeezing_now)
        and (safe_float(close.iloc[-1]) > safe_float(sma20.iloc[-1]))
    )

    if squeeze_fired_up:
        squeeze_state = "FIRED_UP"
    elif is_squeezing_now:
        squeeze_state = "SQUEEZE_ON"
    else:
        squeeze_state = "NONE"

    poc_price = fallback_price
    recent = df_daily.tail(60)
    low_min = safe_float(recent["Low"].min())
    high_max = safe_float(recent["High"].max())
    if high_max > low_min and safe_float(recent["Volume"].sum()) > 0:
        bins = np.linspace(low_min, high_max, 25)
        vol_by_bin, edges = np.histogram(
            recent["Close"].to_numpy(),
            bins=bins,
            weights=recent["Volume"].fillna(0).to_numpy(),
        )
        if vol_by_bin.sum() > 0:
            poc_idx = int(np.argmax(vol_by_bin))
            poc_price = round(float((edges[poc_idx] + edges[poc_idx + 1]) / 2.0), 2)

    return {
        "squeeze_state": squeeze_state,
        "poc_price": poc_price,
        "above_poc": bool(fallback_price >= poc_price),
    }


def analyze_single_stock(
    symbol: str, regime: dict, equity: float, risk_pct: float
) -> dict | None:
    symbol = symbol.strip().upper()
    if not symbol:
        return None

    try:
        tk = yf.Ticker(symbol)
        df_daily = tk.history(period="4mo", interval="1d")
        if df_daily is None or len(df_daily) < 25:
            return None

        close_s = df_daily["Close"]
        high_s = df_daily["High"]
        low_s = df_daily["Low"]
        vol_s = df_daily["Volume"]

        price = safe_float(close_s.iloc[-1])
        prev_close = safe_float(close_s.iloc[-2], price)
        change_pct = round(((price / prev_close) - 1) * 100, 2) if prev_close > 0 else 0.0

        reasons = []
        warnings = []
        breakdown = {
            "regime": regime["regime_score"],  # 최대 15
            "micro": 0,                        # 최대 25
            "quant": 0,                        # 최대 30
            "options": 0,                      # 최대 15
            "news": 0,                         # 최대 15
        }

        # [조건 2] 수급·미시구조: 5분봉 VWAP + RVOL + 60일 매물대(POC) (25점)
        vwap_val = price
        try:
            df_5m = tk.history(period="5d", interval="5m")
            if df_5m is not None and not df_5m.empty:
                last_session_date = df_5m.index[-1].date()
                session_df = df_5m[df_5m.index.date == last_session_date]
                if not session_df.empty and session_df["Volume"].sum() > 0:
                    tp = (session_df["High"] + session_df["Low"] + session_df["Close"]) / 3.0
                    vwap_val = safe_float(
                        (tp * session_df["Volume"]).sum() / session_df["Volume"].sum(),
                        price,
                    )
                    price = safe_float(session_df["Close"].iloc[-1], price)
        except Exception:
            pass

        if price >= vwap_val:
            breakdown["micro"] += 10
            reasons.append(f"VWAP 상회 (${vwap_val:.2f})")
        else:
            warnings.append(f"VWAP 하회 (${vwap_val:.2f})")

        avg_vol_20 = safe_float(vol_s.iloc[-21:-1].mean(), 1.0)
        curr_vol = safe_float(vol_s.iloc[-1], 0.0)
        rvol = round(curr_vol / avg_vol_20, 2) if avg_vol_20 > 0 else 0.0
        if rvol >= 1.5:
            breakdown["micro"] += 8
            reasons.append(f"기관 거래량 유입 (RVOL {rvol}x)")
        elif rvol >= 1.1:
            breakdown["micro"] += 4
            reasons.append(f"평균 이상 거래량 (RVOL {rvol}x)")

        sq_poc = detect_ttm_squeeze_and_poc(df_daily, price)
        poc_price = sq_poc["poc_price"]
        if sq_poc["above_poc"]:
            breakdown["micro"] += 7
            reasons.append(f"60일 매물대(POC ${poc_price:.2f}) 상회 지지")
        else:
            warnings.append(f"상단 매물대 저항 (POC ${poc_price:.2f})")

        # [조건 3] 퀀트·스퀴즈: RS 알파 + Z-Score + TTM 스퀴즈 (30점)
        ret_20d = round(((close_s.iloc[-1] / close_s.iloc[-21]) - 1) * 100, 2)
        rs_alpha = round(ret_20d - regime["spy_ret_20d"], 2)
        if rs_alpha >= 2.0:
            breakdown["quant"] += 10
            reasons.append(f"SPY 대비 주도주 알파 (+{rs_alpha}%)")
        elif rs_alpha > 0:
            breakdown["quant"] += 5

        ma20 = safe_float(close_s.rolling(20).mean().iloc[-1], price)
        std20 = safe_float(close_s.rolling(20).std().iloc[-1], 0.0)
        z_score = round((price - ma20) / std20, 2) if std20 > 0 else 0.0
        if 0.0 <= z_score <= 2.2:
            breakdown["quant"] += 10
            reasons.append(f"건전 추세 구간 (Z {z_score})")
        elif z_score > 2.2:
            warnings.append(f"단기 과열 구간 (Z {z_score})")

        if sq_poc["squeeze_state"] == "FIRED_UP":
            breakdown["quant"] += 10
            reasons.append("TTM 변동성 스퀴즈 상방 돌파")
        elif sq_poc["squeeze_state"] == "SQUEEZE_ON":
            breakdown["quant"] += 5
            reasons.append("TTM 변동성 스퀴즈 압축 중")

        # [조건 4] 옵션 수급·변동성: 최근월물 C/P 비율 & UOA (15점)
        cp_ratio = None
        try:
            expirations = tk.options
            if expirations:
                chain = tk.option_chain(expirations[0])
                call_vol = safe_float(chain.calls["volume"].fillna(0).sum())
                put_vol = safe_float(chain.puts["volume"].fillna(0).sum())
                if put_vol > 0:
                    cp_ratio = round(call_vol / put_vol, 2)
                    if cp_ratio >= 1.3:
                        breakdown["options"] += 10
                        reasons.append(f"콜 옵션 우위 (C/P {cp_ratio})")
                    elif cp_ratio >= 1.0:
                        breakdown["options"] += 5

                uoa_calls = chain.calls[
                    (chain.calls["volume"].fillna(0) > chain.calls["openInterest"].fillna(0))
                    & (chain.calls["volume"].fillna(0) >= 500)
                ]
                if not uoa_calls.empty:
                    breakdown["options"] += 5
                    reasons.append(f"이상 콜수급 포착 ({len(uoa_calls)}개 행사가)")
        except Exception:
            pass

        # [조건 5] 이벤트·어닝 블랙아웃·뉴스 필터 (15점)
        earnings_info = check_earnings_blackout(tk, blackout_days=3)
        headlines = _extract_news_headlines(tk)
        bad_hits = [
            h for h in headlines
            if any(kw in h.lower() for kw in NEGATIVE_KEYWORDS)
        ]

        if earnings_info["is_blackout"]:
            breakdown["news"] = 0
            warnings.insert(0, f"⛔ {earnings_info['msg']} (신규 진입 차단)")
        else:
            breakdown["news"] += 5
            if bad_hits:
                warnings.append("악재 키워드 뉴스 감지")
            else:
                breakdown["news"] += 10
                if headlines:
                    reasons.append("뉴스·어닝 안전 필터 통과")

        total_score = sum(breakdown.values())

        if regime["status"] == "RISK_OFF":
            total_score = min(total_score, 65)
            warnings.append("VIX 고위험 구간으로 매수 점수 제한")

        if earnings_info["is_blackout"]:
            total_score = min(total_score, 55)

        # ATR 기반 포지션 사이징 + 분할익절(+1R) + 최종익절(+2.5R) + 샹들리에 트레일링
        tr = pd.concat([
            high_s - low_s,
            (high_s - close_s.shift(1)).abs(),
            (low_s - close_s.shift(1)).abs(),
        ], axis=1).max(axis=1)
        atr14 = safe_float(tr.rolling(14).mean().iloc[-1], price * 0.02)
        high_20d = safe_float(high_s.tail(20).max(), price)

        stop_dist = max(atr14 * 1.5, price * 0.01)
        stop_loss = round(max(0.01, price - stop_dist), 2)
        tp1_scaleout = round(price + (stop_dist * 1.0), 2)
        take_profit = round(price + (stop_dist * 2.5), 2)
        chandelier_stop = round(max(0.01, high_20d - (atr14 * 2.5)), 2)

        risk_usd = equity * (risk_pct / 100.0)
        raw_qty = int(risk_usd // stop_dist) if stop_dist > 0 else 1
        max_affordable_qty = int(equity // price) if price > 0 else 0
        rec_qty = max(0, min(raw_qty, max_affordable_qty))
        est_amount = round(rec_qty * price, 2)

        return {
            "ticker": symbol,
            "price": round(price, 2),
            "change_pct": change_pct,
            "total_score": total_score,
            "is_blackout": earnings_info["is_blackout"],
            "earnings": earnings_info,
            "breakdown": breakdown,
            "metrics": {
                "vwap": round(vwap_val, 2),
                "poc": poc_price,
                "rvol": rvol,
                "rs_alpha": rs_alpha,
                "z_score": z_score,
                "squeeze_state": sq_poc["squeeze_state"],
                "cp_ratio": cp_ratio,
                "atr14": round(atr14, 2),
            },
            "trade_plan": {
                "qty": rec_qty,
                "half_qty": max(1, rec_qty // 2) if rec_qty > 0 else 0,
                "est_amount": est_amount,
                "stop_loss": stop_loss,
                "tp1_scaleout": tp1_scaleout,
                "take_profit": take_profit,
                "chandelier_stop": chandelier_stop,
                "risk_usd": round(rec_qty * stop_dist, 2),
            },
            "reasons": reasons,
            "warnings": warnings,
            "latest_news": headlines[:3],
        }
    except Exception:
        return None


def run_scanner(
    tickers: list[str], equity: float = 50000.0, risk_pct: float = 1.0
) -> dict:
    regime = fetch_market_regime()
    results = []

    with ThreadPoolExecutor(max_workers=6) as executor:
        futures = [
            executor.submit(analyze_single_stock, t, regime, equity, risk_pct)
            for t in tickers
        ]
        for f in futures:
            res = f.result()
            if res:
                results.append(res)

    results.sort(key=lambda x: (not x["is_blackout"], x["total_score"]), reverse=True)
    return {
        "updated_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
        "regime": regime,
        "results": results,
    }


def fetch_chart_data(symbol: str, interval: str = "5m") -> dict:
    """타임프레임(5m/15m/1h/1d)에 맞춰 캔들과 VWAP 또는 SMA 20 시계열 생성"""
    symbol = symbol.strip().upper()
    cfg = TIMEFRAME_CONFIG.get(interval, TIMEFRAME_CONFIG["5m"])

    tk = yf.Ticker(symbol)
    df = tk.history(period=cfg["period"], interval=cfg["interval"])

    if df is None or df.empty:
        return {
            "ticker": symbol,
            "interval": interval,
            "is_daily": cfg["is_daily"],
            "overlay_name": cfg["overlay"],
            "overlay_color": cfg["color"],
            "candles": [],
            "overlay": [],
            "volumes": [],
        }

    df = df.sort_index()
    df = df[~df.index.duplicated(keep="last")].copy()

    if cfg["overlay"] == "VWAP":
        df["tp"] = (df["High"] + df["Low"] + df["Close"]) / 3.0
        df["tp_vol"] = df["tp"] * df["Volume"]
        session_dates = df.index.date
        cum_tp_vol = df.groupby(session_dates)["tp_vol"].cumsum()
        cum_vol = df.groupby(session_dates)["Volume"].cumsum().replace(0, np.nan)
        df["overlay_val"] = (cum_tp_vol / cum_vol).fillna(df["Close"])
    else:
        df["overlay_val"] = df["Close"].rolling(20).mean()

    candles = []
    overlay_line = []
    volumes = []

    for ts, row in df.iterrows():
        time_val = ts.strftime("%Y-%m-%d") if cfg["is_daily"] else int(ts.timestamp())
        o = round(safe_float(row["Open"]), 2)
        h = round(safe_float(row["High"]), 2)
        l = round(safe_float(row["Low"]), 2)
        c = round(safe_float(row["Close"]), 2)
        v = int(safe_float(row["Volume"]))

        if o <= 0 or h <= 0 or l <= 0 or c <= 0:
            continue

        candles.append({"time": time_val, "open": o, "high": h, "low": l, "close": c})
        volumes.append({
            "time": time_val,
            "value": v,
            "color": "rgba(16, 185, 129, 0.35)" if c >= o else "rgba(244, 63, 94, 0.35)",
        })

        if pd.notna(row["overlay_val"]):
            ov = round(safe_float(row["overlay_val"]), 2)
            if ov > 0:
                overlay_line.append({"time": time_val, "value": ov})

    return {
        "ticker": symbol,
        "interval": interval,
        "is_daily": cfg["is_daily"],
        "overlay_name": cfg["overlay"],
        "overlay_color": cfg["color"],
        "candles": candles,
        "overlay": overlay_line,
        "volumes": volumes,
    }
