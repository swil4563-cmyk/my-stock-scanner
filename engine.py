from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
import gc
from html.parser import HTMLParser
import math
import re
import threading
import time
import xml.etree.ElementTree as ET
import numpy as np
import pandas as pd
import requests
import yfinance as yf

KST = timezone(timedelta(hours=9))
SEC_HEADERS = {
    "User-Agent": "USInstitutionalScannerPro/4.0 (personal-research-tool@example.com)",
    "Accept-Encoding": "gzip, deflate",
}
YAHOO_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"
}

NEGATIVE_KEYWORDS = [
    "dilution", "offering", "lawsuit", "sec investigation",
    "downgrade", "bankruptcy", "subpoena", "recall", "misses estimates"
]

TIMEFRAME_CONFIG = {
    "5m":  {"period": "5d",  "interval": "5m",  "overlay": "VWAP",   "color": "#38bdf8", "is_daily": False},
    "15m": {"period": "1mo", "interval": "15m", "overlay": "VWAP",   "color": "#38bdf8", "is_daily": False},
    "1h":  {"period": "3mo", "interval": "60m", "overlay": "SMA 20", "color": "#f59e0b", "is_daily": False},
    "1d":  {"period": "2y",  "interval": "1d",  "overlay": "SMA 20", "color": "#f59e0b", "is_daily": True},
    "1wk": {"period": "5y",  "interval": "1wk", "overlay": "SMA 20", "color": "#f59e0b", "is_daily": True},
    "1mo": {"period": "max", "interval": "1mo", "overlay": "SMA 20", "color": "#f59e0b", "is_daily": True},
}

SECTOR_ETF_MAP = {
    "Technology": "XLK",
    "Communication Services": "XLC",
    "Consumer Cyclical": "XLY",
    "Consumer Defensive": "XLP",
    "Financial Services": "XLF",
    "Healthcare": "XLV",
    "Industrials": "XLI",
    "Energy": "XLE",
    "Utilities": "XLU",
    "Real Estate": "XLRE",
    "Basic Materials": "XLB",
}

INDUSTRY_ETF_OVERRIDE = {
    "Semiconductors": "SMH",
    "Semiconductor Equipment & Materials": "SMH",
}

PRESET_UNIVERSES = {
    "bigtech": {
        "label": "빅테크 · 핵심 주도주",
        "tickers": ["NVDA", "AAPL", "MSFT", "META", "AMZN", "GOOGL", "TSLA", "AVGO", "NFLX", "ORCL", "CRM", "PLTR"],
    },
    "ai_semi": {
        "label": "AI · 반도체",
        "tickers": ["NVDA", "AMD", "AVGO", "TSM", "MU", "ASML", "MRVL", "ARM", "SMCI", "ANET", "KLAC", "QCOM"],
    },
    "momentum": {
        "label": "고변동 · 모멘텀 성장주",
        "tickers": ["PLTR", "MSTR", "COIN", "HOOD", "APP", "CRWD", "PANW", "RKLB", "SOFI", "IONQ", "NET", "HIMS"],
    },
    "value_macro": {
        "label": "금융 · 에너지 · 헬스케어 · 방산",
        "tickers": ["JPM", "GS", "V", "MA", "XOM", "CVX", "LLY", "UNH", "LMT", "RTX", "GE", "CAT"],
    },
}

_SEC_CIK_MAP: dict[str, str] = {}
_SEC_CIK_LOADED_AT: float = 0.0
_SEC_FORM4_CACHE: dict[str, tuple[float, dict]] = {}
_INFO_CACHE: dict[str, tuple[float, dict]] = {}
_ETF_RET_CACHE: dict[str, tuple[float, float]] = {}
_SEC_LOCK = threading.Lock()
_SEC_SEMAPHORE = threading.Semaphore(3)
_REGIME_CACHE: tuple[float, dict] | None = None
_HEATMAP_CACHE: tuple[float, list[dict]] | None = None
_STOCK_CACHE: dict[tuple, tuple[float, dict]] = {}

SECTOR_HEATMAP_LIST = [
    ("SMH", "반도체"),
    ("XLK", "기술"),
    ("XLC", "통신"),
    ("XLY", "경기소비"),
    ("XLF", "금융"),
    ("XLI", "산업재"),
    ("XLV", "헬스케어"),
    ("XLE", "에너지"),
    ("XLP", "필수소비"),
    ("XLU", "유틸리티"),
    ("XLRE", "부동산"),
]

_FAST_CACHE: dict[str, tuple[float, dict]] = {}
_WIKI_UNI_CACHE: dict[str, tuple[float, list[str]]] = {}

# 내장 나스닥 100 전체 목록 (Wikipedia 장애 시 100% 자동 백업)
NASDAQ100_FALLBACK = [
    "AAPL","MSFT","NVDA","AMZN","META","AVGO","GOOGL","GOOG","TSLA","COST",
    "NFLX","AMD","PEP","LIN","ADBE","CSCO","TMUS","QCOM","INTU","TXN",
    "AMGN","ISRG","CMCSA","HON","AMAT","BKNG","VRTX","PANW","ADP","MU",
    "GILD","ADI","SBUX","LRCX","REGN","MDLZ","KLAC","SNPS","CDNS","MELI",
    "INTC","CRWD","CTAS","PYPL","MAR","ORLY","CSX","CEG","ASML","NXPI",
    "MNST","ABNB","PCAR","FTNT","WDAY","ADSK","MRVL","AEP","ROP","CPRT",
    "PAYX","CHTR","ROST","DASH","KDP","AZN","ODFL","IDXX","FAST","EA",
    "KHC","FANG","EXC","VRSK","DDOG","GEHC","XEL","CCEP","TEAM","BKR",
    "CTSH","TTD","ZS","ANSS","ON","CDW","GFS","BIIB","TTWO","MDB",
    "CSGP","ARM","PLTR","APP","MSTR","AXON","PDD","DXCM","LULU","WBD",
]

# 내장 S&P 500 전체 목록 (Yahoo Finance 규격 BRK-B/BF-B 적용, Wikipedia 장애 시 자동 백업)
SP500_FALLBACK = [
    "MMM","AOS","ABT","ABBV","ACN","ADBE","AMD","AES","AFL","A",
    "APD","ABNB","AKAM","ALB","ARE","ALGN","ALLE","LNT","ALL","GOOGL",
    "GOOG","MO","AMZN","AMCR","AEE","AEP","AXP","AIG","AMT","AWK",
    "AMP","AME","AMGN","APH","ADI","ANSS","AON","APA","APO","AAPL",
    "AMAT","APTV","ACGL","ADM","ANET","AJG","AIZ","T","ATO","ADSK",
    "ADP","AZO","AVB","AVY","AXON","BKR","BALL","BAC","BAX","BDX",
    "BRK-B","BBY","TECH","BIIB","BLK","BX","BK","BA","BKNG","BWA",
    "BSX","BMY","AVGO","BR","BRO","BF-B","BLDR","BG","BXP","CHRW",
    "CDNS","CZR","CPT","CPB","COF","CAH","KMX","CCL","CARR","CAT",
    "CBOE","CBRE","CDW","CE","COR","CNC","CNP","CF","CRL","SCHW",
    "CHTR","CVX","CMG","CB","CHD","CI","CINF","CTAS","CSCO","C",
    "CFG","CLX","CME","CMS","KO","CTSH","CL","CMCSA","CAG","COP",
    "ED","STZ","CEG","COO","CPRT","GLW","CPAY","CTVA","CSGP","COST",
    "CTRA","CRWD","CCI","CSX","CMI","CVS","DHR","DRI","DVA","DAY",
    "DECK","DE","DELL","DAL","DVN","DXCM","FANG","DLR","DFS","DG",
    "DLTR","D","DPZ","DASH","DOV","DOW","DHI","DTE","DUK","DD",
    "EMN","ETN","EBAY","ECL","EIX","EW","EA","ELV","EMR","ENPH",
    "ETR","EOG","EPAM","EQT","EFX","EQIX","EQR","ERIE","ESS","EL",
    "EG","EVRG","ES","EXC","EXE","EXPE","EXPD","EXR","XOM","FFIV",
    "FDS","FICO","FAST","FRT","FDX","FIS","FITB","FSLR","FE","FI",
    "FMC","F","FTNT","FTV","FOXA","FOX","BEN","FCX","GRMN","IT",
    "GE","GEHC","GEV","GEN","GNRC","GD","GIS","GM","GPC","GILD",
    "GPN","GL","GDDY","GS","HAL","HIG","HAS","HCA","DOC","HSIC",
    "HSY","HES","HPE","HLT","HOLX","HD","HON","HRL","HST","HWM",
    "HPQ","HUBB","HUM","HBAN","HII","IBM","IEX","IDXX","ITW","INCY",
    "IR","PODD","INTC","ICE","IFF","IP","IPG","INTU","ISRG","IVZ",
    "INVH","IQV","IRM","JBHT","JBL","JKHY","J","JNJ","JCI","JPM",
    "JNPR","K","KVUE","KDP","KEY","KEYS","KMB","KIM","KMI","KKR",
    "KLAC","KHC","KR","LHX","LH","LRCX","LW","LVS","LDOS","LEN",
    "LII","LLY","LIN","LYV","LKQ","LMT","L","LOW","LULU","LYB",
    "MTB","MPC","MKTX","MAR","MMC","MLM","MAS","MA","MTCH","MKC",
    "MCD","MCK","MDT","MRK","META","MET","MTD","MGM","MCHP","MU",
    "MSFT","MAA","MRNA","MHK","MOH","TAP","MDLZ","MPWR","MNST","MCO",
    "MS","MOS","MSI","MSCI","NDAQ","NTAP","NFLX","NEM","NWSA","NWS",
    "NEE","NKE","NI","NDSN","NSC","NTRS","NOC","NCLH","NRG","NUE",
    "NVDA","NVR","NXPI","ORLY","OXY","ODFL","OMC","ON","OKE","ORCL",
    "OTIS","PCAR","PKG","PLTR","PANW","PARA","PH","PAYX","PAYC","PYPL",
    "PNR","PEP","PFE","PCG","PM","PSX","PNW","PNC","POOL","PPG",
    "PPL","PFG","PG","PGR","PLD","PRU","PEG","PTC","PSA","PHM",
    "PWR","QCOM","DGX","RL","RJF","RTX","O","REG","REGN","RF",
    "RSG","RMD","RVTY","ROK","ROL","ROP","ROST","RCL","SPGI","CRM",
    "SBAC","SLB","STX","SRE","NOW","SHW","SPG","SWKS","SJM","SW",
    "SNA","SOLV","SO","LUV","SWK","SBUX","STT","STLD","STE","SYK",
    "SMCI","SYF","SNPS","SYY","TMUS","TROW","TTWO","TPR","TRGP","TGT",
    "TEL","TDY","TFX","TER","TSLA","TXN","TPL","TXT","TMO","TJX",
    "TKO","TSCO","TT","TDG","TRV","TRMB","TFC","TYL","TSN","USB",
    "UBER","UDR","ULTA","UNP","UAL","UPS","URI","UNH","UHS","VLO",
    "VTR","VLTO","VRSN","VRSK","VZ","VRTX","VTRS","VICI","V","VST",
    "VMC","WRB","GWW","WAB","WBA","WMT","DIS","WBD","WM","WAT",
    "WEC","WFC","WELL","WST","WDC","WY","WSM","WMB","WTW","WDAY",
    "WYNN","XEL","XYL","YUM","ZBRA","ZBH","ZTS",
]

# 중소형 고성장 · 인기 모멘텀 추가 종목 (미국주 MAX 통합 모드용)
GROWTH_MIDCAP_EXTRA = [
    "COIN","HOOD","MSTR","RKLB","SOFI","IONQ","NET","HIMS","ASTS","OKLO",
    "SMR","SOUN","TEM","ALAB","RDDT","DUOL","AFRM","TOST","NU","CAVA",
    "ELF","DKNG","RBLX","SNOW","MDB","ZS","GTLB","TSM","ASML","SHOP",
    "SPOT","SE","MELI","ARM","PDD","BABA","CVNA","TSSI","UPST","CHWY",
    "CLS","VRT","MOD","FIX","EOSE","ACHR","JOBY","LUNR","NBIS","CRWV",
]


class _WikiTableSymbolParser(HTMLParser):
    """외부 파서(lxml/bs4) 없이 Wikipedia 종목 테이블에서 티커만 추출하는 경량 파서"""
    def __init__(self, target_table_id: str | None = None):
        super().__init__()
        self.target_table_id = target_table_id
        self.in_table = False
        self.table_depth = 0
        self.in_tr = False
        self.in_cell = False
        self.is_header_row = False
        self.current_row: list[str] = []
        self.current_cell_parts: list[str] = []
        self.rows: list[list[str]] = []
        self.found_tables: list[list[list[str]]] = []

    def handle_starttag(self, tag, attrs):
        attr_dict = dict(attrs)
        if tag == "table":
            if not self.in_table:
                cls = attr_dict.get("class", "")
                tid = attr_dict.get("id", "")
                if (self.target_table_id and tid == self.target_table_id) or (
                    not self.target_table_id and "wikitable" in cls
                ):
                    self.in_table = True
                    self.table_depth = 1
                    self.rows = []
            else:
                self.table_depth += 1
        elif self.in_table and self.table_depth == 1:
            if tag == "tr":
                self.in_tr = True
                self.current_row = []
            elif tag in ("td", "th") and self.in_tr:
                self.in_cell = True
                self.current_cell_parts = []

    def handle_endtag(self, tag):
        if tag == "table" and self.in_table:
            self.table_depth -= 1
            if self.table_depth == 0:
                self.in_table = False
                if self.rows:
                    self.found_tables.append(self.rows)
        elif self.in_table and self.table_depth == 1:
            if tag in ("td", "th") and self.in_cell:
                self.in_cell = False
                cell_text = "".join(self.current_cell_parts).strip()
                self.current_row.append(cell_text)
            elif tag == "tr" and self.in_tr:
                self.in_tr = False
                if self.current_row:
                    self.rows.append(self.current_row)

    def handle_data(self, data):
        if self.in_cell:
            self.current_cell_parts.append(data)


def _fetch_wiki_symbols(url: str, table_id: str | None, header_hints: tuple[str, ...], min_count: int) -> list[str] | None:
    try:
        resp = requests.get(url, headers=YAHOO_HEADERS, timeout=5)
        if resp.status_code != 200:
            return None
        parser = _WikiTableSymbolParser(target_table_id=table_id)
        parser.feed(resp.text)
        for rows in parser.found_tables:
            if len(rows) < min_count:
                continue
            headers = [h.lower() for h in rows[0]]
            col_idx = None
            for idx, h in enumerate(headers):
                if any(hint in h for hint in header_hints):
                    col_idx = idx
                    break
            if col_idx is None:
                continue
            symbols = []
            for row in rows[1:]:
                if col_idx >= len(row):
                    continue
                raw_sym = row[col_idx].strip().upper().replace(".", "-")
                raw_sym = re.sub(r"[^A-Z0-9-]", "", raw_sym)
                if raw_sym and 1 <= len(raw_sym) <= 6 and raw_sym not in symbols:
                    symbols.append(raw_sym)
            if len(symbols) >= min_count:
                return symbols
    except Exception:
        pass
    return None


def get_sp500_tickers() -> list[str]:
    """S&P 500 전체 종목 리스트 (Wikipedia 7일 캐시 + 내장 500종목 즉시 백업)"""
    now = time.time()
    cached = _WIKI_UNI_CACHE.get("sp500")
    if cached and (now - cached[0]) < 604800:
        return list(cached[1])
    live = _fetch_wiki_symbols(
        "https://en.wikipedia.org/wiki/List_of_S%26P_500_companies",
        table_id="constituents",
        header_hints=("symbol", "ticker"),
        min_count=450,
    )
    result = live if live else list(dict.fromkeys(SP500_FALLBACK))
    _WIKI_UNI_CACHE["sp500"] = (now, result)
    return list(result)


def get_nasdaq100_tickers() -> list[str]:
    """나스닥 100 전체 종목 리스트 (Wikipedia 7일 캐시 + 내장 100종목 즉시 백업)"""
    now = time.time()
    cached = _WIKI_UNI_CACHE.get("nasdaq100")
    if cached and (now - cached[0]) < 604800:
        return list(cached[1])
    live = _fetch_wiki_symbols(
        "https://en.wikipedia.org/wiki/Nasdaq-100",
        table_id="constituents",
        header_hints=("ticker", "symbol"),
        min_count=90,
    )
    result = live if live else list(dict.fromkeys(NASDAQ100_FALLBACK))
    _WIKI_UNI_CACHE["nasdaq100"] = (now, result)
    return list(result)


def get_us_max_tickers() -> list[str]:
    """S&P 500 + 나스닥 100 + 인기 중소형 성장주 통합 MAX (~550종목)"""
    merged = []
    for sym in get_sp500_tickers() + get_nasdaq100_tickers() + GROWTH_MIDCAP_EXTRA:
        if sym not in merged:
            merged.append(sym)
    return merged


def safe_float(val, default: float = 0.0) -> float:
    try:
        f = float(val)
        return default if (math.isnan(f) or math.isinf(f)) else f
    except Exception:
        return default


def safe_opt_float(val) -> float | None:
    if val is None:
        return None
    try:
        f = float(val)
        return None if (math.isnan(f) or math.isinf(f)) else f
    except Exception:
        return None


def now_kst_str() -> str:
    return datetime.now(KST).strftime("%Y-%m-%d %H:%M:%S KST")


def discover_market_tickers(mode: str = "most_actives", count: int = 12) -> list[str]:
    """당일 미국 시장 거래량 폭발(most_actives) / 급등(day_gainers) 종목 자동 발굴"""
    fallback = ["NVDA", "TSLA", "PLTR", "AMD", "AAPL", "MSFT", "META", "AMZN", "AVGO", "COIN", "MU", "SOFI"]
    scr_id = "day_gainers" if mode == "day_gainers" else "most_actives"
    try:
        url = (
            "https://query1.finance.yahoo.com/v1/finance/screener/predefined/saved"
            f"?formatted=false&scrIds={scr_id}&count={count + 8}"
        )
        resp = requests.get(url, headers=YAHOO_HEADERS, timeout=5)
        if resp.status_code == 200:
            payload = resp.json()
            quotes = payload.get("finance", {}).get("result", [{}])[0].get("quotes", [])
            tickers = []
            for q in quotes:
                sym = str(q.get("symbol", "")).upper().strip()
                price = safe_float(q.get("regularMarketPrice", 0))
                if sym and sym.isalpha() and len(sym) <= 5 and price >= 5.0:
                    if sym not in tickers:
                        tickers.append(sym)
                if len(tickers) >= count:
                    break
            if len(tickers) >= 4:
                return tickers
    except Exception:
        pass
    return fallback[:count]


def get_all_theme_tickers() -> list[str]:
    """4개 핵심 테마(빅테크·AI반도체·모멘텀·금융/에너지/방산) 중복 제거 전체 목록 (~44종목)"""
    merged = []
    for preset in PRESET_UNIVERSES.values():
        for t in preset["tickers"]:
            if t not in merged:
                merged.append(t)
    return merged


def discover_market_hot_all(max_count: int = 24) -> list[str]:
    """오늘 미국 시장 거래량 폭발 + 당일 급등 상위 종목을 합쳐 최대 24종목 자동 발굴"""
    actives = discover_market_tickers(mode="most_actives", count=15)
    gainers = discover_market_tickers(mode="day_gainers", count=15)
    merged = []
    for sym in actives + gainers:
        if sym not in merged:
            merged.append(sym)
        if len(merged) >= max_count:
            break
    return merged


def resolve_universe(mode: str = "custom", custom_tickers: list[str] | None = None) -> list[str]:
    """선택된 모드에 따라 스캔할 종목 리스트 결정"""
    if mode == "sp500":
        return get_sp500_tickers()
    if mode == "nasdaq100":
        return get_nasdaq100_tickers()
    if mode == "us_max":
        return get_us_max_tickers()
    if mode == "all_themes":
        return get_all_theme_tickers()
    if mode == "market_all":
        return discover_market_hot_all(max_count=24)
    if mode in ("most_actives", "day_gainers"):
        return discover_market_tickers(mode=mode, count=12)
    if mode in PRESET_UNIVERSES:
        return list(PRESET_UNIVERSES[mode]["tickers"])

    cleaned = []
    for t in (custom_tickers or []):
        s = t.strip().upper()
        if s and s not in cleaned:
            cleaned.append(s)
    return cleaned[:40]


def fetch_sector_heatmap(spy_ret_20d: float = 0.0) -> list[dict]:
    """11대 미국 핵심 섹터 ETF의 1일·20일 수익률 및 SPY 대비 초과강도 조회 (15분 캐시)"""
    global _HEATMAP_CACHE
    now = time.time()
    if _HEATMAP_CACHE and (now - _HEATMAP_CACHE[0]) < 900:
        return _HEATMAP_CACHE[1]

    symbols = [s for s, _ in SECTOR_HEATMAP_LIST]
    items = []
    try:
        raw = yf.download(symbols, period="2mo", interval="1d", progress=False, auto_adjust=True)
        if raw is not None and not raw.empty:
            close_df = raw["Close"] if isinstance(raw.columns, pd.MultiIndex) else pd.DataFrame({symbols[0]: raw["Close"]})
            for sym, ko_name in SECTOR_HEATMAP_LIST:
                if sym not in close_df.columns:
                    continue
                s = close_df[sym].dropna()
                if len(s) >= 21:
                    c_now = safe_float(s.iloc[-1])
                    c_prev = safe_float(s.iloc[-2], c_now)
                    c_20 = safe_float(s.iloc[-21], c_now)
                    ret_1d = round(((c_now / c_prev) - 1) * 100, 2) if c_prev > 0 else 0.0
                    ret_20d = round(((c_now / c_20) - 1) * 100, 2) if c_20 > 0 else 0.0
                    alpha_20d = round(ret_20d - spy_ret_20d, 2)
                    _ETF_RET_CACHE[sym] = (now, ret_20d)
                    items.append({
                        "etf": sym,
                        "name": ko_name,
                        "ret_1d": ret_1d,
                        "ret_20d": ret_20d,
                        "alpha_20d": alpha_20d,
                    })
    except Exception:
        pass

    items.sort(key=lambda x: x["ret_20d"], reverse=True)
    if items:
        _HEATMAP_CACHE = (now, items)
    return items


def fetch_market_regime(force_refresh: bool = False) -> dict:
    """[조건 1] 시장 레짐 데이터(VIX, 미국 10년물 국채금리, SPY 20일 수익률) 조회 (3분 캐시)"""
    global _REGIME_CACHE
    now = time.time()
    if not force_refresh and _REGIME_CACHE and (now - _REGIME_CACHE[0]) < 180:
        return dict(_REGIME_CACHE[1])

    regime = {
        "vix": 20.0,
        "us10y": 4.2,
        "us10y_chg": 0.0,
        "spy_ret_20d": 0.0,
        "status": "NORMAL",
        "regime_base_score": 5,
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

    # 레짐 기본 최대 8점 + 섹터 동행 4점 = 총 12점
    score = 0
    vix = regime["vix"]
    if vix < 20.0:
        score += 6
        regime["status"] = "RISK_ON"
        regime["note"] = "안정 장세 (VIX 저변동)"
    elif vix < 28.0:
        score += 3
        regime["status"] = "CAUTION"
        regime["note"] = "경계 장세 (변동성 확대)"
    else:
        score += 0
        regime["status"] = "RISK_OFF"
        regime["note"] = "위험 장세 (VIX 28 이상 - 진입 보수적 접근)"

    if regime["us10y_chg"] < 0.15:
        score += 2

    regime["regime_base_score"] = score
    _REGIME_CACHE = (time.time(), dict(regime))
    return regime


def get_etf_return_20d(etf_symbol: str) -> float | None:
    """섹터 ETF 20일 수익률 조회 (15분 캐시)"""
    now = time.time()
    cached = _ETF_RET_CACHE.get(etf_symbol)
    if cached and (now - cached[0]) < 900:
        return cached[1]
    try:
        hist = yf.Ticker(etf_symbol).history(period="2mo")
        if hist is not None and len(hist) >= 21:
            ret = round(safe_float((hist["Close"].iloc[-1] / hist["Close"].iloc[-21]) - 1) * 100, 2)
            _ETF_RET_CACHE[etf_symbol] = (now, ret)
            return ret
    except Exception:
        pass
    return None


def get_cached_company_profile(symbol: str, tk: yf.Ticker) -> dict:
    """종목의 섹터·기초 펀더멘털·공매도비율 조회 (정상 값은 6시간 캐시, 빈 값은 2분 후 재시도)"""
    now = time.time()
    cached = _INFO_CACHE.get(symbol)
    if cached:
        ttl = 21600 if cached[1].get("_has_data") else 120
        if (now - cached[0]) < ttl:
            return cached[1]

    meta = {
        "sector": "",
        "industry": "",
        "etf": "",
        "rev_growth_pct": None,
        "op_margin_pct": None,
        "forward_pe": None,
        "short_float_pct": None,
    }
    try:
        info = tk.info or {}
        sector_name = str(info.get("sector") or "")
        industry_name = str(info.get("industry") or "")
        etf = INDUSTRY_ETF_OVERRIDE.get(industry_name) or SECTOR_ETF_MAP.get(sector_name) or ""

        rev_g = safe_opt_float(info.get("revenueGrowth"))
        op_m = safe_opt_float(info.get("operatingMargins"))
        fwd_pe = safe_opt_float(info.get("forwardPE"))
        if fwd_pe is None:
            fwd_pe = safe_opt_float(info.get("trailingPE"))

        short_fl = safe_opt_float(info.get("shortPercentOfFloat"))
        if short_fl is not None and short_fl <= 1.5:
            short_fl_pct = round(short_fl * 100.0, 1)
        elif short_fl is not None:
            short_fl_pct = round(short_fl, 1)
        else:
            short_fl_pct = None

        meta = {
            "sector": sector_name,
            "industry": industry_name,
            "etf": etf,
            "rev_growth_pct": round(rev_g * 100.0, 1) if rev_g is not None else None,
            "op_margin_pct": round(op_m * 100.0, 1) if op_m is not None else None,
            "forward_pe": round(fwd_pe, 1) if (fwd_pe is not None and 0 < fwd_pe < 500) else (round(fwd_pe, 1) if (fwd_pe is not None and fwd_pe < 0) else None),
            "short_float_pct": short_fl_pct,
        }
    except Exception:
        pass

    meta["_has_data"] = any(
        meta.get(k) is not None
        for k in ("rev_growth_pct", "op_margin_pct", "forward_pe", "short_float_pct")
    )
    if len(_INFO_CACHE) > 650:
        oldest = sorted(_INFO_CACHE.items(), key=lambda kv: kv[1][0])[:100]
        for k, _ in oldest:
            _INFO_CACHE.pop(k, None)
    _INFO_CACHE[symbol] = (now, meta)
    return meta


def evaluate_fundamentals(profile: dict) -> tuple[int, list[str], list[str], bool]:
    """기초 펀더멘털 3종 채점 (최대 10점): 매출성장률(+4) · 영업이익률(+3) · 선행PER(+3)"""
    score = 0
    reasons = []
    warnings = []

    rev_g = profile.get("rev_growth_pct")
    op_m = profile.get("op_margin_pct")
    fwd_pe = profile.get("forward_pe")

    if rev_g is not None:
        if rev_g >= 10.0:
            score += 4
            reasons.append(f"매출 고성장 (+{rev_g:.1f}%)")
        elif rev_g > 0:
            score += 2
        elif rev_g <= -5.0:
            warnings.append(f"매출 역성장 ({rev_g:.1f}%)")

    if op_m is not None:
        if op_m >= 10.0:
            score += 3
            reasons.append(f"우수 영업이익률 ({op_m:.1f}%)")
        elif op_m > 0:
            score += 1
        elif op_m < 0:
            warnings.append(f"영업적자 기업 ({op_m:.1f}%)")

    if fwd_pe is not None:
        if 0 < fwd_pe <= 40.0:
            score += 3
        elif 40.0 < fwd_pe <= 70.0:
            score += 1
        elif fwd_pe < 0:
            warnings.append("순이익 적자 (PER 음수)")
        elif fwd_pe > 100.0:
            warnings.append(f"고밸류 주의 (PER {fwd_pe:.0f})")

    is_quality = (
        (rev_g is not None and rev_g > 0)
        and (op_m is not None and op_m > 0)
    )
    return score, reasons, warnings, is_quality


def _load_sec_cik_map():
    """SEC 공식 company_tickers.json 1회 로딩 및 24시간 캐시"""
    global _SEC_CIK_MAP, _SEC_CIK_LOADED_AT
    now = time.time()
    if _SEC_CIK_MAP and (now - _SEC_CIK_LOADED_AT) < 86400:
        return
    with _SEC_LOCK:
        if _SEC_CIK_MAP and (time.time() - _SEC_CIK_LOADED_AT) < 86400:
            return
        try:
            resp = requests.get(
                "https://www.sec.gov/files/company_tickers.json",
                headers=SEC_HEADERS,
                timeout=6,
            )
            if resp.status_code == 200:
                raw = resp.json()
                mapping = {}
                for item in raw.values():
                    t = str(item.get("ticker", "")).upper().strip()
                    cik = str(item.get("cik_str", "")).strip()
                    if t and cik.isdigit():
                        mapping[t] = cik.zfill(10)
                if mapping:
                    _SEC_CIK_MAP = mapping
                    _SEC_CIK_LOADED_AT = time.time()
        except Exception:
            pass


def check_sec_form4_insider_buy(symbol: str, lookback_days: int = 45) -> dict:
    """미국 SEC EDGAR 공식 무료 API로 최근 45일 임원 장내 직접매수(Form 4, Code P) 날짜·분할 합산 확인"""
    now = time.time()
    cached = _SEC_FORM4_CACHE.get(symbol)
    if cached:
        ttl = 21600 if cached[1].get("_ok", True) else 120
        if (now - cached[0]) < ttl:
            return cached[1]

    default_res = {"has_insider_buy": False, "summary": None, "count": 0, "_ok": True}
    fail_res = {"has_insider_buy": False, "summary": None, "count": 0, "_ok": False}
    _load_sec_cik_map()
    cik = _SEC_CIK_MAP.get(symbol)
    if not cik:
        _SEC_FORM4_CACHE[symbol] = (now, default_res)
        return default_res

    def _prune_sec_cache():
        if len(_SEC_FORM4_CACHE) > 650:
            oldest = sorted(_SEC_FORM4_CACHE.items(), key=lambda kv: kv[1][0])[:100]
            for k, _ in oldest:
                _SEC_FORM4_CACHE.pop(k, None)

    try:
        with _SEC_SEMAPHORE:
            sub_url = f"https://data.sec.gov/submissions/CIK{cik}.json"
            sub_resp = requests.get(sub_url, headers=SEC_HEADERS, timeout=4)
            if sub_resp.status_code != 200:
                _prune_sec_cache()
                _SEC_FORM4_CACHE[symbol] = (now, fail_res)
                return fail_res

            recent = sub_resp.json().get("filings", {}).get("recent", {})
            forms = recent.get("form", [])
            dates = recent.get("filingDate", [])
            accs = recent.get("accessionNumber", [])
            docs = recent.get("primaryDocument", [])

            cutoff = (datetime.now(timezone.utc) - timedelta(days=lookback_days)).strftime("%Y-%m-%d")
            candidates = []
            for f_type, f_date, acc, doc in zip(forms, dates, accs, docs):
                if f_date < cutoff:
                    break
                if f_type == "4" and doc:
                    candidates.append((f_date, acc, doc))
                if len(candidates) >= 8:
                    break

            cik_int = str(int(cik))
            grouped_by_owner = {}

            for f_date, acc, doc in candidates:
                acc_clean = acc.replace("-", "")
                xml_name = doc.split("/")[-1]
                if not xml_name.lower().endswith(".xml"):
                    continue
                xml_url = f"https://www.sec.gov/Archives/edgar/data/{cik_int}/{acc_clean}/{xml_name}"
                x_resp = requests.get(xml_url, headers=SEC_HEADERS, timeout=4)
                if x_resp.status_code != 200:
                    continue

                try:
                    root = ET.fromstring(x_resp.content)
                    owner_el = root.find(".//rptOwnerName")
                    owner = owner_el.text.strip() if (owner_el is not None and owner_el.text) else "임원"

                    file_shares = 0
                    file_val = 0.0
                    file_tx_count = 0

                    for tx in root.findall(".//nonDerivativeTransaction"):
                        code_el = tx.find(".//transactionCoding/transactionCode")
                        if code_el is not None and code_el.text and code_el.text.strip().upper() == "P":
                            sh_el = tx.find(".//transactionAmounts/transactionShares/value")
                            pr_el = tx.find(".//transactionAmounts/transactionPricePerShare/value")
                            shares = int(safe_float(sh_el.text if sh_el is not None else 0))
                            px = safe_float(pr_el.text if pr_el is not None else 0)
                            if shares > 0:
                                file_shares += shares
                                file_val += shares * px
                                file_tx_count += 1

                    if file_shares > 0:
                        if owner not in grouped_by_owner:
                            grouped_by_owner[owner] = {
                                "owner": owner,
                                "dates": set(),
                                "shares": 0,
                                "value_usd": 0.0,
                                "tx_count": 0,
                            }
                        grouped_by_owner[owner]["dates"].add(f_date)
                        grouped_by_owner[owner]["shares"] += file_shares
                        grouped_by_owner[owner]["value_usd"] += file_val
                        grouped_by_owner[owner]["tx_count"] += file_tx_count
                except Exception:
                    continue

            if grouped_by_owner:
                purchases = sorted(
                    grouped_by_owner.values(),
                    key=lambda x: (max(x["dates"]), x["value_usd"], x["shares"]),
                    reverse=True,
                )
                top = purchases[0]
                sorted_dates = sorted(top["dates"])
                date_label = sorted_dates[0] if len(sorted_dates) == 1 else f"{sorted_dates[0]}~{sorted_dates[-1]}"
                val_str = f" (${top['value_usd']:,.0f})" if top["value_usd"] > 0 else ""
                split_note = f" · {top['tx_count']}건 합산" if top["tx_count"] > 1 else ""
                extra_note = f" 외 {len(purchases) - 1}명" if len(purchases) > 1 else ""
                res = {
                    "has_insider_buy": True,
                    "count": sum(p["tx_count"] for p in purchases),
                    "summary": f"{date_label} {top['owner']} {top['shares']:,}주 장내매수{val_str}{split_note}{extra_note}",
                    "_ok": True,
                }
                _prune_sec_cache()
                _SEC_FORM4_CACHE[symbol] = (now, res)
                return res
    except Exception:
        _prune_sec_cache()
        _SEC_FORM4_CACHE[symbol] = (now, fail_res)
        return fail_res

    _prune_sec_cache()
    _SEC_FORM4_CACHE[symbol] = (now, default_res)
    return default_res

def _extract_news_headlines(ticker_obj: yf.Ticker) -> list[str]:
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


def build_pullback_plan(
    price: float,
    ma20: float,
    poc_price: float,
    atr14: float,
    equity: float,
    risk_pct: float,
) -> dict:
    """POC(60일 매물대)와 20일 이동평균선 기반 보수적 눌림목 추천 진입가 및 새 손절가 산출"""
    max_depth = max(atr14 * 2.8, price * 0.12)
    min_valid = max(0.01, price - max_depth)
    max_valid = price * 0.996

    candidates = []
    if min_valid <= ma20 <= max_valid:
        candidates.append(("20일 이평선", ma20))
    if min_valid <= poc_price <= max_valid:
        candidates.append(("60일 매물대(POC)", poc_price))

    if len(candidates) == 2:
        if abs(ma20 - poc_price) <= max(atr14 * 0.6, price * 0.02):
            pb_entry = round((ma20 + poc_price) / 2.0, 2)
            basis = "POC·20일선 겹침 지지"
            strength = "STRONG"
        else:
            best_label, best_val = max(candidates, key=lambda x: x[1])
            pb_entry = round(best_val, 2)
            basis = best_label
            strength = "GOOD"
    elif len(candidates) == 1:
        basis, val = candidates[0]
        pb_entry = round(val, 2)
        strength = "GOOD"
    else:
        pb_dist = min(max(atr14 * 0.85, price * 0.02), price * 0.08)
        pb_entry = round(max(0.01, price - pb_dist), 2)
        if price < ma20 and price < poc_price:
            basis = "지지선 하회 (반등 확인 후 분할)"
            strength = "CAUTION"
        else:
            basis = "단기 변동성 눌림 (-0.85 ATR)"
            strength = "NORMAL"

    pb_stop_dist = max(atr14 * 1.2, pb_entry * 0.015)
    pb_stop_loss = round(max(0.01, pb_entry - pb_stop_dist), 2)
    pb_tp1 = round(pb_entry + pb_stop_dist * 1.0, 2)
    pb_tp2 = round(pb_entry + pb_stop_dist * 2.5, 2)

    risk_usd = equity * (risk_pct / 100.0)
    raw_qty = int(risk_usd // pb_stop_dist) if pb_stop_dist > 0 else 1
    max_affordable_qty = int(equity // pb_entry) if pb_entry > 0 else 0
    pb_qty = max(0, min(raw_qty, max_affordable_qty))

    discount_pct = round(((pb_entry / price) - 1) * 100, 1) if price > 0 else 0.0
    near_zone = abs(discount_pct) <= 3.0

    return {
        "entry": pb_entry,
        "discount_pct": discount_pct,
        "basis": basis,
        "strength": strength,
        "near_zone": near_zone,
        "stop_loss": pb_stop_loss,
        "tp1": pb_tp1,
        "tp2": pb_tp2,
        "qty": pb_qty,
        "est_amount": round(pb_qty * pb_entry, 2),
        "risk_usd": round(pb_qty * pb_stop_dist, 2),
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


def fetch_held_returns_df(held_tickers: list[str]) -> pd.DataFrame:
    """보유종목 60일 일간 수익률 DataFrame 1회 일괄 조회 (상관계수 검사용)"""
    cleaned = []
    for t in held_tickers:
        s = t.strip().upper()
        if s and s not in cleaned:
            cleaned.append(s)
    if not cleaned:
        return pd.DataFrame()

    try:
        raw = yf.download(cleaned, period="4mo", interval="1d", progress=False, auto_adjust=True)
        if raw is None or raw.empty:
            return pd.DataFrame()
        if isinstance(raw.columns, pd.MultiIndex):
            close_df = raw["Close"]
        else:
            close_df = pd.DataFrame({cleaned[0]: raw["Close"]})
        if isinstance(close_df, pd.Series):
            close_df = close_df.to_frame(name=cleaned[0])
        return close_df.pct_change().dropna(how="all").tail(60)
    except Exception:
        return pd.DataFrame()


def compute_max_correlation(symbol: str, stock_close: pd.Series, held_returns_df: pd.DataFrame) -> dict | None:
    """개별 종목과 보유종목들 간의 최근 60일 수익률 상관계수 계산"""
    if held_returns_df is None or held_returns_df.empty:
        return None
    try:
        stock_ret = stock_close.pct_change().dropna().tail(60).copy()
        stock_ret.index = pd.to_datetime(stock_ret.index).tz_localize(None).normalize()

        held_norm = held_returns_df.copy()
        held_norm.index = pd.to_datetime(held_norm.index).tz_localize(None).normalize()

        best_ticker = None
        best_corr = -1.0
        for col in held_norm.columns:
            if str(col).upper() == symbol:
                continue
            joined = pd.concat([stock_ret.rename("s"), held_norm[col].rename("h")], axis=1).dropna()
            if len(joined) >= 20:
                c = safe_float(joined["s"].corr(joined["h"]), 0.0)
                if c > best_corr:
                    best_corr = c
                    best_ticker = str(col).upper()

        if best_ticker is not None and best_corr >= 0.75:
            return {
                "ticker": best_ticker,
                "corr": round(best_corr, 2),
                "warning": f"보유종목 {best_ticker}와 상관관계 {best_corr:.2f} (중복 리스크)",
            }
    except Exception:
        pass
    return None


def analyze_single_stock(
    symbol: str,
    regime: dict,
    equity: float,
    risk_pct: float,
    held_returns_df: pd.DataFrame,
    include_sec: bool = True,
) -> dict | None:
    symbol = symbol.strip().upper()
    if not symbol:
        return None

    try:
        tk = yf.Ticker(symbol)
        # 50일·200일 이동평균선 및 52주 신고가 산출을 위해 1년 이상 일봉 조회
        df_daily = tk.history(period="18mo", interval="1d")
        if df_daily is None or len(df_daily) < 25:
            return None

        close_s = df_daily["Close"]
        high_s = df_daily["High"]
        low_s = df_daily["Low"]
        vol_s = df_daily["Volume"]

        daily_last_close = safe_float(close_s.iloc[-1])
        prev_close = safe_float(close_s.iloc[-2], daily_last_close)
        price = daily_last_close

        reasons = []
        warnings = []
        # 총점 100점 체계: 레짐(12) + 수급(23) + 추세퀀트(30) + 옵션(12) + 실적체력(10) + 이벤트(13) = 100
        breakdown = {
            "regime": regime["regime_base_score"],  # 최대 12 (기본8 + 섹터4)
            "micro": 0,                             # 최대 23 (VWAP9 + RVOL7 + POC7)
            "quant": 0,                             # 최대 30 (정배열8 + RS6 + Z6 + 스퀴즈6 + 52주4)
            "options": 0,                           # 최대 12 (C/P8 + UOA4)
            "fund": 0,                              # 최대 10 (매출4 + 이익률3 + 선행PER3)
            "news": 0,                              # 최대 13 (어닝4 + 뉴스6 + SEC3)
        }

        # 1회 info 조회로 섹터 + 펀더멘털 + 공매도비율 모두 획득
        profile = get_cached_company_profile(symbol, tk)
        etf_sym = profile.get("etf") or ""
        etf_ret = get_etf_return_20d(etf_sym) if etf_sym else None
        sector_aligned = (etf_ret is not None) and (etf_ret >= regime["spy_ret_20d"])
        sector_info = {
            "sector": profile.get("sector", ""),
            "etf": etf_sym or None,
            "etf_ret_20d": etf_ret,
            "aligned": sector_aligned,
        }
        if sector_aligned:
            breakdown["regime"] += 4
            reasons.append(f"섹터 동행 강세 ({etf_sym} {etf_ret:+.1f}%)")

        # ---------------------------------------------------------
        # [조건 2] 수급·미시구조: 5분봉 VWAP + 장외 갭 + RVOL + 60일 POC (23점)
        # ---------------------------------------------------------
        vwap_val = price
        ext_price = None
        ext_gap_pct = 0.0
        session_tag = "REG"

        try:
            df_5m = tk.history(period="5d", interval="5m", prepost=True)
            if df_5m is not None and not df_5m.empty:
                df_5m = df_5m.sort_index()
                df_et = df_5m.tz_convert("America/New_York") if df_5m.index.tz is not None else df_5m
                last_ts = df_et.index[-1]
                last_date = last_ts.date()
                day_df = df_et[df_et.index.date == last_date]

                reg_df = day_df.between_time("09:30", "15:59")
                if reg_df.empty:
                    prev_days = df_et[df_et.index.date < last_date]
                    if not prev_days.empty:
                        prev_d = prev_days.index[-1].date()
                        reg_df = prev_days[prev_days.index.date == prev_d].between_time("09:30", "15:59")

                if not reg_df.empty and reg_df["Volume"].sum() > 0:
                    tp = (reg_df["High"] + reg_df["Low"] + reg_df["Close"]) / 3.0
                    vwap_val = safe_float(
                        (tp * reg_df["Volume"]).sum() / reg_df["Volume"].sum(),
                        price,
                    )
                    price = safe_float(reg_df["Close"].iloc[-1], price)

                latest_ext_px = safe_float(df_et["Close"].iloc[-1], price)
                hm = last_ts.hour * 60 + last_ts.minute
                if hm < 9 * 60 + 30:
                    session_tag = "PRE"
                    ext_price = round(latest_ext_px, 2)
                    ref_px = daily_last_close if daily_last_close > 0 else prev_close
                    ext_gap_pct = round(((ext_price / ref_px) - 1) * 100, 2) if ref_px > 0 else 0.0
                elif hm >= 16 * 60:
                    session_tag = "POST"
                    ext_price = round(latest_ext_px, 2)
                    ext_gap_pct = round(((ext_price / price) - 1) * 100, 2) if price > 0 else 0.0
                else:
                    session_tag = "REG"
                    if not reg_df.empty and prev_close > 0:
                        open_px = safe_float(reg_df["Open"].iloc[0], price)
                        ext_gap_pct = round(((open_px / prev_close) - 1) * 100, 2)
        except Exception:
            pass

        change_pct = round(((price / prev_close) - 1) * 100, 2) if prev_close > 0 else 0.0

        if session_tag == "PRE" and ext_gap_pct >= 2.0:
            reasons.append(f"프리마켓 갭상승 (+{ext_gap_pct:.1f}%)")
        elif session_tag == "PRE" and ext_gap_pct <= -2.0:
            warnings.append(f"프리마켓 갭하락 ({ext_gap_pct:.1f}%)")
        elif session_tag == "POST" and abs(ext_gap_pct) >= 2.0:
            (reasons if ext_gap_pct > 0 else warnings).append(f"애프터마켓 {ext_gap_pct:+.1f}%")

        above_vwap = bool(price >= vwap_val)
        if above_vwap:
            breakdown["micro"] += 9
            reasons.append(f"VWAP 상회 (${vwap_val:.2f})")
        else:
            warnings.append(f"VWAP 하회 (${vwap_val:.2f})")

        avg_vol_20 = safe_float(vol_s.iloc[-21:-1].mean(), 1.0)
        curr_vol = safe_float(vol_s.iloc[-1], 0.0)
        rvol = round(curr_vol / avg_vol_20, 2) if avg_vol_20 > 0 else 0.0
        if rvol >= 1.5:
            breakdown["micro"] += 7
            reasons.append(f"기관 거래량 유입 (RVOL {rvol}x)")
        elif rvol >= 1.1:
            breakdown["micro"] += 3
            reasons.append(f"평균 이상 거래량 (RVOL {rvol}x)")

        sq_poc = detect_ttm_squeeze_and_poc(df_daily, price)
        poc_price = sq_poc["poc_price"]
        if sq_poc["above_poc"]:
            breakdown["micro"] += 7
            reasons.append(f"60일 매물대(POC ${poc_price:.2f}) 지지")
        else:
            warnings.append(f"상단 매물대 저항 (POC ${poc_price:.2f})")

        # ---------------------------------------------------------
        # [조건 3] 추세·퀀트: 50·200일선 정배열 + RS알파 + Z + 스퀴즈 + 52주 고점 (30점)
        # ---------------------------------------------------------
        ma20 = safe_float(close_s.rolling(20).mean().iloc[-1], price)
        ma50 = safe_float(close_s.rolling(50).mean().iloc[-1], 0.0) if len(close_s) >= 50 else None
        ma200 = safe_float(close_s.rolling(200).mean().iloc[-1], 0.0) if len(close_s) >= 200 else None

        perfect_alignment = False
        ma_trend_label = "데이터 부족"
        if ma50 and ma200:
            if price > ma50 > ma200:
                perfect_alignment = True
                ma_trend_label = "정배열 상승"
                breakdown["quant"] += 8
                reasons.append("50·200일선 정배열 상승 추세")
            elif price > ma200:
                ma_trend_label = "200일선 상회"
                breakdown["quant"] += 4
            elif price < ma50 < ma200:
                ma_trend_label = "역배열 하락"
                warnings.append("50·200일선 역배열 하락 추세")
            else:
                ma_trend_label = "200일선 하회"
                warnings.append("200일선 아래 (장기 추세 약세)")
        elif ma50:
            if price > ma50:
                ma_trend_label = "50일선 상회"
                breakdown["quant"] += 4
            else:
                ma_trend_label = "50일선 하회"

        ret_20d = round(((close_s.iloc[-1] / close_s.iloc[-21]) - 1) * 100, 2)
        rs_alpha = round(ret_20d - regime["spy_ret_20d"], 2)
        if rs_alpha >= 2.0:
            breakdown["quant"] += 6
            reasons.append(f"SPY 대비 주도주 알파 (+{rs_alpha}%)")
        elif rs_alpha > 0:
            breakdown["quant"] += 3

        std20 = safe_float(close_s.rolling(20).std().iloc[-1], 0.0)
        z_score = round((price - ma20) / std20, 2) if std20 > 0 else 0.0
        if 0.0 <= z_score <= 2.2:
            breakdown["quant"] += 6
            reasons.append(f"건전 추세 구간 (Z {z_score})")
        elif z_score > 2.2:
            warnings.append(f"단기 과열 구간 (Z {z_score})")

        if sq_poc["squeeze_state"] == "FIRED_UP":
            breakdown["quant"] += 6
            reasons.append("TTM 변동성 스퀴즈 상방 돌파")
        elif sq_poc["squeeze_state"] == "SQUEEZE_ON":
            breakdown["quant"] += 3
            reasons.append("TTM 변동성 스퀴즈 압축 중")

        # 52주(252거래일) 신고가 대비 위치
        high_52w = safe_float(high_s.tail(252).max(), price)
        pct_from_52w_high = round(((price / high_52w) - 1) * 100, 1) if high_52w > 0 else 0.0
        near_52w_high = pct_from_52w_high >= -15.0
        if pct_from_52w_high >= -15.0:
            breakdown["quant"] += 4
            reasons.append(f"52주 신고가 근접 ({pct_from_52w_high:+.1f}%)")
        elif pct_from_52w_high >= -25.0:
            breakdown["quant"] += 2
        elif pct_from_52w_high <= -40.0:
            warnings.append(f"52주 고점 대비 {pct_from_52w_high:.1f}% (상단 매물 부담)")

        # 공매도 비율 & 숏스퀴즈 포착
        short_float_pct = profile.get("short_float_pct")
        short_squeeze_candidate = False
        if short_float_pct is not None and short_float_pct >= 15.0:
            if sq_poc["squeeze_state"] in ("FIRED_UP", "SQUEEZE_ON") or rvol >= 1.5:
                short_squeeze_candidate = True
                reasons.append(f"💥 숏스퀴즈 잠재력 (공매도 {short_float_pct:.1f}%)")

        # ---------------------------------------------------------
        # [조건 4] 옵션 수급·변동성: 최근월물 C/P 비율 & UOA (12점)
        # ---------------------------------------------------------
        cp_ratio = None
        has_uoa = False
        try:
            expirations = tk.options
            if expirations:
                chain = tk.option_chain(expirations[0])
                call_vol = safe_float(chain.calls["volume"].fillna(0).sum())
                put_vol = safe_float(chain.puts["volume"].fillna(0).sum())
                if put_vol > 0:
                    cp_ratio = round(call_vol / put_vol, 2)
                    if cp_ratio >= 1.3:
                        breakdown["options"] += 8
                        reasons.append(f"콜 옵션 우위 (C/P {cp_ratio})")
                    elif cp_ratio >= 1.0:
                        breakdown["options"] += 4

                uoa_calls = chain.calls[
                    (chain.calls["volume"].fillna(0) > chain.calls["openInterest"].fillna(0))
                    & (chain.calls["volume"].fillna(0) >= 500)
                ]
                if not uoa_calls.empty:
                    has_uoa = True
                    breakdown["options"] += 4
                    reasons.append(f"이상 콜수급 포착 ({len(uoa_calls)}개 행사가)")
        except Exception:
            pass

        # ---------------------------------------------------------
        # [조건 5] 기업 체력(기초 펀더멘털 3종) (10점)
        # ---------------------------------------------------------
        fund_score, fund_reasons, fund_warnings, is_quality_fund = evaluate_fundamentals(profile)
        breakdown["fund"] = fund_score
        reasons.extend(fund_reasons)
        warnings.extend(fund_warnings)

        # ---------------------------------------------------------
        # [조건 6] 이벤트·어닝 블랙아웃·뉴스·SEC Form 4 내부자매수 (13점)
        # ---------------------------------------------------------
        earnings_info = check_earnings_blackout(tk, blackout_days=3)
        headlines = _extract_news_headlines(tk)
        bad_hits = [
            h for h in headlines
            if any(kw in h.lower() for kw in NEGATIVE_KEYWORDS)
        ]

        sec_info = (
            check_sec_form4_insider_buy(symbol, lookback_days=45)
            if include_sec
            else {"has_insider_buy": False, "summary": None, "count": 0}
        )

        if earnings_info["is_blackout"]:
            breakdown["news"] = 0
            warnings.insert(0, f"⛔ {earnings_info['msg']} (신규 진입 차단)")
        else:
            breakdown["news"] += 4
            if bad_hits:
                warnings.append("악재 키워드 뉴스 감지")
            else:
                breakdown["news"] += 6
                if headlines:
                    reasons.append("뉴스·어닝 안전 필터 통과")
            if sec_info["has_insider_buy"]:
                breakdown["news"] += 3
                reasons.insert(0, f"🏛 SEC 내부자 장내매수 ({sec_info['summary']})")

        corr_warn = compute_max_correlation(symbol, close_s, held_returns_df)
        if corr_warn:
            warnings.insert(0, f"🔗 {corr_warn['warning']}")

        total_score = sum(breakdown.values())

        if regime["status"] == "RISK_OFF":
            total_score = min(total_score, 65)
            warnings.append("VIX 고위험 구간으로 매수 점수 제한")

        if earnings_info["is_blackout"]:
            total_score = min(total_score, 55)

        # ATR 기반 포지션 사이징 + 3단계 출구 전략 + 눌림목 진입 시나리오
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

        pullback_plan = build_pullback_plan(
            price=price,
            ma20=ma20,
            poc_price=poc_price,
            atr14=atr14,
            equity=equity,
            risk_pct=risk_pct,
        )

        return {
            "ticker": symbol,
            "price": round(price, 2),
            "change_pct": change_pct,
            "total_score": total_score,
            "is_blackout": earnings_info["is_blackout"],
            "earnings": earnings_info,
            "sector": sector_info,
            "sec_insider": sec_info,
            "correlation": corr_warn,
            "extended": {
                "session": session_tag,
                "price": ext_price,
                "gap_pct": ext_gap_pct,
            },
            "fundamentals": {
                "rev_growth_pct": profile.get("rev_growth_pct"),
                "op_margin_pct": profile.get("op_margin_pct"),
                "forward_pe": profile.get("forward_pe"),
                "short_float_pct": short_float_pct,
                "is_quality": is_quality_fund,
            },
            "flags": {
                "above_vwap": above_vwap,
                "rvol_surge": rvol >= 1.5,
                "above_poc": sq_poc["above_poc"],
                "squeeze_active": sq_poc["squeeze_state"] in ("FIRED_UP", "SQUEEZE_ON"),
                "call_dominant": (cp_ratio is not None and cp_ratio >= 1.3),
                "has_uoa": has_uoa,
                "sector_aligned": sector_aligned,
                "insider_buy": sec_info["has_insider_buy"],
                "gap_up": ext_gap_pct >= 2.0,
                "near_pullback": pullback_plan["near_zone"],
                "ma_aligned": perfect_alignment,
                "quality_fund": is_quality_fund,
                "near_52w_high": near_52w_high,
                "high_short": (short_float_pct is not None and short_float_pct >= 15.0),
                "short_squeeze_candidate": short_squeeze_candidate,
            },
            "breakdown": breakdown,
            "metrics": {
                "vwap": round(vwap_val, 2),
                "poc": poc_price,
                "ma20": round(ma20, 2),
                "ma50": round(ma50, 2) if ma50 else None,
                "ma200": round(ma200, 2) if ma200 else None,
                "ma_trend": ma_trend_label,
                "high_52w": round(high_52w, 2),
                "pct_from_52w_high": pct_from_52w_high,
                "rvol": rvol,
                "rs_alpha": rs_alpha,
                "z_score": z_score,
                "squeeze_state": sq_poc["squeeze_state"],
                "cp_ratio": cp_ratio,
                "atr14": round(atr14, 2),
            },
            "pullback_plan": pullback_plan,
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


def get_universe_snapshot(mode: str = "custom", custom_tickers: list[str] | None = None) -> dict:
    """배치 스캔 시작 전 시장 레짐 + 11대 섹터 자금 흐름 히트맵 + 대상 종목 리스트를 빠르게 반환"""
    regime = fetch_market_regime()
    heatmap = fetch_sector_heatmap(regime["spy_ret_20d"])
    tickers = resolve_universe(mode=mode, custom_tickers=custom_tickers)
    is_funnel = mode in ("sp500", "nasdaq100", "us_max")
    return {
        "updated_at": now_kst_str(),
        "mode": mode,
        "is_funnel": is_funnel,
        "tickers": tickers,
        "total_count": len(tickers),
        "regime": regime,
        "sector_heatmap": heatmap,
    }


def _extract_ticker_df_from_download(raw: pd.DataFrame, symbol: str, batch_size: int) -> pd.DataFrame | None:
    """yfinance.download 결과(단일/멀티인덱스, group_by 양방향)에서 특정 종목 OHLCV 안전 추출"""
    if raw is None or raw.empty:
        return None
    try:
        if not isinstance(raw.columns, pd.MultiIndex):
            return raw if batch_size == 1 else None
        lvl0 = raw.columns.get_level_values(0)
        lvl1 = raw.columns.get_level_values(1)
        if symbol in lvl0:
            return raw[symbol]
        if symbol in lvl1:
            return raw.xs(symbol, level=1, axis=1)
    except Exception:
        pass
    return None


def _score_fast_single(symbol: str, df_sub: pd.DataFrame, spy_ret_20d: float) -> dict | None:
    """1단계 고속 전수 필터용 단일 종목 경량 지표 및 3종 선별 점수 계산"""
    if df_sub is None or df_sub.empty:
        return None
    try:
        needed = ["High", "Low", "Close", "Volume"]
        if any(c not in df_sub.columns for c in needed):
            return None
        cols_to_take = ["Open"] + needed if "Open" in df_sub.columns else needed
        df = df_sub[cols_to_take].dropna(subset=["Close"])
        if len(df) < 30:
            return None

        close_s = df["Close"]
        open_s = df["Open"].fillna(close_s) if "Open" in df.columns else close_s
        high_s = df["High"].fillna(close_s)
        low_s = df["Low"].fillna(close_s)
        vol_s = df["Volume"].fillna(0)

        price = safe_float(close_s.iloc[-1])
        if price < 3.0:
            return None

        prev_close = safe_float(close_s.iloc[-2], price)
        open_today = safe_float(open_s.iloc[-1], price)
        change_pct = round(((price / prev_close) - 1) * 100, 2) if prev_close > 0 else 0.0
        open_gap_pct = round(((open_today / prev_close) - 1) * 100, 2) if prev_close > 0 else 0.0
        gap_up = bool(open_gap_pct >= 2.0)

        ma20 = safe_float(close_s.rolling(20).mean().iloc[-1], price)
        std20 = safe_float(close_s.rolling(20).std().iloc[-1], 0.0)
        ma50 = safe_float(close_s.rolling(50).mean().iloc[-1], 0.0) if len(close_s) >= 50 else 0.0
        ma200 = safe_float(close_s.rolling(200).mean().iloc[-1], 0.0) if len(close_s) >= 200 else 0.0

        above_200 = bool(ma200 > 0 and price > ma200)
        ma_aligned = bool(ma50 > 0 and ma200 > 0 and price > ma50 > ma200)

        avg_vol_20 = safe_float(vol_s.iloc[-21:-1].mean(), 1.0)
        curr_vol = safe_float(vol_s.iloc[-1], 0.0)
        rvol = round(curr_vol / avg_vol_20, 2) if avg_vol_20 > 0 else 0.0
        rvol_surge = rvol >= 1.5

        ret_20d = round(((price / safe_float(close_s.iloc[-21], price)) - 1) * 100, 2)
        rs_alpha = round(ret_20d - spy_ret_20d, 2)
        z_score = round((price - ma20) / std20, 2) if std20 > 0 else 0.0

        sq_poc = detect_ttm_squeeze_and_poc(df, price)
        poc_price = sq_poc["poc_price"]
        above_poc = sq_poc["above_poc"]
        squeeze_state = sq_poc["squeeze_state"]
        squeeze_active = squeeze_state in ("FIRED_UP", "SQUEEZE_ON")

        high_52w = safe_float(high_s.tail(252).max(), price)
        pct_from_52w = round(((price / high_52w) - 1) * 100, 1) if high_52w > 0 else 0.0
        near_52w_high = bool(pct_from_52w >= -15.0)

        # 눌림목 근접 판별: 현재가가 20일선 또는 60일 매물대(POC) 바로 위 0~3.5% 이내에 위치
        dist_ma20 = ((price / ma20) - 1) * 100 if ma20 > 0 else 99.0
        dist_poc = ((price / poc_price) - 1) * 100 if poc_price > 0 else 99.0
        near_pullback = (-1.0 <= dist_ma20 <= 3.5) or (-1.0 <= dist_poc <= 3.5)

        # (1) 종합 강세 선별 점수 (0~100)
        s_bal = 0
        if ma_aligned:
            s_bal += 25
        elif above_200:
            s_bal += 12
        if rs_alpha >= 3.0:
            s_bal += 15
        elif rs_alpha > 0:
            s_bal += 8
        if rvol >= 1.8:
            s_bal += 15
        elif rvol >= 1.3:
            s_bal += 8
        if above_poc:
            s_bal += 15
        if squeeze_state == "FIRED_UP":
            s_bal += 15
        elif squeeze_state == "SQUEEZE_ON":
            s_bal += 8
        if pct_from_52w >= -15.0:
            s_bal += 10
        elif pct_from_52w >= -25.0:
            s_bal += 5
        if 0.0 <= z_score <= 2.2:
            s_bal += 5

        # (2) 눌림목 후보 선별 점수 (0~100)
        s_pb = 0
        if ma_aligned:
            s_pb += 26
        elif above_200:
            s_pb += 12
        if near_pullback:
            s_pb += 28
        if above_poc:
            s_pb += 16
        if -0.5 <= z_score <= 1.2:
            s_pb += 14
        if rs_alpha > 0:
            s_pb += 10
        if pct_from_52w >= -18.0:
            s_pb += 6

        # (3) 스퀴즈·거래량 폭발 선별 점수 (0~100)
        s_brk = 0
        if squeeze_state == "FIRED_UP":
            s_brk += 28
        elif squeeze_state == "SQUEEZE_ON":
            s_brk += 16
        if rvol >= 2.0:
            s_brk += 24
        elif rvol >= 1.5:
            s_brk += 16
        elif rvol >= 1.2:
            s_brk += 8
        if rs_alpha >= 3.0:
            s_brk += 16
        elif rs_alpha > 0:
            s_brk += 8
        if pct_from_52w >= -15.0:
            s_brk += 14
        if ma_aligned:
            s_brk += 12
        if above_poc:
            s_brk += 6

        return {
            "ticker": symbol,
            "price": round(price, 2),
            "change_pct": change_pct,
            "open_gap_pct": open_gap_pct,
            "poc": poc_price,
            "ma20": round(ma20, 2),
            "rvol": rvol,
            "rs_alpha": rs_alpha,
            "pct_from_52w": pct_from_52w,
            "above_200": above_200,
            "ma_aligned": ma_aligned,
            "above_poc": above_poc,
            "squeeze_active": squeeze_active,
            "squeeze_state": squeeze_state,
            "rvol_surge": rvol_surge,
            "near_pullback": near_pullback,
            "near_52w_high": near_52w_high,
            "gap_up": gap_up,
            "scores": {
                "balanced": s_bal,
                "pullback": s_pb,
                "breakout": s_brk,
            },
        }
    except Exception:
        return None


def run_prescan_batch(tickers: list[str], focus: str = "balanced") -> dict:
    """1단계 고속 전수 필터 배치 (최대 60종목 일괄 다운로드 → 10분 캐시 + 즉시 메모리 해제)"""
    cleaned = []
    for t in tickers:
        s = t.strip().upper().replace(".", "-")
        if s and s not in cleaned:
            cleaned.append(s)
    cleaned = cleaned[:60]

    regime = fetch_market_regime()
    spy_ret_20d = regime["spy_ret_20d"]
    focus_key = focus if focus in ("balanced", "pullback", "breakout") else "balanced"

    now = time.time()
    cached_items = []
    to_fetch = []

    for sym in cleaned:
        hit = _FAST_CACHE.get(sym)
        if hit and (now - hit[0]) < 600:
            cached_items.append(hit[1])
        else:
            to_fetch.append(sym)

    fresh_items = []
    if to_fetch:
        raw = None
        try:
            raw = yf.download(
                to_fetch,
                period="1y",
                interval="1d",
                group_by="ticker",
                progress=False,
                auto_adjust=True,
                threads=True,
            )
            for sym in to_fetch:
                sub = _extract_ticker_df_from_download(raw, sym, len(to_fetch))
                scored = _score_fast_single(sym, sub, spy_ret_20d)
                if scored:
                    _FAST_CACHE[sym] = (time.time(), scored)
                    fresh_items.append(scored)
        except Exception:
            pass
        finally:
            if raw is not None:
                del raw
            gc.collect()

        # Render 512MB RAM 보호를 위해 캐시 크기 상한 유지
        if len(_FAST_CACHE) > 850:
            cutoff = time.time() - 600
            for k in list(_FAST_CACHE.keys()):
                if _FAST_CACHE[k][0] < cutoff:
                    _FAST_CACHE.pop(k, None)

    out = []
    for item in cached_items + fresh_items:
        out.append({
            **item,
            "fast_score": item["scores"].get(focus_key, item["scores"]["balanced"]),
        })

    return {
        "updated_at": now_kst_str(),
        "focus": focus_key,
        "count": len(out),
        "items": out,
    }


def run_scan_batch(
    tickers: list[str],
    equity: float = 50000.0,
    risk_pct: float = 1.0,
    held_tickers: list[str] | None = None,
    include_sec: bool = True,
) -> dict:
    """소규모 배치(최대 10종목) 분석 — 2분 캐시로 무료 서버 타임아웃 및 Yahoo 429 차단 방지"""
    cleaned = []
    for t in tickers:
        s = t.strip().upper()
        if s and s not in cleaned:
            cleaned.append(s)
    cleaned = cleaned[:10]

    regime = fetch_market_regime()
    held_clean = sorted({h.strip().upper() for h in (held_tickers or []) if h.strip()})
    held_key = ",".join(held_clean)

    now = time.time()
    cached_results = []
    to_fetch = []

    for sym in cleaned:
        ckey = (sym, round(equity, 2), round(risk_pct, 2), held_key, bool(include_sec))
        hit = _STOCK_CACHE.get(ckey)
        if hit and (now - hit[0]) < 120:
            cached_results.append(hit[1])
        else:
            to_fetch.append((sym, ckey))

    fresh_results = []
    if to_fetch:
        held_returns_df = fetch_held_returns_df(held_clean)
        if include_sec:
            _load_sec_cik_map()

        with ThreadPoolExecutor(max_workers=4) as executor:
            futures = [
                (ckey, executor.submit(
                    analyze_single_stock,
                    sym,
                    regime,
                    equity,
                    risk_pct,
                    held_returns_df,
                    include_sec,
                ))
                for sym, ckey in to_fetch
            ]
            for ckey, f in futures:
                res = f.result()
                if res:
                    _STOCK_CACHE[ckey] = (time.time(), res)
                    fresh_results.append(res)

        # 캐시 크기 상한 관리 (메모리 절약)
        if len(_STOCK_CACHE) > 200:
            cutoff_ts = time.time() - 180
            for k in list(_STOCK_CACHE.keys()):
                if _STOCK_CACHE[k][0] < cutoff_ts:
                    _STOCK_CACHE.pop(k, None)

    combined = cached_results + fresh_results
    # v10 Lite: 점수와 매수 차단(R:R < 1:2, 어닝 임박, 가격/손절 불가) 분리 판정
    for item in combined:
        entry_p = float(item.get("price") or 0)
        sl_p = float(item.get("stop_loss") or 0)
        tp2_p = float(item.get("tp2") or 0)
        risk = max(0.0, entry_p - sl_p)
        reward = max(0.0, tp2_p - entry_p)
        rr = round(reward / risk, 2) if risk > 0 else 0.0
        item["rr_ratio"] = rr

        block_reasons = []
        if item.get("is_blackout"):
            block_reasons.append("실적 발표 임박")
        if risk <= 0 or sl_p <= 0:
            block_reasons.append("손절가 산출 불가")
        elif rr < 2.0:
            block_reasons.append(f"손익비 부족 (1:{rr})")
        if not item.get("session_tag"):
            item["session_tag"] = "CLOSE_FALLBACK"
        item["buy_blocked"] = len(block_reasons) > 0
        item["block_reasons"] = block_reasons

    combined.sort(key=lambda x: (not x["buy_blocked"], x["total_score"]), reverse=True)
    return {
        "updated_at": now_kst_str(),
        "regime": regime,
        "results": combined,
    }


def run_scanner(
    tickers: list[str],
    equity: float = 50000.0,
    risk_pct: float = 1.0,
    held_tickers: list[str] | None = None,
    mode: str = "custom",
    include_sec: bool = True,
) -> dict:
    if mode in ("most_actives", "day_gainers"):
        target_tickers = discover_market_tickers(mode=mode, count=12)
    elif mode in PRESET_UNIVERSES:
        target_tickers = list(PRESET_UNIVERSES[mode]["tickers"])
    else:
        target_tickers = []
        for t in tickers:
            s = t.strip().upper()
            if s and s not in target_tickers:
                target_tickers.append(s)

    target_tickers = target_tickers[:20]

    regime = fetch_market_regime()
    held_returns_df = fetch_held_returns_df(held_tickers or [])

    if include_sec:
        _load_sec_cik_map()

    results = []
    with ThreadPoolExecutor(max_workers=5) as executor:
        futures = [
            executor.submit(
                analyze_single_stock,
                t,
                regime,
                equity,
                risk_pct,
                held_returns_df,
                include_sec,
            )
            for t in target_tickers
        ]
        for f in futures:
            res = f.result()
            if res:
                results.append(res)

    results.sort(key=lambda x: (not x["is_blackout"], x["total_score"]), reverse=True)
    return {
        "updated_at": now_kst_str(),
        "mode": mode,
        "scanned_tickers": target_tickers,
        "regime": regime,
        "results": results,
    }


def fetch_latest_prices(tickers: list[str]) -> dict[str, float]:
    """매매일지 보유 포지션 실시간 평가손익 계산용 현재가 일괄 조회"""
    prices = {}
    cleaned = [t.strip().upper() for t in tickers if t.strip()]
    if not cleaned:
        return prices

    def _one(sym: str):
        try:
            tk = yf.Ticker(sym)
            h = tk.history(period="2d", interval="5m", prepost=True)
            if h is not None and not h.empty:
                return sym, round(safe_float(h["Close"].iloc[-1]), 2)
            d = tk.history(period="5d", interval="1d")
            if d is not None and not d.empty:
                return sym, round(safe_float(d["Close"].iloc[-1]), 2)
        except Exception:
            pass
        return sym, None

    with ThreadPoolExecutor(max_workers=5) as ex:
        for sym, px in ex.map(_one, cleaned[:25]):
            if px and px > 0:
                prices[sym] = px
    return prices


def fetch_chart_data(symbol: str, interval: str = "5m") -> dict:
    """타임프레임(5m/15m/1h/1d/1mo)에 맞춰 캔들과 VWAP / SMA 20 + 일봉·월봉 SMA 50/200 생성"""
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
            "sma50": [],
            "sma200": [],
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

    include_long_mas = interval in ("1d", "1wk", "1mo")
    if include_long_mas:
        df["sma50"] = df["Close"].rolling(50).mean()
        df["sma200"] = df["Close"].rolling(200).mean()

    candles = []
    overlay_line = []
    sma50_line = []
    sma200_line = []
    volumes = []
    seen_times = set()

    for ts, row in df.iterrows():
        time_val = ts.strftime("%Y-%m-%d") if cfg["is_daily"] else int(ts.timestamp())
        if time_val in seen_times:
            continue
        o = round(safe_float(row["Open"]), 2)
        h = round(safe_float(row["High"]), 2)
        l = round(safe_float(row["Low"]), 2)
        c = round(safe_float(row["Close"]), 2)
        v = int(safe_float(row["Volume"]))

        if o <= 0 or h <= 0 or l <= 0 or c <= 0:
            continue

        seen_times.add(time_val)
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

        if include_long_mas:
            if pd.notna(row["sma50"]):
                v50 = round(safe_float(row["sma50"]), 2)
                if v50 > 0:
                    sma50_line.append({"time": time_val, "value": v50})
            if pd.notna(row["sma200"]):
                v200 = round(safe_float(row["sma200"]), 2)
                if v200 > 0:
                    sma200_line.append({"time": time_val, "value": v200})

    return {
        "ticker": symbol,
        "interval": interval,
        "is_daily": cfg["is_daily"],
        "overlay_name": cfg["overlay"],
        "overlay_color": cfg["color"],
        "candles": candles,
        "overlay": overlay_line,
        "sma50": sma50_line,
        "sma200": sma200_line,
        "volumes": volumes,
    }
