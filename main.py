import asyncio
import os
from pathlib import Path
from fastapi import FastAPI, Query
from fastapi.responses import FileResponse
import uvicorn
from engine import (
    run_scanner,
    get_universe_snapshot,
    run_prescan_batch,
    run_scan_batch,
    fetch_chart_data,
    fetch_latest_prices,
)

BASE_DIR = Path(__file__).resolve().parent

app = FastAPI(title="US Institutional Swing Terminal v10.2 Lite")

DEFAULT_WATCHLIST = [
    "NVDA", "AAPL", "MSFT", "META", "AMZN",
    "GOOGL", "TSLA", "AMD", "PLTR", "AVGO", "NFLX", "JPM"
]


@app.get("/")
def serve_dashboard():
    return FileResponse(BASE_DIR / "index.html")


@app.get("/api/health")
def api_health():
    return {"status": "ok", "version": "v10.2 Lite"}


@app.get("/api/universe")
async def api_universe(
    mode: str = Query(default="custom"),
    tickers: str = Query(default=""),
):
    ticker_list = [t.strip().upper() for t in tickers.split(",") if t.strip()]
    data = await asyncio.to_thread(get_universe_snapshot, mode, ticker_list)
    return data


@app.get("/api/prescan_batch")
async def api_prescan_batch(
    tickers: str = Query(default=""),
    focus: str = Query(default="balanced"),
):
    ticker_list = [t.strip().upper() for t in tickers.split(",") if t.strip()]
    data = await asyncio.to_thread(run_prescan_batch, ticker_list, focus)
    return data


@app.get("/api/scan_batch")
async def api_scan_batch(
    tickers: str = Query(default=""),
    held: str = Query(default=""),
    equity: float = Query(default=50000.0, ge=100.0),
    risk_pct: float = Query(default=1.0, ge=0.1, le=10.0),
    include_sec: bool = Query(default=True),
):
    ticker_list = [t.strip().upper() for t in tickers.split(",") if t.strip()]
    held_list = [t.strip().upper() for t in held.split(",") if t.strip()]
    data = await asyncio.to_thread(
        run_scan_batch,
        ticker_list,
        equity,
        risk_pct,
        held_list,
        include_sec,
    )
    return data


@app.get("/api/scan")
async def api_scan(
    tickers: str = Query(default=",".join(DEFAULT_WATCHLIST)),
    held: str = Query(default=""),
    mode: str = Query(default="custom"),
    equity: float = Query(default=50000.0, ge=100.0),
    risk_pct: float = Query(default=1.0, ge=0.1, le=10.0),
    include_sec: bool = Query(default=True),
):
    ticker_list = [t.strip().upper() for t in tickers.split(",") if t.strip()]
    held_list = [t.strip().upper() for t in held.split(",") if t.strip()]
    data = await asyncio.to_thread(
        run_scanner,
        ticker_list,
        equity,
        risk_pct,
        held_list,
        mode,
        include_sec,
    )
    return data


@app.get("/api/prices")
async def api_prices(tickers: str = Query(default="")):
    ticker_list = [t.strip().upper() for t in tickers.split(",") if t.strip()]
    prices = await asyncio.to_thread(fetch_latest_prices, ticker_list)
    return {"prices": prices}


@app.get("/api/chart/{ticker}")
async def api_chart(
    ticker: str,
    interval: str = Query(default="5m", pattern="^(5m|15m|1h|1d|1wk|1mo)$"),
):
    data = await asyncio.to_thread(fetch_chart_data, ticker, interval)
    return data


if __name__ == "__main__":
    port = int(os.environ.get("PORT", "8000"))
    uvicorn.run(app, host="0.0.0.0", port=port)
