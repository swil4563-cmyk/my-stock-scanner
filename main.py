import asyncio
import os
from pathlib import Path
from fastapi import FastAPI, Query
from fastapi.responses import FileResponse
import uvicorn
from engine import run_scanner, fetch_chart_data

BASE_DIR = Path(__file__).resolve().parent

app = FastAPI(title="US Institutional Condition Scanner Pro")

DEFAULT_WATCHLIST = [
    "NVDA", "AAPL", "MSFT", "META", "AMZN",
    "GOOGL", "TSLA", "AMD", "PLTR", "AVGO", "NFLX", "JPM"
]


@app.get("/")
def serve_dashboard():
    return FileResponse(BASE_DIR / "index.html")


@app.get("/api/scan")
async def api_scan(
    tickers: str = Query(default=",".join(DEFAULT_WATCHLIST)),
    equity: float = Query(default=50000.0, ge=100.0),
    risk_pct: float = Query(default=1.0, ge=0.1, le=10.0),
):
    ticker_list = [t.strip().upper() for t in tickers.split(",") if t.strip()]
    data = await asyncio.to_thread(run_scanner, ticker_list, equity, risk_pct)
    return data


@app.get("/api/chart/{ticker}")
async def api_chart(
    ticker: str,
    interval: str = Query(default="5m", pattern="^(5m|15m|1h|1d)$"),
):
    data = await asyncio.to_thread(fetch_chart_data, ticker, interval)
    return data


if __name__ == "__main__":
    port = int(os.environ.get("PORT", "8000"))
    uvicorn.run(app, host="0.0.0.0", port=port)
