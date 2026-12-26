"""
🤖 Ultron AI：用 Kronos（清華開源的 K 線預測模型，MIT 授權）預測市值前 15 大主流幣（＋黃金）接下來的走勢。
在 GitHub Actions 上跑（.github/workflows/ultron.yml），每 15 分鐘一輪，結果存到 ultron-data 分支：
  ultron.json      最新的預測（網站「🤖 Ultron AI」頁、AI聚集地的 ultron 工具讀這個）
  ultron-hist.json 過去的預測＋到期後實際的結果（算命中率用）
只是參考，不會影響任何自動下單。

用法：python scripts/ultron.py <Kronos 程式資料夾> <輸出資料夾> <最多跑幾分鐘>
"""
import json, math, os, subprocess, sys, time, urllib.request, urllib.error
from datetime import datetime, timezone

KRONOS_DIR, OUT_DIR, MAX_MIN = sys.argv[1], sys.argv[2], float(sys.argv[3])
sys.path.insert(0, KRONOS_DIR)

import numpy as np
import pandas as pd
import torch
from model import Kronos, KronosTokenizer, KronosPredictor

TOP_N = 15                    # 市值前幾大（CoinGecko 排名，去掉穩定幣、包裝幣；Bitunix 沒上架的跳過、往後補）
EXTRA = ['XAUUSDT']           # 另外固定加的：黃金
FALLBACK = ['BTC', 'ETH', 'XRP', 'BNB', 'SOL', 'DOGE', 'TRX', 'ADA', 'LINK', 'AVAX', 'SUI', 'XLM', 'HBAR', 'TON', 'LTC', 'BCH', 'DOT', 'UNI']   # CoinGecko 讀不到時用
NOT_COIN = {'USDT', 'USDC', 'USDE', 'DAI', 'FDUSD', 'USDS', 'PYUSD', 'TUSD', 'USD1', 'USDD', 'BUIDL', 'USDX', 'RLUSD', 'USDF', 'USDG', 'USDTB', 'SUSDE', 'SUSDS', 'BSC-USD',
            'WBTC', 'WETH', 'WBETH', 'WEETH', 'STETH', 'WSTETH', 'CBBTC', 'RETH', 'METH', 'LBTC', 'SOLVBTC', 'JITOSOL', 'BNSOL', 'XAUT', 'PAXG', 'LEO', 'FIGR_HELOC'}
SYMS = []                     # 每次執行開始時決定（main → pick_syms）
ALL_TFS = {                   # 週期：一根幾毫秒、往後預測幾根
    '5m': {'ms': 5 * 60000, 'h': 12},            # 未來 1 小時
    '15m': {'ms': 15 * 60000, 'h': 16},          # 未來 4 小時
    '30m': {'ms': 30 * 60000, 'h': 16},          # 未來 8 小時
    '1h': {'ms': 60 * 60000, 'h': 24},           # 未來 24 小時
    '4h': {'ms': 4 * 60 * 60000, 'h': 12},       # 未來 2 天
}
# 這次執行算哪些週期（環境變數 ULTRON_TFS，用逗號分開）：第一個每一輪都算，其他的到期才算、一輪只算其中一個（避免一輪超過 15 分鐘）
# 主要的那條（ultron.yml）：15m,1h,4h → ultron-data 分支；第二條（ultron-fast.yml）：5m,30m → ultron-fast 分支（GitHub 一台機器算不完，所以分兩台同時跑）
TFS = {k: ALL_TFS[k] for k in (os.environ.get('ULTRON_TFS') or '15m,1h,4h').split(',') if k in ALL_TFS}
FAST = next(iter(TFS))
SLOW = [k for k in TFS if k != FAST]
BRANCH = os.environ.get('ULTRON_BRANCH') or 'ultron-data'
LOOKBACK = 512                # Kronos-small 一次最多看 512 根
PATHS = 8                     # 每個幣模擬 8 條可能的走勢：看幾條往上＝上漲機率，中位數＝預測價
MODEL, TOKENIZER = 'NeoQuasar/Kronos-small', 'NeoQuasar/Kronos-Tokenizer-base'
HIST_DAYS = 8
PAST = 48                     # 圖上畫最近幾根實際的 K 線收盤價
UA = {'User-Agent': 'ultron-ai/1.0'}
T0 = time.time()


def log(*a):
    print(datetime.now(timezone.utc).strftime('%H:%M:%S'), *a, flush=True)


def get_json(url, timeout=15):
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read().decode())


# ---------- K 線：幣安合約 → Bitunix 合約 → 幣安現貨（GitHub 的機器在美國，幣安合約常常擋美國 IP） ----------
def kl_binance_fut(sym, tf, n):
    a = get_json(f'https://fapi.binance.com/fapi/v1/klines?symbol={sym}&interval={tf}&limit={n}')
    return [(int(x[0]), float(x[1]), float(x[2]), float(x[3]), float(x[4]), float(x[5]), float(x[7])) for x in a]


def kl_bitunix(sym, tf, n):
    out, end = {}, None
    for _ in range(math.ceil(n / 200) + 1):
        url = f'https://fapi.bitunix.com/api/v1/futures/market/kline?symbol={sym}&interval={tf}&limit=200' + (f'&endTime={end}' if end else '')
        r = get_json(url)
        time.sleep(0.15)                                           # 別打太快（一輪要抓幾十個幣）
        if not r or r.get('code') != 0 or not isinstance(r.get('data'), list) or not r['data']:
            if out:
                break
            raise RuntimeError(f"Bitunix：{(r or {}).get('msg') or (r or {}).get('code')}")
        rows = [(int(x['time']), float(x['open']), float(x['high']), float(x['low']), float(x['close']), float(x.get('baseVol') or 0), float(x.get('quoteVol') or 0)) for x in r['data']]
        for row in rows:
            out[row[0]] = row
        oldest = min(x[0] for x in rows)
        if len(out) >= n or len(rows) < 2:
            break
        end = oldest - 1
    return sorted(out.values())


def kl_binance_spot(sym, tf, n):
    a = get_json(f'https://data-api.binance.vision/api/v3/klines?symbol={sym}&interval={tf}&limit={n}')
    return [(int(x[0]), float(x[1]), float(x[2]), float(x[3]), float(x[4]), float(x[5]), float(x[7])) for x in a]


def pick_syms():
    """市值前 TOP_N 大、而且 Bitunix 有合約的幣（每次執行開始時選一次）"""
    have = set()
    try:
        r = get_json('https://fapi.bitunix.com/api/v1/futures/market/tickers')
        have = {str(x.get('symbol') or '') for x in (r.get('data') or [])}
    except Exception as e:
        log('Bitunix 幣種清單讀取失敗', e)
    cands = []
    try:
        a = get_json('https://api.coingecko.com/api/v3/coins/markets?vs_currency=usd&order=market_cap_desc&per_page=60&page=1', timeout=20)
        cands = [str(x.get('symbol') or '').upper() for x in a]
        log('CoinGecko 市值排名', ' '.join(cands[:30]))
    except Exception as e:
        log('CoinGecko 讀取失敗，用內建清單', e)
    if len(cands) < TOP_N:
        cands = FALLBACK
    out = []
    for c in cands:
        if c in NOT_COIN or c.startswith('USD') or not c.isalnum():
            continue
        sym = c + 'USDT'
        if have and sym not in have:
            continue
        if sym not in out:
            out.append(sym)
        if len(out) >= TOP_N:
            break
    return out + [x for x in EXTRA if x not in out and (not have or x in have)]


SRC_OK = {}                   # 每個幣記住上次成功的資料源，下次先用它


def klines(sym, tf):
    n = LOOKBACK + 200        # 多抓一些：最後一根還沒收完要丟掉，舊的用來對答案（命中率）
    srcs = [('binance', kl_binance_fut), ('bitunix', kl_bitunix)] + ([] if sym == 'XAUUSDT' else [('binance-spot', kl_binance_spot)])
    if sym in SRC_OK:
        srcs.sort(key=lambda s: s[0] != SRC_OK[sym])
    errs = []
    for name, f in srcs:
        try:
            rows = f(sym, tf, min(n, 1500))
            now = int(time.time() * 1000)
            rows = [r for r in rows if r[0] + TFS[tf]['ms'] <= now]   # 只要已經收完的 K 線
            if len(rows) < 200:
                raise RuntimeError(f'只拿到 {len(rows)} 根')
            SRC_OK[sym] = name
            return name, rows
        except Exception as e:
            errs.append(f'{name}: {e}')
    raise RuntimeError('；'.join(errs))


# ---------- 預測 ----------
def load():
    log('載入模型', MODEL)
    tok = KronosTokenizer.from_pretrained(TOKENIZER)
    mdl = Kronos.from_pretrained(MODEL)
    return KronosPredictor(mdl.eval(), tok.eval(), device='cpu', max_context=LOOKBACK)


def predict(P, tf, series):
    """series：{sym: rows}，每個幣跑 PATHS 條路徑（一起批次算，比較快）"""
    ms, h = TFS[tf]['ms'], TFS[tf]['h']
    dfs, xts, yts, keys = [], [], [], []
    for sym, rows in series.items():
        rows = rows[-LOOKBACK:]
        df = pd.DataFrame(rows, columns=['t', 'open', 'high', 'low', 'close', 'volume', 'amount'])
        xt = pd.Series(pd.to_datetime(df['t'], unit='ms'))
        last = int(df['t'].iloc[-1])
        yt = pd.Series(pd.to_datetime([last + ms * (i + 1) for i in range(h)], unit='ms'))
        for _ in range(PATHS):
            dfs.append(df[['open', 'high', 'low', 'close', 'volume', 'amount']])
            xts.append(xt)
            yts.append(yt)
            keys.append(sym)
    t = time.time()
    outs = P.predict_batch(df_list=dfs, x_timestamp_list=xts, y_timestamp_list=yts, pred_len=h, T=1.0, top_p=0.9, sample_count=1, verbose=False)
    log(f'{tf}：{len(series)} 個幣 × {PATHS} 條路徑，花 {time.time() - t:.1f} 秒')
    res = {}
    for sym, rows in series.items():
        paths = [o for k, o in zip(keys, outs) if k == sym]
        last_t, last = rows[-1][0], rows[-1][4]
        C = np.array([p['close'].values for p in paths])            # PATHS × h
        H = np.array([p['high'].values for p in paths]).max(axis=1)
        L = np.array([p['low'].values for p in paths]).min(axis=1)
        end = C[:, -1]
        med = float(np.median(end))
        dec = max(2, 6 - int(math.floor(math.log10(max(last, 1e-9)))))   # 價格保留幾位小數
        rd = lambda v: round(float(v), dec)
        res[sym] = {
            't': last_t + ms,                                        # 預測的起點（最後一根收完的時間）
            'last': rd(last),
            'h': h,
            'due': last_t + ms + h * ms,                             # 預測的終點
            'end': rd(med),
            'chg': round((med / last - 1) * 100, 3),
            'up': round(float((end > last).mean()), 3),              # 幾成的路徑收在現價之上
            'p10': rd(np.percentile(end, 10)), 'p90': rd(np.percentile(end, 90)),
            'hi': rd(np.median(H)), 'lo': rd(np.median(L)),
            'path': [rd(v) for v in np.median(C, axis=0)],
            'b10': [rd(v) for v in np.percentile(C, 10, axis=0)],   # 每一根的 10%～90% 範圍（畫圖的預測區間）
            'b90': [rd(v) for v in np.percentile(C, 90, axis=0)],
            'past': [rd(r[4]) for r in rows[-PAST:]],                # 最近的實際收盤價（畫圖用，最後一根的收盤時間＝t）
        }
    return res


# ---------- 命中率：到期的預測，拿實際的收盤價對答案 ----------
def settle(hist, tf, sym, rows):
    ms = TFS[tf]['ms']
    close_at = {r[0] + ms: r[4] for r in rows}                    # 收盤時間 → 收盤價
    for x in hist:
        if x['tf'] != tf or x['s'] != sym or 'act' in x:
            continue
        if x['due'] in close_at:
            act = close_at[x['due']]
            x['act'] = act
            x['hit'] = int((act - x['last']) * (x['end'] - x['last']) > 0)
            x['err'] = round(abs(act / x['end'] - 1) * 100, 3)     # 預測價跟實際差幾 %


def score(hist):
    now = int(time.time() * 1000)
    out = {}
    for tf in TFS:
        for sym in SYMS + ['all']:
            L = [x for x in hist if x['tf'] == tf and (sym == 'all' or x['s'] == sym) and 'act' in x and now - x['due'] < 7 * 86400000]
            if L:
                out.setdefault(tf, {})[sym] = {'n': len(L), 'hit': round(sum(x['hit'] for x in L) / len(L), 3), 'err': round(sum(x['err'] for x in L) / len(L), 3)}
    return out


# ---------- 存檔、推到 ultron-data 分支 ----------
def push(cur, hist):
    os.makedirs(OUT_DIR, exist_ok=True)
    with open(os.path.join(OUT_DIR, 'ultron.json'), 'w') as f:
        json.dump(cur, f, ensure_ascii=False, separators=(',', ':'))
    with open(os.path.join(OUT_DIR, 'ultron-hist.json'), 'w') as f:
        json.dump(hist, f, separators=(',', ':'))
    tok, repo = os.environ.get('GITHUB_TOKEN'), os.environ.get('GITHUB_REPOSITORY')
    if not tok or not repo:
        log('沒有 GITHUB_TOKEN，只存在本機', OUT_DIR)
        return
    g = lambda *a: subprocess.run(['git', '-C', OUT_DIR, *a], check=True, capture_output=True)
    subprocess.run(['rm', '-rf', os.path.join(OUT_DIR, '.git')], check=True)   # 每次都只留一個 commit，分支不會越長越大
    g('init', '-q')
    g('checkout', '-q', '-b', BRANCH)
    g('add', 'ultron.json', 'ultron-hist.json')
    g('-c', 'user.name=github-actions[bot]', '-c', 'user.email=41898282+github-actions[bot]@users.noreply.github.com', 'commit', '-q', '-m', 'Ultron AI')
    for i in range(3):
        try:
            g('push', '-q', '-f', f'https://x-access-token:{tok}@github.com/{repo}.git', BRANCH)
            log('已推到', BRANCH)
            return
        except subprocess.CalledProcessError as e:
            log('推送失敗，重試', (e.stderr or b'').decode()[:200])
            time.sleep(5 * (i + 1))


def main():
    hist, cur = [], {}
    try:
        hist = json.load(open(os.path.join(OUT_DIR, 'ultron-hist.json')))
    except Exception:
        pass
    try:
        cur = json.load(open(os.path.join(OUT_DIR, 'ultron.json')))
    except Exception:
        pass
    SYMS[:] = pick_syms()
    log('這次預測的幣', ' '.join(SYMS))
    torch.set_num_threads(os.cpu_count() or 2)
    P = load()
    rnd = 0
    while True:
        rnd += 1
        t0 = time.time()
        try:
            one_round(P, cur, hist)
        except Exception as e:                                       # 這一輪出錯：記下來，下一輪照常
            log('這一輪出錯', repr(e))
            cur.setdefault('err', {})['round'] = repr(e)[:300]
        nxt = (int(time.time()) // 900 + 1) * 900 + 25            # 下一個 15 分鐘整點過 25 秒（等 K 線收完、交易所資料更新）
        log(f'第 {rnd} 輪完成，花 {time.time() - t0:.0f} 秒')
        if (nxt - T0) / 60 > MAX_MIN:                               # 這次執行快到時間上限了：交給下一次執行（workflow 會自己接上）
            log('到時間上限，結束這次執行')
            return
        time.sleep(max(5, nxt - time.time()))


def one_round(P, cur, hist):
    t_round = time.time()
    if True:
        errs = {}
        cur.update({'name': 'Ultron AI', 'model': 'Kronos-small', 'paths': PATHS, 'syms': SYMS, 'tfs': {k: v['h'] for k, v in TFS.items()}, 'note': '只是參考：模型用過去 512 根 K 線推算接下來的走勢，不會影響自動下單'})
        cur.setdefault('s', {})
        for k in [k for k in cur['s'] if k not in SYMS]:            # 掉出前 15 名的幣：拿掉
            del cur['s'][k]
        now = int(time.time() * 1000)
        due = lambda tf: any(now >= (cur['s'].get(s, {}).get(tf) or {}).get('t', 0) + TFS[tf]['ms'] + 20000 for s in SYMS)   # 有任何一個幣出現新的一根
        slow = sorted([tf for tf in SLOW if due(tf)], key=lambda tf: min(((cur['s'].get(s, {}).get(tf) or {}).get('at', 0) for s in SYMS), default=0))[:1]   # 最久沒更新的先算
        for tf in [FAST] + slow:
            ms = TFS[tf]['ms']
            series = {}
            for sym in SYMS:
                try:
                    src, rows = klines(sym, tf)
                    settle(hist, tf, sym, rows)
                    old = cur['s'].get(sym, {}).get(tf)
                    if old and old.get('t') == rows[-1][0] + ms:     # 這個週期還沒有新 K 線（1 小時線每 4 輪才更新一次）
                        continue
                    series[sym] = rows
                    cur['s'].setdefault(sym, {})['src'] = src
                except Exception as e:
                    errs[f'{sym} {tf}'] = str(e)[:300]
                    log('K 線讀取失敗', sym, tf, e)
            keys = list(series)
            for i in range(0, len(keys), 4):                       # 4 個幣一組算（省記憶體）；1h／4h 快超過時間就把剩下的留到下一輪
                if tf != FAST and time.time() - t_round > 690:
                    log(tf, '時間不夠，剩下', len(keys) - i, '個幣留到下一輪')
                    break
                try:
                    res = predict(P, tf, {k: series[k] for k in keys[i:i + 4]})
                except Exception as e:
                    errs[tf] = str(e)[:300]
                    log('預測失敗', tf, e)
                    continue
                for sym, r in res.items():
                    r['at'] = int(time.time() * 1000)
                    cur['s'][sym][tf] = r
                    hist.append({'s': sym, 'tf': tf, 't': r['t'], 'due': r['due'], 'last': r['last'], 'end': r['end'], 'up': r['up']})
        cutoff = int(time.time() * 1000) - HIST_DAYS * 86400000
        hist[:] = [x for x in hist if x['due'] > cutoff]
        cur['score'] = score(hist)
        cur['err'] = errs
        cur['updated'] = int(time.time() * 1000)
        cur['next'] = ((int(time.time()) // 900 + 1) * 900 + 25) * 1000
        push(cur, hist)


if __name__ == '__main__':
    main()
