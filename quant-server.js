'use strict';
/*
 * 合約量化進場：雲端掃描伺服器
 * - 每 10 秒掃描幣安 USDT 永續合約，找出「價格平穩但五項指標異常」的訊號
 * - 每分鐘用 1 分鐘 K 線、每 3 秒用最新成交價追蹤每一筆訊號的浮盈浮虧
 * - 可以從網頁觸發回測，回測的單也會繼續追蹤 7 天
 * - 所有資料存在 data/state.json，網頁透過 /api/state 讀取，所以每台裝置看到的都一樣
 * 需要 Node.js 18 以上，不需要安裝任何套件。
 */
const http = require('http');
const fs = require('fs');
const path = require('path');
const os = require('os');
const crypto = require('crypto');

const PORT = +process.env.PORT || 8787;
const HOST = process.env.HOST || '127.0.0.1';          // 預設只聽本機，由 Caddy 轉 HTTPS 進來
const DATA_DIR = process.env.DATA_DIR || path.join(__dirname, 'data');
const ADMIN_KEY = (process.env.ADMIN_KEY || '').trim();
const BF = process.env.BINANCE_FAPI || 'https://fapi.binance.com';
const BS = process.env.BINANCE_API || 'https://api.binance.com';
const AI_KEY = (process.env.ANTHROPIC_API_KEY || '').trim();                      // 🧠 歷史單 AI 白話總結用（放 /opt/quant/.env，不會外流到瀏覽器）
const AI_MODEL = (process.env.ANTHROPIC_MODEL || 'claude-haiku-5-5').trim();      // 預設用最便宜的 Haiku；想換模型就在 .env 設 ANTHROPIC_MODEL
const FILE = path.join(DATA_DIR, 'state.json');
const HOUR = 3600000, TRACK_MAX = 168 * HOUR;
fs.mkdirSync(DATA_DIR, { recursive: true });

const sleep = ms => new Promise(r => setTimeout(r, ms));
const r5 = x => Math.round(x * 1e5) / 1e5;
const log = (...a) => console.log(new Date().toISOString(), ...a);

/* ---------------- 狀態與存檔 ---------------- */
const DEF_SET = { flat: 2, range: 6, minVol: 500, win: 4, sens: 1, zSum: 5, zBar: 5, minN: 2, logic: 'follow', everyS: 10, btcF: 1, btcMode: '24h', btcWith: 2, btcAgainst: 4 };   // btcF：進場前先看 BTC 方向；順勢至少 btcWith 項異常、逆勢至少 btcAgainst 項
const DEF_TRADE = { tp: 250, sl: 250, lev: 100, hold: 24, exit: 'lock', step: 50, tpCut: 50 };   // step：達標後浮盈每多幾 %，鎖利線就往上調一格（0＝固定鎖在達標線）   // tpCut：到 1:1 先平幾 %，剩下的讓套保線跟（100＝到 1:1 全平＝舊行為；0＝不固定止盈，全部交給套保跟）
// 鎖利線：最高浮盈 peak（%）→ 鎖在哪裡（%）。例：達標 250、間距 50 → 最高 260 鎖 250、最高 300 鎖 300、最高 349 鎖 300
const lockAt = (peak, T = ST.trade) => (T.step > 0 && peak > T.tp ? T.tp + Math.floor((peak - T.tp) / T.step + 1e-9) * T.step : T.tp);
const DEF_NOTIFY = { webhook: '', name: '', enabled: true, entry: true, exit: true, pat: true };   // pat：🧩 型態雷達（Ultron 放行＋勝率 > 50%）
const DEF_EQ = { mode: 'fixed', amt: 0.3, fee: 0.05, max: 0 };
const DEF_BX = { key: '', secret: '', notify: true, liq: true, liqPct: 3 };
const SP_ONLY = true;                                    // 🗡 特級專用版：沒有一般交易（不掃 CVD、不開一般單；所有帳號都能用特級交易）
const RESUME = [];                                       // 🔄 重開前在跑的帳號
const DEF_LT = { on: false, sp: false, budgetAt: 0, pool: 0, allocTol: 10, budAt: 0, spBudAt: 0, wd: 0, spWd: 0, spLev: null, spMargin: null, spBudget: 0, spStartAt: 0, spDayLoss: null, spTp: null, spStep: null, spSl: null, spHold: null, spTpCut: null, srxOn: false, srxMax: null, srxUnit: 'U', srxCap: 0, srxMaxOpen: 3, srxTpCut: null, srxCfg: 'B', srxA: true, srxB: true, srxHold: null, margin: 0.3, lev: 100, mode: 'CROSS', maxOpen: 0, dayLoss: 20, startCap: 0, startAt: 0, budget: 0, tp: 250, sl: 250, step: 50, hold: 168, btcF: 1 };   // tp：浮盈達到幾 % 開始鎖利（每個帳號自己設）   // btcF：自己要不要用 BTC 方向過濾（預設開）   // sl：浮虧多少 % 平倉；step：鎖利線每多幾 % 上調；hold：最長持有（小時）——每個帳號自己設定   // budget：投入資金（0＝整個合約帳戶）   // startCap＝0 代表等偵測到帳戶資金再開始算   // 自動下單（預設暫停）   // Bitunix 唯讀 API 金鑰（只存在這台伺服器）            // 資金模擬：每筆保證金、手續費、最多同時持倉
const DEF_REP = { cap: 100, btN: 50, days: 14, next: 0 };                   // 雙週結算：每期本金、回測幣數、幾天一期、下次結算時間
let ST = { cards: [], bt: { at: 0, coins: 0, trades: [] }, set: { ...DEF_SET }, trade: { ...DEF_TRADE }, google: { clientId: '' }, eq: { ...DEF_EQ }, rep: { ...DEF_REP }, reports: [], users: [], sessions: [], accts: {}, owner: '' };
try {
  const j = JSON.parse(fs.readFileSync(FILE, 'utf8'));
  ST = { cards: j.cards || [], bt: j.bt || ST.bt, set: { ...DEF_SET, ...(j.set || {}) }, trade: { ...DEF_TRADE, ...(j.trade || {}) }, google: { clientId: '', ...(j.google || {}) }, eq: { ...DEF_EQ, ...(j.eq || {}) }, rep: { ...DEF_REP, ...(j.rep || {}) }, reports: j.reports || [], users: j.users || [], sessions: j.sessions || [], aws: j.aws || {}, accts: j.accts || {}, owner: j.owner || '', bstat: j.bstat || null, hb: j.hb || '', ecoDay: j.ecoDay || '', ecoUntil: j.ecoUntil || 0, tool: j.tool || null, xent: j.xent || null, trials: j.trials || [], bill: j.bill || null, charts: j.charts || {}, chartLock: j.chartLock || { on: true, salt: '', hash: '' }, ultLock: j.ultLock || { on: true, salt: '', hash: '' }, alive: j.alive || 0, boots: j.boots || [], exit: j.exit || null, hb2: j.hb2 || null, lastErr: j.lastErr || null, cs: j.cs || null, srx: j.srx || null, gold: j.gold || null, goldLock: j.goldLock || { on: true, salt: '', hash: '' }, setupRmFrom: j.setupRmFrom || 0, pat: j.pat || null };   // cs＝💬 小Q 客服（問題與反饋、常見問題）
  if (j.ref) ST.ref = j.ref; if (j.notice) ST.notice = j.notice;   // 🎟 邀請碼制、📢 更新通知：重開也要讀回來
  // 舊版（只有一個帳號）：原本的 Bitunix 金鑰、自動交易、實盤紀錄、Discord 搬到擁有者（第一個管理員）的帳號底下
  if (!j.accts && (j.bx || j.lt || j.ltTrades || j.notify)) {
    const a = ST.users.find(u => u.role === 'admin'), uid = a ? a.uid : '__owner';
    ST.accts[uid] = { bx: j.bx || {}, lt: j.lt || {}, ltTrades: j.ltTrades || [], notify: j.notify || {} };
    if (a) ST.owner = a.uid;
    log('舊存檔搬到帳號', uid);
  }
  for (const [uid, A] of Object.entries(ST.accts)) {   // 🔄 重開前在跑的帳號（或上次重開還在等恢復的）：約 1 分鐘後自動恢復
    const L = A.lt || {}, on = !!(L.on || L.rsOn), sp = !!(L.sp || L.rsSp);
    if (on || sp) { RESUME.push({ uid, on, sp }); L.rsOn = on; L.rsSp = sp; }   // 存檔：1 分鐘內又重開也記得要恢復
  }
  for (const A of Object.values(ST.accts)) {        // 補齊欄位；伺服器重開後每個帳號的自動交易先暫停，約 1 分鐘後再自動恢復（見下面）
    A.bx = { ...DEF_BX, ...(A.bx || {}) }; A.lt = { ...DEF_LT, sl: ST.trade.sl, step: ST.trade.step, hold: ST.trade.hold, ...(A.lt || {}), on: false, sp: false };
    for (const [k, f] of [['spLev', 'lev'], ['spMargin', 'margin'], ['spDayLoss', 'dayLoss'], ['spTp', 'tp'], ['spStep', 'step'], ['spSl', 'sl'], ['spHold', 'hold']]) if (A.lt[k] == null) A.lt[k] = A.lt[f];   // 🗡 特級交易設定：第一次照抄一般交易   // 舊帳號沒有個人參數：沿用原本的共用設定 A.notify = { ...DEF_NOTIFY, ...(A.notify || {}) }; A.ltTrades = A.ltTrades || [];
    if (A.lt.budget > 0 && A.lt.startCap !== A.lt.budget) A.lt.startCap = A.lt.budget;   // 投入資金＝起始本金（盈虧紀錄保留：100U 虧到 98U，改成 50U 就是 48U）
    A.lt.spStartAt = +A.lt.spStartAt || 0;             // 🗡 特級交易的盈虧從第一筆特級單開始算；按過「重新起算」就從那個時間開始
    if (!A.lt.v3) { A.lt.v3 = true; A.lt.v4 = true; }   // 新帳號（或沒經過 2026-10-30f 的）：不用動，沒設定過投入資金的時間就照統計起點算
    if (A.lt.startCap === 100 && !A.ltTrades.length) { A.lt.startCap = 0; A.lt.startAt = 0; }   // 舊版預設把起始本金寫死成 100U
    { const sp = new Set((A.ltTrades || []).filter(t => t.src === 'tool' && t.positionId).map(t => t.positionId));   // 🔧 清掉被重複「自動接回」的紀錄（同一筆倉位已經有特級交易的紀錄）
      const n0 = (A.ltTrades || []).length; A.ltTrades = (A.ltTrades || []).filter(t => !(t.found && t.src !== 'tool' && sp.has(t.positionId))); if (A.ltTrades.length !== n0) log('清掉重複接回的紀錄', n0 - A.ltTrades.length); }
  }
  { // 🔧 2026-10-30f 更新時把每個帳號的一般、特級「目前資金」都重設成投入資金（之前賺賠的不見了），這裡還原：
    //    那次是同一瞬間一起設的，找出那個時間；那之後沒有重新存過投入資金的那一邊，改回照原本的起點算（之後的盈虧照算）
    const F = []; for (const A of Object.values(ST.accts)) if (!A.lt.v4) { if (A.lt.budAt > 0) F.push(A.lt.budAt); if (A.lt.spBudAt > 0) F.push(A.lt.spBudAt); }
    let T0 = 0, best = 0; for (const v of F) { const n = F.filter(x => Math.abs(x - v) < 3000).length; if (n > best) { best = n; T0 = v; } }
    for (const A of Object.values(ST.accts)) {
      if (A.lt.v4) continue; A.lt.v4 = true;   // （這裡還不能用 dirty：下一次存檔就會一起存）
      if (!T0) continue;
      if (Math.abs((A.lt.budAt || 0) - T0) < 3000) A.lt.budAt = A.lt.startAt || 0;
      if (Math.abs((A.lt.spBudAt || 0) - T0) < 3000) A.lt.spBudAt = A.lt.spStartAt || 0;
    }
  }

  for (const A of Object.values(ST.accts)) {           // 🔧 2026-11-15e：以前重新設定特級投入資金會把之前的盈虧歸零，改成「加碼」之後，起點改回第一筆特級單（之前賺賠的照算）
    const L = A.lt; if (L.spV5) continue; L.spV5 = true;
    const first = (A.ltTrades || []).filter(t => t.src === 'tool').reduce((m, t) => Math.min(m, t.et || Infinity), Infinity), base = L.spStartAt > 0 ? L.spStartAt : first;
    if (L.spBudAt > 0 && isFinite(base) && base > 0 && L.spBudAt > base) { log('特級投入資金起點改回', L.spBudAt, '→', base); L.spBudAt = base; }
  }
  if (SP_ONLY) {                                        // 🗡 特級專用版：一般交易全部關掉、投入資金歸零（之前開的一般單照原本規則管到出場）
    for (const A of Object.values(ST.accts)) { const L = A.lt; if (L.budget > 0 && !L.nBudOld) L.nBudOld = L.budget; L.on = false; L.rsOn = false; L.budget = 0; L.wd = 0; }
    for (const r of RESUME) r.on = false;
  }
  log(`讀入存檔：${ST.cards.length} 張卡片、${ST.bt.trades.length} 筆回測`);
} catch (e) { log('沒有存檔，從頭開始'); }
let CV = Date.now(), BV = Date.now();                  // 卡片、回測各自的版本號，沒變就不用重傳
let dirty = false;
const touchCards = () => { CV++; dirty = true; };
const touchBT = () => { BV++; dirty = true; };
// 🔒 存檔時把 Bitunix 金鑰和 Discord Webhook 加密（AES-256-GCM）；解密的鑰匙放在 data/secret.key（權限 600），
//    所以 state.json 或備份檔被複製走，也看不到金鑰。secret.key 不見的話，大家要重新輸入 API。
const KEYFILE = path.join(path.dirname(FILE), 'secret.key');
let SKEY = null;
try { SKEY = Buffer.from(fs.readFileSync(KEYFILE, 'utf8').trim(), 'hex'); if (SKEY.length !== 32) SKEY = null; } catch (e) {}
if (!SKEY) { SKEY = crypto.randomBytes(32); fs.writeFileSync(KEYFILE, SKEY.toString('hex'), { mode: 0o600 }); log('建立新的加密鑰匙', KEYFILE); }
function enc(v) {
  if (!v || String(v).startsWith('enc1:')) return v;
  const iv = crypto.randomBytes(12), c = crypto.createCipheriv('aes-256-gcm', SKEY, iv), d = Buffer.concat([c.update(String(v), 'utf8'), c.final()]);
  return 'enc1:' + Buffer.concat([iv, c.getAuthTag(), d]).toString('base64');
}
function dec(v) {
  if (!v || !String(v).startsWith('enc1:')) return v;
  const b = Buffer.from(String(v).slice(5), 'base64'), dc = crypto.createDecipheriv('aes-256-gcm', SKEY, b.subarray(0, 12));
  dc.setAuthTag(b.subarray(12, 28)); return Buffer.concat([dc.update(b.subarray(28)), dc.final()]).toString('utf8');
}
function snapshot() {                                  // 要寫進檔案的內容：金鑰、Webhook 加密
  const accts = {};
  for (const [id, A] of Object.entries(ST.accts)) accts[id] = { ...A, bx: { ...A.bx, key: enc(A.bx.key), secret: enc(A.bx.secret) }, notify: { ...A.notify, webhook: enc(A.notify.webhook) } };
  return JSON.stringify({ ...ST, accts });   // 🤖 AI聚集地的金鑰也加密
}
function save() {
  if (!dirty) return; dirty = false;
  const tmp = FILE + '.tmp';
  fs.writeFileSync(tmp, snapshot(), { mode: 0o600 });   // 只給自己讀
  fs.renameSync(tmp, FILE);
}
// 讀檔時解密；解不開（secret.key 換了）就清掉，請那個帳號重新輸入
for (const [id, A] of Object.entries(ST.accts)) {
  for (const [o, k] of [[A.bx, 'key'], [A.bx, 'secret'], [A.notify, 'webhook']]) {
    try { o[k] = dec(o[k]); } catch (e) { o[k] = ''; log('金鑰解不開，已清除，請重新輸入', id, k); }
  }
}
if (Object.keys(ST.accts).length) dirty = true;   // 開機後馬上用加密格式重存一次（舊的明文存檔會被換掉）

// ===== 🗂 每天自動備份（保留 7 天，金鑰一樣是加密的） =====
const BACKUP_DIR = path.join(path.dirname(FILE), 'backups');
function backupTick() {
  try {
    const day = new Date(Date.now() + 8 * 3600000).toISOString().slice(0, 10), f = path.join(BACKUP_DIR, `state-${day}.json`);
    if (fs.existsSync(f)) return;
    fs.mkdirSync(BACKUP_DIR, { recursive: true, mode: 0o700 });
    fs.writeFileSync(f, snapshot(), { mode: 0o600 });
    const old = fs.readdirSync(BACKUP_DIR).filter(x => /^state-\d{4}-\d{2}-\d{2}\.json$/.test(x)).sort().slice(0, -7);
    for (const x of old) fs.unlinkSync(path.join(BACKUP_DIR, x));
    log('每日備份', f, old.length ? `，刪掉 ${old.length} 個舊備份` : '');
  } catch (e) { log('備份失敗', e.message); }
}
setTimeout(backupTick, 5 * 60000); setInterval(backupTick, 6 * HOUR);   // 每 6 小時看一次，當天還沒備份就備份
setInterval(() => { try { save(); } catch (e) { log('存檔失敗', e.message); } }, 10000);
for (const sig of ['SIGINT', 'SIGTERM']) process.on(sig, () => { dirty = true; ST.alive = Date.now(); ST.exit = { t: Date.now(), how: sig }; try { save(); } catch (e) {} process.exit(0); });   // 正常關機（更新、重開）：留紀錄
const hbNow = () => {                                  // 記憶體：用 Linux 的「可用」（含可釋放的快取）＋虛擬記憶體剩餘，不是「完全空著」的量
  const m = process.memoryUsage(), mb = v => Math.round(v / 1048576); let avail = os.freemem(), swapFree = 0, swapTotal = 0;
  try { const t = fs.readFileSync('/proc/meminfo', 'utf8'), g = k => { const x = t.match(new RegExp('^' + k + ':\\s+(\\d+)', 'm')); return x ? +x[1] * 1024 : null; }; avail = g('MemAvailable') ?? avail; swapFree = g('SwapFree') || 0; swapTotal = g('SwapTotal') || 0; } catch (e) {}
  return { t: Date.now(), rss: mb(m.rss), heap: mb(m.heapUsed), free: mb(avail), swapFree: mb(swapFree), swapTotal: mb(swapTotal), total: mb(os.totalmem()), load: +os.loadavg()[0].toFixed(2) };
};
setInterval(() => { ST.alive = Date.now(); ST.hb2 = hbNow(); dirty = true; }, 60000);
// 🖥 主機狀態（網站右下角的即時小框，擁有者專用，每秒讀一次）：記憶體、虛擬記憶體、CPU、硬碟、開機時間。只讀數字，不含任何帳號資料
const CPU0 = { t: 0, idle: 0, total: 0, pct: 0 };
const cpuPct = () => {                                   // CPU 使用率：跟上一次讀的差值算（每秒讀＝過去 1 秒的平均）
  let idle = 0, total = 0; for (const c of os.cpus()) { const x = c.times; idle += x.idle; total += x.user + x.nice + x.sys + x.idle + x.irq; }
  const di = idle - CPU0.idle, dt = total - CPU0.total;
  if (CPU0.t && dt > 0) CPU0.pct = Math.max(0, Math.min(100, Math.round((1 - di / dt) * 1000) / 10));
  Object.assign(CPU0, { t: Date.now(), idle, total }); return CPU0.pct;
};
cpuPct();
const sysNow = () => {
  const h = hbNow(); let disk = null;
  try { const s = fs.statfsSync('/'); disk = { total: Math.round(s.blocks * s.bsize / 1073741824 * 10) / 10, free: Math.round(s.bavail * s.bsize / 1073741824 * 10) / 10 }; } catch (e) {}
  return { ...h, cpu: cpuPct(), cores: os.cpus().length, load5: +os.loadavg()[1].toFixed(2), disk, up: Math.round(os.uptime()), pup: Math.round(process.uptime()), ver: VER, reboot: fs.existsSync('/var/run/reboot-required') };
};   // 💓 心跳：重開時用來判斷停機多久、停機前的記憶體
// 🛡 當機保護：有錯誤沒接住時記下來、繼續運作，不要整個程式當掉（當掉會被系統重開，所有人的自動交易都會暫停）
const ERRN = { at: 0 };
function onCrash(kind, e) {
  const msg = String((e && (e.stack || e.message)) || e).slice(0, 700); log('⚠️ ' + kind, msg);
  ST.lastErr = { t: Date.now(), kind, msg: msg.slice(0, 400) }; dirty = true;   // 留給下次停機的原因分析
  if (Date.now() - ERRN.at > 10 * 60000) { ERRN.at = Date.now(); try { dcX(ctx(ownerUid()), `⚠️ **伺服器發生錯誤**（已經擋下來，程式繼續運作；10 分鐘內同類錯誤只通知一次）\n\`\`\`${msg.slice(0, 600)}\`\`\``); } catch (x) {} }
}
process.on('unhandledRejection', e => onCrash('沒有接住的錯誤', e));
process.on('uncaughtException', e => onCrash('程式錯誤', e));
// 🔄 重開後自動恢復：先等 1 分鐘讀好持倉和行情，之後一律恢復重開前在跑的交易（擁有者要求：每次停機都自動開始）
//    停機超過 5 分鐘、或 30 分鐘內重開 3 次以上：另外分析停機原因，發到擁有者的 Discord
{ const now = Date.now(), a0 = ST.alive || 0, down = a0 ? now - a0 : Infinity, ex = ST.exit, hb = ST.hb2, err = ST.lastErr;   // 剛重開時先把停機前的資料存起來（之後心跳會覆蓋）
  ST.boots = (ST.boots || []).filter(t => now - t < 30 * 60000).concat(now); ST.exit = null; dirty = true;
  const loop = ST.boots.length >= 3, mins = isFinite(down) ? Math.max(1, Math.round(down / 60000)) : null;
  setTimeout(() => {
    const fail = [];
    for (const r of RESUME) {
      const X = ctx(r.uid); if (!hasKey(X)) { fail.push(`${r.uid}：讀不到 Bitunix API 金鑰`); X.LT.pause = { t: Date.now(), why: '伺服器重開後沒有自動恢復：讀不到 Bitunix API 金鑰' }; continue; }
      if (r.sp && !toolOkUid(r.uid) && X.A.lt.rsSp) { fail.push(`${r.uid}：沒有特級咒具權限（方案到期、試用結束或密碼改了）`); X.LT.pause = { t: Date.now(), why: '伺服器重開後沒有自動恢復特級交易：沒有特級咒具權限' }; }
      const parts = [r.on ? '自動交易' : '', r.sp && toolOkUid(r.uid) ? '🗡 特級交易' : ''].filter(Boolean); if (!parts.length) continue;
      const L = X.A.lt, on = r.on && L.rsOn, sp = r.sp && L.rsSp && toolOkUid(r.uid);   // 這 1 分鐘內他自己按了暫停：以他的操作為準
      L.rsOn = L.rsSp = false;
      if (!on && !sp) { touchLT(X); continue; }
      if (on) L.on = true;
      if (sp) L.sp = true;
      X.LT.pause = null; touchLT(X); log('重開後自動恢復', r.uid, parts.join('、'));
      dcX(X, `🔄 **伺服器重新啟動，已自動恢復${parts.join('和')}**${mins ? `（停機約 ${mins} 分鐘）` : ''}`);
    }
    if (fail.length) dcX(ctx(ownerUid()), `⚠️ **伺服器重開後，有 ${fail.length} 個帳號沒有自動恢復**：\n${fail.map(x => '・' + mdEsc(x)).join('\n')}\n-# 可以到「☰ 選單 → 帳號管理」幫他重新開始`);
  }, 60000);
  setImmediate(() => { for (const r of RESUME) { const X = ctx(r.uid); X.LT.pause = { t: now, why: '伺服器重新啟動，約 1 分鐘後自動恢復' }; } });
  if (!isFinite(down) || down > 5 * 60000 || loop) setTimeout(() => {   // 🔎 停機原因分析
    const L = [], up = os.uptime() * 1000;
    L.push(ex && ex.t >= a0 - 120000 ? `✅ 關機方式：**正常關機**（收到 ${ex.how}，例如你更新或重開伺服器）` : '❗ 關機方式：**沒有正常關機的紀錄**，代表程式是被強制關掉或當掉的');
    L.push(isFinite(down) && up < down + 60000 ? `❗ 主機：**整台主機在 ${Math.round(up / 60000)} 分鐘前重新開機**（可能是 AWS 維護、主機當機或被重開）` : `✅ 主機：沒有重新開機（已經開了 ${Math.round(up / 3600000)} 小時）`);
    if (hb) { const room = hb.free + (hb.swapFree || 0), low = room < 100; L.push(`${low ? '❗' : '✅'} 停機前的記憶體：程式用了 ${hb.rss}MB，主機可用 ${hb.free}MB／${hb.total}MB${hb.swapTotal ? `＋虛擬記憶體剩 ${hb.swapFree}MB／${hb.swapTotal}MB` : '（沒有虛擬記憶體）'}${low ? '（**偏低**，很可能是記憶體不足被系統關掉）' : ''}・負載 ${hb.load}`); }
    if (err && (!a0 || err.t >= a0 - 30 * 60000)) L.push(`❗ 停機前 30 分鐘內最後一個錯誤（${err.kind}）：\n\`\`\`${err.msg.slice(0, 300)}\`\`\``);
    const nowHb = hbNow(); L.push(`📊 現在：程式用了 ${nowHb.rss}MB，主機可用 ${nowHb.free}MB／${nowHb.total}MB${nowHb.swapTotal ? `＋虛擬記憶體剩 ${nowHb.swapFree}MB` : ''}`);
    const head = loop ? `🔎 **伺服器 30 分鐘內重開了 ${ST.boots.length} 次**` : `🔎 **伺服器停機${mins ? ` ${mins} 分鐘` : '（沒有上次運作的紀錄）'}**`;
    dcX(ctx(ownerUid()), `${head}，交易已照常自動恢復。停機原因分析：\n${L.join('\n')}\n-# 如果看不懂，把這則訊息貼給 Claude`);
    log('停機原因分析', L.join(' / '));
  }, 70000);
}

/* ---------------- 幣安限速 ---------------- */
const RL = { win: [], oi: [], pause: 0 };
const BUDGET = 1800;                                    // 每分鐘 2400 的上限，留一點緩衝
function weight(url) {
  if (!url.startsWith(BF)) return 0;
  if (url.includes('/futures/data/')) return -1;
  const m = url.match(/[?&]limit=(\d+)/), lim = m ? +m[1] : 500;
  if (url.includes('/klines')) return lim < 100 ? 1 : lim < 500 ? 2 : lim <= 1000 ? 5 : 10;
  if (url.includes('/ticker/24hr')) return url.includes('symbol=') ? 1 : 40;
  if (url.includes('/ticker/price')) return url.includes('symbol=') ? 1 : 2;
  if (url.includes('/exchangeInfo')) return 1;
  return 5;
}
async function gate(url) {
  const w = weight(url); if (!w) return;
  for (;;) {
    const now = Date.now();
    if (now < RL.pause) { await sleep(Math.min(5000, RL.pause - now)); continue; }
    if (w < 0) { RL.oi = RL.oi.filter(t => now - t < 300000); if (RL.oi.length < 900) { RL.oi.push(now); return; } }
    else { RL.win = RL.win.filter(x => now - x[0] < 60000); if (RL.win.reduce((a, x) => a + x[1], 0) + w <= BUDGET) { RL.win.push([now, w]); return; } }
    await sleep(300);
  }
}
async function getJSON(url, retry = true) {
  await gate(url);
  const r = await fetch(url, { signal: AbortSignal.timeout(15000) });
  if (r.status === 429 || r.status === 418) {
    const ra = +r.headers.get('retry-after');
    RL.pause = Math.max(RL.pause, Date.now() + (ra > 0 ? ra * 1000 : r.status === 418 ? 180000 : 60000));
    log('幣安限速', r.status, '暫停到', new Date(RL.pause).toISOString());
    if (retry) return getJSON(url, false);
    const e = new Error('HTTP ' + r.status); e.rate = true; throw e;
  }
  if (r.status === 451 || r.status === 403) throw new Error(`幣安拒絕這台主機的 IP（HTTP ${r.status}），請換到日本、新加坡、香港等地區的主機`);
  if (!r.ok) throw new Error('HTTP ' + r.status);
  return r.json();
}

/* ---------------- 幣安資料 ---------------- */
function spotOf(sym, set) {
  if (set.has(sym)) return sym;
  const m = sym.match(/^(1000000|100000|10000|1000|1M)(.+)$/);
  return m && set.has(m[2]) ? m[2] : null;
}
const BN = {
  meta: null,
  async universe() {
    if (!BN.meta || Date.now() - BN.meta.at > HOUR) {
      const [info, spot] = await Promise.all([getJSON(BF + '/fapi/v1/exchangeInfo'), getJSON(BS + '/api/v3/ticker/price').catch(() => [])]);
      BN.meta = { at: Date.now(), ok: new Set(info.symbols.filter(s => s.contractType === 'PERPETUAL' && s.quoteAsset === 'USDT' && s.status === 'TRADING').map(s => s.symbol)), ss: new Set(spot.map(s => s.symbol)) };
    }
    const tick = await getJSON(BF + '/fapi/v1/ticker/24hr');
    return tick.filter(t => BN.meta.ok.has(t.symbol)).map(t => {
      const last = +t.lastPrice, hi = +t.highPrice, lo = +t.lowPrice;
      return { sym: t.symbol, id: t.symbol, last, chg: +t.priceChangePercent, amp: lo > 0 ? (hi - lo) / lo * 100 : 0, qv: +t.quoteVolume, spot: spotOf(t.symbol, BN.meta.ss) };
    });
  },
  async fut(id, tf, n, end) {
    const k = await getJSON(`${BF}/fapi/v1/klines?symbol=${id}&interval=${tf}&limit=${n}${end ? '&endTime=' + end : ''}`);
    return k.map(r => ({ t: +r[0], o: +r[1], h: +r[2], l: +r[3], c: +r[4], qv: +r[7], d: 2 * +r[10] - +r[7] }));
  },
  async spot(id, tf, n) {
    if (!id) return null;
    const k = await getJSON(`${BS}/api/v3/klines?symbol=${id}&interval=${tf}&limit=${n}`);
    return k.map(r => ({ t: +r[0], d: 2 * +r[10] - +r[7] }));
  },
  async oi(id, tf, n) {
    const r = await getJSON(`${BF}/futures/data/openInterestHist?symbol=${id}&period=${tf}&limit=${Math.min(500, n)}`);
    return r.map(x => ({ t: +x.timestamp, v: +x.sumOpenInterestValue }));
  }
};
function mergeBars(old, fresh, N) {
  if (!old) return fresh;
  const m = new Map(old.map(b => [b.t, b])); fresh.forEach(b => m.set(b.t, b));
  return [...m.values()].sort((a, b) => a.t - b.t).slice(-N);
}

/* ---------------- 指標與判斷（跟網頁同一套） ---------------- */
const SENS = [{ sum: 2.0, bar: 2.5 }, { sum: 2.5, bar: 3.0 }, { sum: 3.0, bar: 3.5 }];
function median(s) { const n = s.length; return n % 2 ? s[(n - 1) / 2] : (s[n / 2 - 1] + s[n / 2]) / 2; }
function rz(x, arr) {
  const s = arr.filter(Number.isFinite).sort((a, b) => a - b);
  if (s.length < 24) return NaN;
  const med = median(s), mad = median(s.map(v => Math.abs(v - med)).sort((a, b) => a - b));
  let sd = 1.4826 * mad;
  if (!(sd > 0)) { const m = s.reduce((a, b) => a + b, 0) / s.length; sd = Math.sqrt(s.reduce((a, b) => a + (b - m) ** 2, 0) / s.length); }
  if (!(sd > 0)) return 0;
  return Math.max(-20, Math.min(20, (x - med) / sd));
}
function sumFeat(d, W) {
  const n = d.length; if (n < W + 30) return null;
  const cur = d.slice(n - W); if (cur.some(x => !Number.isFinite(x))) return null;
  const v = cur.reduce((a, b) => a + b, 0), base = [];
  for (let i = W; i <= n - W; i++) { let s = 0, ok = true; for (let j = i - W; j < i; j++) { if (!Number.isFinite(d[j])) { ok = false; break; } s += d[j]; } if (ok) base.push(s); }
  return { v, z: rz(v, base) };
}
function barFeat(d, W) {
  const n = d.length; if (n < W + 30) return null;
  const base = d.slice(0, n - W); let best = null;
  for (let i = n - W; i < n; i++) { if (!Number.isFinite(d[i])) continue; const z = rz(d[i], base); if (!best || Math.abs(z) > Math.abs(best.z)) best = { v: d[i], z }; }
  return best && Number.isFinite(best.z) ? best : null;
}
function oiFeat(v, W) {
  const n = v.length; if (n < W + 30 || !(v[n - 1 - W] > 0)) return null;
  const cur = v[n - 1] / v[n - 1 - W] - 1, base = [];
  for (let i = W; i < n - W; i++) if (v[i - W] > 0) base.push(v[i] / v[i - W] - 1);
  return { v: cur, z: rz(cur, base) };
}
const IND = [
  { k: 'fcvd', n: '合約 CVD', w: 1, bar: false },
  { k: 'oi', n: '未平倉合約', w: 1, bar: false },
  { k: 'scvd', n: '現貨 CVD', w: 1.5, bar: false },
  { k: 'sbar', n: '現貨 Delta Bars', w: 0.75, bar: true },
  { k: 'fbar', n: '合約 Delta Bars', w: 0.75, bar: true }
];
function detect(fd, oiv, sd, W) {
  const S = ST.set, th = { sum: +S.zSum > 0 ? +S.zSum : 5, bar: +S.zBar > 0 ? +S.zBar : 5 };   // z 值門檻：擁有者在掃描條件自己設（累積型／單根型）
  const F = { fcvd: sumFeat(fd, W), oi: oiv ? oiFeat(oiv, W) : null, scvd: sd ? sumFeat(sd, W) : null, sbar: sd ? barFeat(sd, W) : null, fbar: barFeat(fd, W) };
  let score = 0, abN = 0;
  const ind = IND.map(I => {
    const f = F[I.k]; const ok = f && Number.isFinite(f.z);
    const ab = !!(ok && Math.abs(f.z) >= (I.bar ? th.bar : th.sum));
    let dir = 0;
    if (ab) { abN++; dir = I.k === 'oi' ? (f.v > 0 && F.fcvd ? Math.sign(F.fcvd.v) : 0) : Math.sign(f.v); score += I.w * dir; }
    return { k: I.k, n: I.n, v: ok ? f.v : null, z: ok ? f.z : null, ab, dir };
  });
  if (abN < S.minN) return null;
  let dir = score >= 1 ? 1 : score <= -1 ? -1 : 0;
  if (!dir) return null;
  if (S.logic === 'absorb') dir = -dir;
  return { dir, score: Math.round(Math.abs(score) * 100) / 100, abN, ind };
}
const amt = v => { const a = Math.abs(v); return a >= 1e8 ? (a / 1e8).toFixed(2) + ' 億' : a >= 1e4 ? (a / 1e4).toFixed(a >= 1e6 ? 0 : 1) + ' 萬' : a.toFixed(a >= 100 ? 0 : 2); };
const spct = v => (v > 0 ? '+' : v < 0 ? '−' : '') + Math.abs(v).toFixed(2) + '%';
const zs = z => (z > 0 ? '+' : z < 0 ? '−' : '') + Math.abs(z).toFixed(1);
function reason(r) {
  const parts = r.ind.filter(i => i.ab).map(i => {
    const z = `（z ${zs(i.z)}）`;
    if (i.k === 'fcvd') return `合約主動${i.v > 0 ? '買' : '賣'}超 ${amt(i.v)}${z}`;
    if (i.k === 'scvd') return `現貨主動${i.v > 0 ? '買' : '賣'}超 ${amt(i.v)}${z}`;
    if (i.k === 'oi') return `持倉${i.v > 0 ? '增加' : '減少'} ${(Math.abs(i.v) * 100).toFixed(2)}%${z}`;
    if (i.k === 'sbar') return `現貨單根${i.v > 0 ? '買' : '賣'}方爆量 ${amt(i.v)}${z}`;
    return `合約單根${i.v > 0 ? '買' : '賣'}方爆量 ${amt(i.v)}${z}`;
  });
  let s = `近 ${r.win} 小時價格只動 ${spct(r.pc)}（24 小時 ${spct(r.chg)}），但${parts.join('、')}。`;
  const oi = r.ind.find(i => i.k === 'oi');
  if (oi && oi.ab && oi.v < 0) s += '持倉減少代表有人平倉離場，這項不計方向。';
  if (r.logic === 'absorb') s += r.dir > 0 ? '主動賣盤被掛單接走、價格跌不下去，依吸收反轉判斷偏多。' : '主動買盤被掛單壓住、價格漲不上去，依吸收反轉判斷偏空。';
  else s += r.dir > 0 ? '主動買盤趁橫盤進場，跟隨資金方向偏多。' : '主動賣盤趁橫盤出貨，跟隨資金方向偏空。';
  return s;
}

/* ---------------- 浮盈浮虧軌跡（網頁用同一套格式重算成功率） ---------------- */
function extend(tr, bars) {
  for (const b of bars) {
    const f = tr.dir > 0 ? b.h / tr.entry - 1 : 1 - b.l / tr.entry;
    const a = tr.dir > 0 ? 1 - b.l / tr.entry : b.h / tr.entry - 1;
    const nf = f > tr.fav + 1e-9, na = a > tr.adv + 1e-9;
    if (nf || na) { tr.fav = Math.max(tr.fav, f); tr.adv = Math.max(tr.adv, a); tr.recs.push([b.t, r5(tr.fav), r5(tr.adv), nf && na ? 1 : 0]); }
    tr.end = b.t;
  }
}
function hourClose(tr, c, bars, step) {
  tr.hc = tr.hc || [];
  for (const b of bars) {
    if (!Number.isFinite(b.c)) continue;
    const k = Math.floor((b.t - c.et) / HOUR);
    if (k >= 0 && k < 168) {
      tr.hh = tr.hh || []; tr.hl = tr.hl || [];
      const hi = r5(b.h / c.entry - 1), lo = r5(b.l / c.entry - 1);
      for (let q = tr.hh.length; q < k; q++) { tr.hh[q] = null; tr.hl[q] = null; }
      tr.hh[k] = Number.isFinite(tr.hh[k]) ? Math.max(tr.hh[k], hi) : hi;
      tr.hl[k] = Number.isFinite(tr.hl[k]) ? Math.min(tr.hl[k], lo) : lo;
    }
    const h = Math.floor((b.t + step - c.et) / HOUR);
    if (h >= 1 && h <= 168 && !Number.isFinite(tr.hc[h - 1])) { for (let q = 0; q < h - 1; q++) if (tr.hc[q] === undefined) tr.hc[q] = null; tr.hc[h - 1] = r5(b.c / c.entry - 1); }
  }
}
// 這筆單在伺服器設定的 ±範圍下是否還沒碰到成功線或失敗線（用來決定重複訊號要不要合併）
function stillOpen(c) {
  const T = ST.trade, tp = T.tp / 100 / T.lev, sl = T.sl / 100 / T.lev, tr = c.trk;
  if (!tr) return true;
  const fav = Math.max(tr.fav || 0, ...(tr.lv || []).map(p => p[1])), adv = Math.max(tr.adv || 0, ...(tr.lv || []).map(p => p[2]));
  return fav < tp && adv < sl;
}

/* ---------------- 判斷一筆單有沒有結單（跟網頁同一套規則） ---------------- */
// 🔄 反手：同一個幣出現反方向訊號，舊訊號在 flipAt 那一刻用當時價格 flipPx 結束（之前已經結單的就照原本的結果）
function evalTrade(c) {
  const E = evalTrade1(c);
  if (!c.flipAt || (!E.open && (E.exitAt || 0) <= c.flipAt)) return E;
  const pnl = Math.round(c.dir * (c.flipPx / c.entry - 1) * ST.trade.lev * 1000) / 10;
  return { st: E.st === 'win' ? 'win' : 'timeout', at: E.st === 'win' ? E.at : c.flipAt, exitAt: c.flipAt, pnl, how: 'flip' };
}
function evalTrade1(c) {
  const T = ST.trade, tr = c.trk || c;
  let recs = tr.recs || [];
  const lv = (tr.lv || []).filter(p => !tr.end || p[0] >= tr.end + (tr.step || 60000));
  if (lv.length) {
    recs = recs.slice(); let cf = recs.length ? recs[recs.length - 1][1] : 0, ca = recs.length ? recs[recs.length - 1][2] : 0;
    for (const p of lv) if (p[1] > cf || p[2] > ca) { cf = Math.max(cf, p[1]); ca = Math.max(ca, p[2]); recs.push([p[0], cf, ca, 0]); }
  }
  const tp = T.tp / 100 / T.lev, sl = T.sl / 100 / T.lev, lim = c.et + T.hold * HOUR, step = tr.step || 60000;
  const done = !!(tr.end && tr.end + step >= lim);
  const hcAt = () => { const h = tr.hc && tr.hc[T.hold - 1]; return Number.isFinite(h) ? c.dir * h * T.lev * 100 : null; };
  for (let i = 0; i < recs.length; i++) {
    const r = recs[i];
    if (r[0] >= lim) break;
    const hT = r[1] >= tp, hL = r[2] >= sl;
    if (hL) return { st: hT && r[3] ? 'amb' : 'fail', at: r[0], exitAt: r[0], pnl: -T.sl };
    if (hT) {
      if (T.exit === 'fixed') return { st: 'win', at: r[0], exitAt: r[0], pnl: T.tp, how: 'fixed' };
      // 鎖利：只有逐小時的最高、最低價，同一小時裡先高還是先低不知道 → 保守算法：
      //   先用「這小時開始前」的鎖利線檢查最低價；沒碰到，再把這小時的最高價算進去，若最低價低於新的鎖利線，就當作先衝高再跑回、以新鎖利線出場
      let lockP = T.tp;
      if (tr.hl && !tr.noHL) {
        const H0 = Math.floor((r[0] - c.et) / HOUR), nH = Math.min(T.hold, tr.hl.length), R = f => f * T.lev * 100;
        const hiAt = h => (c.dir > 0 ? tr.hh[h] : -tr.hl[h]), loAt = h => (c.dir > 0 ? tr.hl[h] : -tr.hh[h]);
        let pk = R(r[1]); if (Number.isFinite(hiAt(H0))) pk = Math.max(pk, R(hiAt(H0)));   // 達標那一小時：只把最高價算進去（最低價可能在達標之前）
        for (let h = H0 + 1; h < nH; h++) {
          const lo = loAt(h), hi = hiAt(h); if (!Number.isFinite(lo)) continue;
          const l0 = lockAt(pk); if (R(lo) <= l0) return { st: 'win', at: r[0], exitAt: c.et + h * HOUR, pnl: l0, how: 'lock' };
          if (Number.isFinite(hi)) pk = Math.max(pk, R(hi));
          const l1 = lockAt(pk); if (R(lo) <= l1) return { st: 'win', at: r[0], exitAt: c.et + (h + 1) * HOUR, pnl: l1, how: 'lock' };
        }
        lockP = lockAt(pk);
      }
      if (done) { const v = hcAt(); return { st: 'win', at: r[0], exitAt: lim, pnl: v === null ? lockP : Math.max(lockP, v), how: 'hold' }; }
      return { st: 'win', at: r[0], open: true };      // 達標後持有中，還沒結單
    }
  }
  if (!done) return { st: 'open', open: true };
  const v = hcAt();
  return { st: 'timeout', at: lim, exitAt: lim, pnl: v === null ? 0 : v };
}
const isLive = c => !!evalTrade(c).open;
// 已經結單的卡片先標記為「通知過」，避免改設定或重開伺服器時一次跳出一堆結單訊息
function markSettledNotified() { for (const c of ST.cards) if (c.et && !isLive(c)) c.nx = 1; }
markSettledNotified();

/* ---------------- Discord 通知（Webhook） ---------------- */
// Webhook 網址長這樣：https://discord.com/api/webhooks/數字/一長串英數字
const DC_RE = /^https:\/\/(?:(?:canary|ptb)\.)?discord(?:app)?\.com\/api\/webhooks\/\d+\/[\w-]+$/;
const DC_OK = u => DC_RE.test(u) || (process.env.DC_TEST === '1' && /^http:\/\/127\.0\.0\.1:\d+\/api\/webhooks\//.test(u));
const DC = { q: [], busy: false, st: new Map() };        // st：每個 Webhook 最後一次的傳送結果（給網站顯示，不存檔）
const dcErr = (status, txt) => status === 404 ? 'Webhook 不存在（可能被刪掉了），請到 Discord 重新複製網址' : status === 401 || status === 403 ? 'Webhook 網址無效，請重新複製' : status === 400 ? `Discord 拒收這則訊息（${String(txt).slice(0, 80)}）` : `Discord 回應錯誤 ${status}`;
function dcStat(url) { const x = url && DC.st.get(url); return x ? { ok: x.ok, at: x.at, err: x.err || '' } : null; }
function dcSend(content, cfg, force) {
  if (!cfg || !cfg.webhook) return Promise.resolve(false);
  const x = DC.st.get(cfg.webhook);
  if (!force && x && x.pauseTo > Date.now()) return Promise.resolve(false);   // 這個網址連續失敗：暫停 5 分鐘，不要卡住別人的通知（測試訊息不受限）
  return new Promise(ok => { DC.q.push({ content, cfg, ok }); dcRun(); });
}
async function dcRun() {
  if (DC.busy) return; DC.busy = true;
  while (DC.q.length) {
    const m = DC.q.shift();
    let sent = false;
    for (let tries = 0; tries < 3 && !sent; tries++) {
      try {
        const r = await fetch(m.cfg.webhook, {
          method: 'POST', headers: { 'Content-Type': 'application/json' }, signal: AbortSignal.timeout(8000),
          body: JSON.stringify({ ...(typeof m.content === 'string' ? { content: m.content.slice(0, 1900) } : m.content), ...(m.cfg.ownName ? {} : { username: 'QEVRAX' }), allowed_mentions: { parse: [] } })   // 字串＝一般訊息；物件＝卡片（embeds）
        });
        if (r.status === 429) { const j = await r.json().catch(() => ({})); await sleep(Math.ceil((+j.retry_after || 2) * 1000) + 200); continue; }   // Discord 限速，等一下再送
        if (!r.ok) { const tx = (await r.text().catch(() => '')).slice(0, 200); log('Discord 傳送失敗', r.status, tx); m.err = dcErr(r.status, tx); break; }
        sent = true;
      } catch (e) {
        log('Discord 傳送失敗', e.message); const to = /timeout|abort/i.test(e.name + e.message);
        m.err = to ? '連不到 Discord（逾時）' : `連不到 Discord（${e.message}）`;
        if (to) break;                                 // 逾時代表整個連不上：不重試，免得卡住其他人的通知
        await sleep(1500);
      }
    }
    { const prev = DC.st.get(m.cfg.webhook) || {}, fails = sent ? 0 : (prev.fails || 0) + 1;
      DC.st.set(m.cfg.webhook, { ok: sent, at: Date.now(), err: sent ? '' : (m.err || '傳送失敗'), fails, pauseTo: fails >= 3 ? Date.now() + 5 * 60000 : 0 }); }
    m.ok(sent);
    await sleep(800);
  }
  DC.busy = false;
}
const TZ = 8 * HOUR;                                    // 訊息裡的時間用台北時間
const p2 = x => String(x).padStart(2, '0');
const tw = t => { const d = new Date(t + TZ); return `${p2(d.getUTCMonth() + 1)}/${p2(d.getUTCDate())} ${p2(d.getUTCHours())}:${p2(d.getUTCMinutes())}`; };
const fpx = p => { if (!(p > 0)) return '—'; const d = p >= 1000 ? 2 : p >= 10 ? 3 : p >= 1 ? 4 : Math.min(10, Math.max(4, 3 - Math.floor(Math.log10(p)))); return p.toFixed(d + 1); };
const durTxt = ms => { const m = Math.round(ms / 60000); return m < 60 ? m + ' 分' : m < 1440 ? (m / 60).toFixed(1) + ' 小時' : (m / 1440).toFixed(1) + ' 天'; };
const mdEsc = s => String(s).replace(/[*_~`|>\\]/g, c => '\\' + c);
function notifyEntry(c) {
  const T = ST.trade;
  const tpPx = c.entry * (1 + c.dir * T.tp / 100 / T.lev), slPx = c.entry * (1 - c.dir * T.sl / 100 / T.lev);
  const ab = (c.ind || []).filter(i => i.ab).map(i => `${i.n} z${i.z > 0 ? '+' : ''}${i.z.toFixed(1)}`).join('、');
  const bt = c.btcD !== undefined ? `\nBTC ${c.btcD > 0 ? '偏多' : c.btcD < 0 ? '偏空' : '讀不到'}${c.btcChg !== null && c.btcChg !== undefined ? `（${c.btcChg > 0 ? '+' : ''}${c.btcChg}%）` : ''}・${c.btcD === c.dir ? '順勢' : '逆勢'}（需要 ${c.btcNeed} 項，${c.btcPass === false ? '**沒過 BTC 過濾**，有開過濾的人不會下單' : '有過 BTC 過濾'}）` : '';
  dcAll(`📡 **訊號**｜${c.dir > 0 ? '🟢 **做多**' : '🔴 **做空**'} **${mdEsc(c.sym)}**（數據異常 ${c.abN}/5）${bt}\n` +   // 只發訊號本身；模擬倉的達標價、失敗價不發
    `訊號價 **${fpx(c.entry)}**\n${ab ? '異常：' + mdEsc(ab) + '\n' : ''}時間 ${tw(c.et)}（台北）`, (N, X) => N.enabled && N.entry && !(X.A.lt.btcF && c.btcPass === false));
}
function notifyExit(c, E) {
  const T = ST.trade;
  const head = E.how === 'flip' ? '🔄 **反手**' : E.st === 'win' ? '✅ **成功**' : E.st === 'timeout' ? '⏱ **逾時**' : '❌ **失敗**';
  const how = E.how === 'flip' ? '（出現反方向訊號，用當時價格結束）' : E.how === 'lock' ? `（跑回鎖利線 +${E.pnl}% 出場）` : E.how === 'hold' ? `（持有到 ${T.hold} 小時到期）` : E.st === 'amb' ? '（同一根 K 棒兩邊都碰到，保守算失敗）' : '';
  const pnl = (E.pnl > 0 ? '+' : E.pnl < 0 ? '−' : '') + Math.abs(E.pnl).toFixed(0) + '%';
  return;                                             // 模擬倉的結果不發 Discord（使用者要求）；網站上的卡片、歷史紀錄照常顯示
  dcAll(`📡 **訊號模擬結果**｜${head} ${c.dir > 0 ? '做多' : '做空'} **${mdEsc(c.sym)}** **${pnl}**${how}\n` +
    `訊號價 ${fpx(c.entry)}（${tw(c.et)}）\n持有 ${durTxt((E.exitAt || Date.now()) - c.et)}・${T.lev}x\n-# 這是訊號的模擬結果，不代表交易所的倉位已經平倉`, (N, X) => N.enabled && N.exit && !(X.A.lt.btcF && c.btcPass === false));
}
function checkExits() {
  let ch = false;
  for (const c of ST.cards) {
    if (!c.et || c.nx) continue;
    const E = evalTrade(c);
    if (E.open) continue;
    c.nx = 1; ch = true;
    notifyExit(c, E);
  }
  if (ch) touchCards();
}

/* ---------------- 掃描 ---------------- */
const SCAN = { running: false, last: 0, dur: 0, total: 0, flatN: 0, done: 0, todo: 0, found: 0, err: '', btc: null, btcSkip: 0 };
/* ---------------- 🧭 BTC 方向過濾：進場前先看 BTC 往哪走 ----------------
   順勢（訊號方向跟 BTC 一樣）至少 btcWith 項異常；逆勢至少 btcAgainst 項。讀不到 BTC 資料時保守處理：兩個方向都要用逆勢的門檻。
   判斷方式：24h＝現價比 24 小時前；day＝現價比今天開盤（台北 08:00）；4h＝現價比 4 小時前 */
const BTCL = { k: [], at: 0, busy: false };
const btcRef = (k, t, mode) => {                       // k：BTC 1 小時 K 線（陣列或「開盤時間→K 棒」的 Map）；t：判斷的時間點 → 參考價（多久以前的價格）
  const get = t0 => (k instanceof Map ? k.get(t0) : k.find(x => x.t === t0));
  if (mode === 'day') { const b = get(Math.floor((t - 1) / (24 * HOUR)) * 24 * HOUR); return b ? b.o : null; }
  const back = mode === '4h' ? 4 : 24, b = get(Math.floor(t / HOUR) * HOUR - (back + 1) * HOUR);   // 這根 K 棒的收盤＝back 小時前的價格
  return b ? b.c : null;
};
function btcDirFrom(px, ref) { if (!(px > 0 && ref > 0)) return { d: 0, chg: null }; const chg = (px / ref - 1) * 100; return { d: chg > 0 ? 1 : chg < 0 ? -1 : 0, chg: Math.round(chg * 100) / 100 }; }
async function btcRefresh() {                          // 即時用：每 5 分鐘抓一次 BTC 1 小時 K 線
  if (BTCL.busy || Date.now() - BTCL.at < 5 * 60000) return; BTCL.busy = true;
  try { BTCL.k = await BN.fut('BTCUSDT', '1h', 60); BTCL.at = Date.now(); } catch (e) {}
  BTCL.busy = false;
}
function btcNow() {
  const px = PX.map.BTCUSDT || (BTCL.k.length ? BTCL.k[BTCL.k.length - 1].c : 0), now = Date.now();
  return { ...btcDirFrom(px, btcRef(BTCL.k, now, ST.set.btcMode)), mode: ST.set.btcMode, px };
}
const btcNeed = (dir, bd, S = ST.set) => (!S.btcF ? S.minN : bd === 0 ? Math.max(S.btcWith, S.btcAgainst) : dir === bd ? S.btcWith : S.btcAgainst);
const CACHE = new Map();
async function getData(u, N) {
  const now = Date.now();
  let c = CACHE.get(u.id);
  if (!c || now - c.full > HOUR) c = { full: now, k: null, sp: null, oi: null, oiAt: 0 };
  const inc = !!c.k;
  c.k = mergeBars(inc ? c.k : null, await BN.fut(u.id, '1h', inc ? 3 : N), N);
  if (now - c.oiAt > 300000) { c.oi = await BN.oi(u.id, '1h', N).catch(() => c.oi); c.oiAt = now; }
  if (u.spot) c.sp = mergeBars(inc ? c.sp : null, await BN.spot(u.spot, '1h', inc && c.sp ? 3 : N).catch(() => []), N);
  CACHE.set(u.id, c);
  return { k: c.k, oi: c.oi, sp: c.sp && c.sp.length ? c.sp : null };
}
async function analyze(u) {
  const N = 168, W = ST.set.win;
  const { k, oi, sp } = await getData(u, N);
  const n = k.length; if (n < W + 31) return null;
  const pc = (k[n - 1].c / k[n - 1 - W].c - 1) * 100;
  if (Math.abs(pc) > ST.set.flat) return null;
  const D = detect(k.map(x => x.d), oi ? oi.map(x => x.v) : null, sp ? sp.map(x => x.d) : null, W);
  if (!D) return null;
  return Object.assign({ sym: u.sym, pid: u.id, spot: u.spot, src: 'binance', last: k[n - 1].c, chg: u.chg, amp: u.amp, qv: u.qv, pc, win: W, logic: ST.set.logic, unitOk: true }, D);
}
function addCard(r) {
  const now = Date.now();
  {                                                    // 🧭 BTC 方向過濾：訊號照樣產生，記下有沒有過；開著過濾的帳號才擋（不通知、不下單、不算成功率）
    const B = btcNow(), need = btcNeed(r.dir, B.d, { ...ST.set, btcF: 1 });
    r.btcD = B.d; r.btcChg = B.chg; r.btcNeed = need; r.btcPass = r.abN >= need;
  }
  r.why = reason(r);
  // 同一個幣還有單沒結單 → 不開新單。同方向就更新一下「最後偵測」的數字；反方向直接忽略
  const live = ST.cards.find(c => c.sym === r.sym && c.et && isLive(c));
  if (live && live.dir !== r.dir) {                    // 🔄 反方向訊號：舊訊號用現價結束，接著開新訊號（實盤也跟著反手）
    live.flipAt = now; live.flipPx = PX.map[live.pid] || r.last; live.flipTo = r.dir;
    log('反手', r.sym, live.dir > 0 ? '多→空' : '空→多');
    touchCards();
  } else if (live) {
    if (live.dir === r.dir) {
      // 原本沒過 BTC 過濾、這次異常項數夠了：開著過濾的帳號現在才進場（沒開過濾的帳號當初就進了）
      const late = live.btcPass === false && r.btcPass;
      const { entry, et, id, t0, btcPass, ...rest } = r;
      if (late) { live.btcPass = true; live.btcLate = now; }
      for (const X of allX()) {                          // 開著過濾、現在才通過的帳號：走反手流程（手上有反方向的自動單就先平掉）
        if (!X.A.lt.on) continue;
        const F = X.LT.flipTry || (X.LT.flipTry = {});
        if (late && X.A.lt.btcF) { F[live.sym] = now; ltFlipOpen(X, live); continue; }
        // 補反手：之前沒反手成功（例如當時沒過 BTC 過濾），這個訊號又出現、而且對這個帳號有過 → 補做反手；同一個幣 10 分鐘最多試一次
        const pass = !(X.A.lt.btcF && live.btcPass === false);
        if (pass && now - (F[live.sym] || 0) > 10 * 60000 && ltOpenTrades(X).some(t => t.sym === live.sym && t.dir !== live.dir && t.positionId)) { F[live.sym] = now; log('補反手', X.uid, live.sym); ltFlipOpen(X, live); }
      }
      Object.assign(live, rest, now - live.t >= 300000 ? { t: now, hits: (live.hits || 1) + 1 } : {});
      touchCards();
    }
    return;
  }
  const c = Object.assign(r, { id: r.sym + '-' + now, t0: now, t: now, hits: 1, entry: r.last, et: now });
  log('新訊號', r.sym, r.dir > 0 ? '做多' : '做空', r.abN + '/5');
  ST.cards.unshift(c);
  ST.cards = ST.cards.slice(0, 300);
  touchCards();
  if (c.btcPass === false) SCAN.btcSkip++;
  notifyEntry(c);
  for (const X of allX()) if (X.A.lt.on) ltFlipOpen(X, c);   // 每個「開始交易」的帳號各自用自己的金鑰下單（手上有反方向的自動單就先反手平倉）
}
async function scan() {
  if (SCAN.running) return; SCAN.running = true;
  await btcRefresh(); SCAN.btc = btcNow();              // 每個帳號自己決定要不要過濾，BTC 方向一律更新
  const t0 = Date.now(); SCAN.err = ''; SCAN.done = 0; SCAN.found = 0;
  try {
    const uni = await BN.universe(), S = ST.set;
    const flat = uni.filter(u => Math.abs(u.chg) <= S.flat && u.amp <= S.range && u.qv >= S.minVol * 1e4).sort((a, b) => b.qv - a.qv);
    SCAN.total = uni.length; SCAN.flatN = flat.length; SCAN.todo = flat.length;
    let idx = 0;
    const worker = async () => { while (idx < flat.length) { const u = flat[idx++]; try { const r = await analyze(u); if (r) { SCAN.found++; addCard(r); } } catch (e) {} SCAN.done++; } };
    await Promise.all(Array.from({ length: 8 }, worker));
    SCAN.okAt = Date.now();
  } catch (e) { SCAN.err = e.message; log('掃描失敗', e.message); }
  SCAN.last = Date.now(); SCAN.dur = SCAN.last - t0; SCAN.running = false;
}

/* ---------------- 追蹤 ---------------- */
async function trackCard(c, now) {
  if (!c.trk) c.trk = { dir: c.dir, entry: c.entry, recs: [], fav: 0, adv: 0, end: 0, step: 60000, cur: c.entry };
  const tr = c.trk;
  if (tr.end && tr.end - c.et >= TRACK_MAX) return false;
  const from = tr.end ? tr.end + 60000 : Math.floor(c.et / 60000) * 60000 + 60000;
  if (now - from < 60000) return false;
  const lim = Math.min(1000, Math.ceil((now - from) / 60000) + 1);
  const k = await getJSON(`${BF}/fapi/v1/klines?symbol=${c.pid}&interval=1m&startTime=${from}&limit=${lim}`);
  const bars = k.map(r => ({ t: +r[0], h: +r[2], l: +r[3], c: +r[4] }));
  if (!bars.length) return false;
  if (!tr.curAt || now >= tr.curAt) { tr.cur = bars[bars.length - 1].c; tr.curAt = now; }
  const closed = bars.filter(b => b.t + 60000 <= now && b.t - c.et < TRACK_MAX);
  extend(tr, closed); hourClose(tr, c, closed, 60000);
  if (tr.lv) tr.lv = tr.lv.filter(p => p[0] >= tr.end + 60000);
  return true;
}
async function trackBT(t, now) {
  if (now - t.et > TRACK_MAX + 900000) return false;
  const from = (t.end || t.et - 900000) + 900000;
  if (from - t.et >= TRACK_MAX || now - from < 900000 * 2) return false;
  const k = await getJSON(`${BF}/fapi/v1/klines?symbol=${t.pid}&interval=15m&startTime=${from}&limit=${Math.min(1000, Math.ceil((now - from) / 900000) + 1)}`);
  const bars = k.map(r => ({ t: +r[0], h: +r[2], l: +r[3], c: +r[4] })).filter(b => b.t + 900000 <= now && b.t - t.et < TRACK_MAX);
  if (!bars.length) return false;
  const last = t.recs.length ? t.recs[t.recs.length - 1] : null;
  t.fav = last ? last[1] : 0; t.adv = last ? last[2] : 0;
  extend(t, bars); hourClose(t, t, bars, 900000);
  delete t.fav; delete t.adv;
  return true;
}
let tracking = false;
async function trackAll() {
  if (tracking) return; tracking = true;
  const now = Date.now(); let c1 = false, c2 = false;
  for (const c of ST.cards.slice()) { if (c.et && c.entry) try { if (await trackCard(c, now)) c1 = true; } catch (e) {} }
  for (const t of ST.bt.trades) try { if (await trackBT(t, now)) c2 = true; } catch (e) {}
  if (c1) touchCards(); if (c2) touchBT();
  checkExits();
  tracking = false;
}
// 每 3 秒抓一次全市場最新價，記下還沒被 1 分鐘 K 線涵蓋的極值點
const PX = { at: 0, map: {} };
const BXT = { at: 0, list: [], px: {} };                 // Bitunix 全市場行情：只在 Bitunix 上架的幣（Binance 沒有）用這裡的價格
async function bxTickers(force) {
  if (!force && Date.now() - BXT.at < 4000) return BXT.list;
  const r = await fetch(BXAPI + '/api/v1/futures/market/tickers', { signal: AbortSignal.timeout(10000) }).then(x => x.json());
  if (!r || r.code !== 0 || !Array.isArray(r.data)) throw new Error(`Bitunix 行情讀取失敗（${(r && (r.msg || r.code)) || '沒有回應'}）`);
  const px = {}, list = r.data.map(x => { const sym = String(x.symbol || ''), last = +(x.lastPrice ?? x.last ?? x.markPrice) || 0, qv = +(x.quoteVol ?? x.quoteVolume) || (+(x.baseVol ?? x.volume) || 0) * last; if (sym && last > 0) px[sym] = last; return { sym, last, qv }; }).filter(u => u.sym && u.last > 0);
  BXT.at = Date.now(); BXT.list = list; BXT.px = px; return list;
}
const bxOnlyUsed = () => !!(ST.srx && ST.srx.bxOnly !== false);
setInterval(() => { if (bxOnlyUsed()) bxTickers().catch(() => {}); }, 5000);   // 每 5 秒更新一次 Bitunix 價格（只補 Binance 沒有的幣）
async function pollPx() {
  try {
    const list = await getJSON(BF + '/fapi/v1/ticker/price');
    const t = Date.now(), m = {}; list.forEach(x => { m[x.symbol] = +x.price; });
    if (Date.now() - BXT.at < 60000) for (const s in BXT.px) if (!(m[s] > 0)) m[s] = BXT.px[s];   // ➕ 只在 Bitunix 上架的幣：補上 Bitunix 的價格（止盈、止損、模擬盤才算得到）
    PX.at = t; PX.map = m;
    let ch = false;
    for (const c of ST.cards) {
      if (!c.et || !c.entry || t - c.et > TRACK_MAX) continue;
      const px = m[c.pid]; if (!(px > 0)) continue;
      c.px = px; c.pxAt = t;
      if (!c.trk) c.trk = { dir: c.dir, entry: c.entry, recs: [], fav: 0, adv: 0, end: 0, step: 60000, cur: c.entry };
      const tr = c.trk; tr.lv = tr.lv || [];
      const f = c.dir > 0 ? px / c.entry - 1 : 1 - px / c.entry, a = -f;
      const mf = tr.lv.reduce((x, p) => Math.max(x, p[1]), tr.fav || 0), ma = tr.lv.reduce((x, p) => Math.max(x, p[2]), tr.adv || 0);
      if (f > mf + 1e-9 || a > ma + 1e-9) { tr.lv.push([t, r5(f), r5(a)]); if (tr.lv.length > 400) tr.lv = tr.lv.slice(-400); ch = true; }
    }
    if (ch) touchCards();
    checkExits();
    await ltManage();
  } catch (e) {}
}

/* ---------------- 回測 ---------------- */
const BTP = { run: false, stop: false, done: 0, total: 0, found: 0, skipped: 0, msg: '', at: 0 };
const BTC = new Map();
const tailN = (arr, per, max) => arr && arr.length ? Math.min(max, Math.ceil((Date.now() - arr[arr.length - 1].t) / per) + 2) : max;
async function btBase(u) {
  let c = BTC.get(u.id);
  if (c && Date.now() - c.at > 6 * HOUR) c = null;
  if (!c) c = { k: await BN.fut(u.id, '1h', 500), at: Date.now() };
  else c.k = mergeBars(c.k, await BN.fut(u.id, '1h', tailN(c.k, HOUR, 500)), 500);
  BTC.set(u.id, c); return c;
}
async function btExtra(u, c) {
  await Promise.all([
    (async () => { c.oi = c.oi ? mergeBars(c.oi, await BN.oi(u.id, '1h', tailN(c.oi, HOUR, 500)).catch(() => []), 500) : await BN.oi(u.id, '1h', 500).catch(() => null); })(),
    (async () => { if (!u.spot) { c.sp = null; return; } c.sp = c.sp ? mergeBars(c.sp, await BN.spot(u.spot, '1h', tailN(c.sp, HOUR, 500)).catch(() => []), 500) : await BN.spot(u.spot, '1h', 500).catch(() => null); })()
  ]);
}
async function btBars(u, c, start) {
  const P15 = 900000, page = 1000 * P15;
  const get = (from, lim) => getJSON(`${BF}/fapi/v1/klines?symbol=${u.id}&interval=15m&startTime=${from}&limit=${lim}`).then(r => r.map(x => ({ t: +x[0], h: +x[2], l: +x[3], c: +x[4] })));
  if (c.b15 && c.b15.length && c.b15[0].t <= start) {
    const n = tailN(c.b15, P15, 1000);
    if (n < 1000) { c.b15 = mergeBars(c.b15, await get(c.b15[c.b15.length - 1].t, n), 4000); return; }
  }
  const pages = [];
  for (let f = start; f < Date.now(); f += page) pages.push(get(f, 1000));
  c.b15 = (await Promise.all(pages)).flat().sort((a, b) => a.t - b.t);
}
async function backtest(N) {
  if (BTP.run) return;
  Object.assign(BTP, { run: true, stop: false, done: 0, total: 0, found: 0, skipped: 0, msg: '取得合約清單…' });
  const S = ST.set, W = S.win, trades = [];
  try {
    const uni = await BN.universe();
    const list = uni.sort((a, b) => b.qv - a.qv).slice(0, N || uni.length);
    BTP.total = list.length; BTP.msg = '';
    // BTC 1 小時 K 線：用來判斷每一筆訊號當下 BTC 的方向（每種判斷方式都記下來，之後換方式也能比較）
    const bk = (await btBase({ id: 'BTCUSDT', sym: 'BTCUSDT' })).k, bpx = new Map(bk.map(x => [x.t, x.c]));
    const btcAt = (et, mode) => btcDirFrom(bpx.get(et - HOUR), btcRef(bk, et, mode));
    const one = async u => {
      const c = await btBase(u), k = c.k, n = k.length; if (n < 200) return;
      const cand = [];
      for (let i = 168; i <= n - 2; i++) {
        let hi = -Infinity, lo = Infinity, qv = 0;
        for (let j = i - 23; j <= i; j++) { hi = Math.max(hi, k[j].h); lo = Math.min(lo, k[j].l); qv += k[j].qv; }
        const chg = (k[i].c / k[i - 23].o - 1) * 100, amp = (hi - lo) / lo * 100, pc = (k[i].c / k[i - W].c - 1) * 100;
        if (Math.abs(chg) > S.flat || amp > S.range || qv < S.minVol * 1e4 || Math.abs(pc) > S.flat) continue;
        cand.push({ i, chg, pc });
      }
      if (!cand.length) return;
      await btExtra(u, c);
      const t0 = k[0].t, fd = k.map(x => x.d), oiv = new Array(n).fill(NaN), sdv = c.sp ? new Array(n).fill(NaN) : null;
      if (c.oi) c.oi.forEach(o => { const i = Math.floor((o.t - 1 - t0) / HOUR); if (i >= 0 && i < n) oiv[i] = o.v; });
      if (c.sp) { const m = new Map(k.map((x, i) => [x.t, i])); c.sp.forEach(s => { if (m.has(s.t)) sdv[m.get(s.t)] = s.d; }); }
      const sig = [];
      for (const { i, chg, pc } of cand) {
        const D = detect(fd.slice(i - 167, i + 1), c.oi ? oiv.slice(i - 167, i + 1) : null, sdv ? sdv.slice(i - 167, i + 1) : null, W);
        if (D) sig.push({ i, D, chg, pc });
      }
      if (!sig.length) return;
      await btBars(u, c, k[168].t + HOUR);
      const now = Date.now(), bars = c.b15.filter(b => b.t + 900000 <= now);
      // 兩條路線各自算「上一筆結單前同一個幣不開新單」：c0＝沒有 BTC 過濾、c1＝有 BTC 過濾
      let free0 = 0, free1 = 0;
      for (const { i, D, chg, pc } of sig) {
        const et = k[i].t + HOUR, B = btcAt(et, S.btcMode), need = btcNeed(D.dir, B.d, { ...S, btcF: 1 });
        const in0 = et >= free0, in1 = D.abN >= need && et >= free1;
        if (!in0 && !in1) continue;
        const tr = { id: 'bt-' + u.id + '-' + et, bt: 1, sym: u.sym, pid: u.id, spot: u.spot, src: 'binance', dir: D.dir, abN: D.abN, et, entry: k[i].c, recs: [], fav: 0, adv: 0, end: 0, step: 900000,
          btcD: B.d, btcChg: B.chg, btcNeed: need, btcMode: S.btcMode, c0: in0, c1: in1 };
        const seg = bars.filter(b => b.t >= et && b.t - et < TRACK_MAX);
        extend(tr, seg); hourClose(tr, tr, seg, 900000);
        delete tr.fav; delete tr.adv;
        Object.assign(tr, { ind: D.ind.map(x => ({ k: x.k, n: x.n, v: x.v === null ? null : (x.k === 'oi' ? r5(x.v) : Math.round(x.v)), z: x.z === null ? null : Math.round(x.z * 100) / 100, ab: x.ab })), chg, pc, win: W, logic: S.logic, unitOk: true, last: k[i].c });
        tr.why = reason(tr);
        trades.push(tr); BTP.found++;
        const E = evalTrade(tr), x = E.open ? Infinity : E.exitAt;
        if (in0) free0 = x; if (in1) free1 = x;
      }
    };
    let idx = 0;
    const worker = async () => {
      while (idx < list.length && !BTP.stop) {
        const u = list[idx++];
        try { await Promise.race([one(u), new Promise((_, no) => setTimeout(() => no(new Error('timeout')), 90000))]); }
        catch (e) { if (e.message === 'timeout') BTP.skipped++; }
        BTP.done++;
      }
    };
    await Promise.all(Array.from({ length: 6 }, worker));
    trades.sort((a, b) => b.et - a.et);
    ST.bt = { at: Date.now(), coins: BTP.done, trades: trades.slice(0, 6000), cfg: { mode: S.btcMode, w: S.btcWith, a: S.btcAgainst, minN: S.minN } };
    touchBT(); BTCMP.key = '';
    BTP.msg = BTP.stop ? `已手動停止，回測了 ${BTP.done}／${BTP.total} 個幣` : '';
    log('回測完成', BTP.done, '個幣', trades.length, '筆');
  } catch (e) { BTP.msg = '回測失敗：' + e.message; log(BTP.msg); }
  BTP.run = false; BTP.at = Date.now();
}

// 目前使用的回測紀錄：開著 BTC 過濾就用 c1 那條，關掉就用 c0 那條（舊版回測沒有標記，兩條都算）
const btActive = () => ST.bt.trades.filter(t => (ST.set.btcF ? t.c1 : t.c0) !== false);
// 🧭 有／沒有 BTC 過濾的比較：同一次回測、同一組浮盈規則，用固定本金照時間順序模擬
const BTCMP = { key: '', v: null };
function btCompare() {
  const T = ST.trade, key = BV + '|' + JSON.stringify(T) + '|' + JSON.stringify(ST.eq) + '|' + ST.rep.cap;
  if (BTCMP.key === key) return BTCMP.v;
  const all = ST.bt.trades.filter(t => t.c0 !== undefined); let v = null;
  if (all.length) {
    const start = Math.min(...all.map(t => t.et)), end = Date.now() + 1, cap = ST.rep.cap;
    const one = list => {
      const r = simReport(list, start, end, cap), E = list.map(t => evalTrade(t));
      const done = E.filter(e => !e.open), w = done.filter(e => e.st === 'win').length;
      const sum = done.reduce((a, e) => a + (Number.isFinite(e.pnl) ? e.pnl : 0), 0);
      return { n: list.length, long: list.filter(t => t.dir > 0).length, short: list.filter(t => t.dir < 0).length, done: done.length, win: w,
        rate: done.length ? Math.round(w / done.length * 1000) / 10 : null, sum: Math.round(sum), avg: done.length ? Math.round(sum / done.length * 10) / 10 : null,
        endCap: r.endCap, pnl: r.pnl, ret: r.ret, mdd: r.mdd, fees: r.fees, longPl: r.longPl, shortPl: r.shortPl, taken: r.n, skipped: r.skipped };
    };
    const off = all.filter(t => t.c0), on = all.filter(t => t.c1);
    v = { start, end: end - 1, at: ST.bt.at, coins: ST.bt.coins, cfg: ST.bt.cfg || null, off: one(off), on: one(on),
      cut: { n: off.filter(t => !t.c1).length, long: off.filter(t => !t.c1 && t.dir > 0).length, short: off.filter(t => !t.c1 && t.dir < 0).length },
      bySide: { with: one(on.filter(t => t.btcD === t.dir)), against: one(on.filter(t => t.btcD !== t.dir)) } };
  }
  BTCMP.key = key; BTCMP.v = v; return v;
}
/* ---------------- 雙週結算報告 ---------------- */
// 把某一段期間「進場」的單，用固定本金照時間順序模擬一次；期末還沒出場的單，用結算當下的現價平倉
function simReport(list, start, end, cap) {
  const T = ST.trade, Q = ST.eq, feeR = Q.fee / 100;
  const tr = list.filter(c => c.et >= start && c.et < end && c.entry > 0).map(c => {
    const E = evalTrade(c);
    let xt = E.open ? 0 : E.exitAt, pnl = E.pnl, marked = false;
    if (E.open || !xt || xt > end) {
      // 期末還沒出場：歷史期間用那筆單自己記錄的「期末那個小時的收盤價」，最近一期用現價
      const h = Math.floor((end - c.et) / HOUR), hv = c.hc && h >= 1 ? c.hc[h - 1] : null, px = PX.map[c.pid];
      const cur = Number.isFinite(hv) && end < Date.now() - 2 * HOUR ? c.dir * hv * T.lev * 100 : px > 0 ? c.dir * (px / c.entry - 1) * T.lev * 100 : 0;
      pnl = E.st === 'win' ? Math.max(T.tp, cur) : cur; xt = end; marked = true;
    }
    if (xt <= c.et) xt = c.et + 1;                    // 進場同一刻就出場的單，出場要排在進場之後
    return { c, st: E.st, et: c.et, xt, pnl: Number.isFinite(pnl) ? pnl : 0, marked };
  });
  const ev = [];
  tr.forEach(t => { ev.push({ t: t.et, k: 0, x: t }); ev.push({ t: t.xt, k: 1, x: t }); });
  ev.sort((a, b) => a.t - b.t || b.k - a.k);
  let eq = cap, used = 0, open = 0, peak = cap, mdd = 0, low = cap, fees = 0;
  const R = { n: 0, skipped: 0, win: 0, fail: 0, timeout: 0, marked: 0, longN: 0, longPl: 0, shortN: 0, shortPl: 0 };
  const curve = [[start, cap]];
  for (const e of ev) {
    const t = e.x;
    if (e.k === 0) {
      const m = Q.mode === 'pct' ? eq * Q.amt / 100 : Q.amt;
      if (eq <= 0 || (Q.max && open >= Q.max) || used + m > eq) { t.skip = true; R.skipped++; continue; }
      t.m = m; used += m; open++; R.n++;
    } else {
      if (t.skip || !t.m) continue;
      const fee = t.m * T.lev * feeR * 2, pl = t.m * t.pnl / 100 - fee;
      eq += pl; fees += fee; used -= t.m; open--;
      if (t.marked) R.marked++; else if (t.st === 'win') R.win++; else if (t.st === 'timeout') R.timeout++; else R.fail++;
      if (t.c.dir > 0) { R.longN++; R.longPl += pl; } else { R.shortN++; R.shortPl += pl; }
      peak = Math.max(peak, eq); low = Math.min(low, eq); mdd = Math.max(mdd, peak > 0 ? (peak - eq) / peak : 0);
      curve.push([e.t, Math.round(eq * 100) / 100]);
    }
  }
  const step = Math.max(1, Math.ceil(curve.length / 150));             // 曲線最多存 150 個點
  const done = R.win + R.fail + R.timeout;
  return Object.assign(R, {
    cap, endCap: Math.round(eq * 100) / 100, pnl: Math.round((eq - cap) * 100) / 100, ret: Math.round((eq / cap - 1) * 10000) / 100,
    rate: done ? Math.round(R.win / done * 1000) / 10 : null, fees: Math.round(fees * 100) / 100, mdd: Math.round(mdd * 1000) / 10,
    low: Math.round(low * 100) / 100, longPl: Math.round(R.longPl * 100) / 100, shortPl: Math.round(R.shortPl * 100) / 100,
    curve: curve.filter((_, i) => i % step === 0 || i === curve.length - 1)
  });
}
const REP = { busy: false, msg: '' };
let RV = Date.now();
async function settle(manual) {
  if (REP.busy) return; REP.busy = true; REP.msg = '結算中：先回測這一期…';
  try {
    while (BTP.run) await sleep(2000);                 // 有回測正在跑就等它跑完
    const end = Date.now(), start = end - ST.rep.days * 24 * HOUR;
    await backtest(ST.rep.btN);
    const r = {
      id: end, start, end, manual: !!manual, cfg: { ...ST.eq, ...ST.trade, btc: ST.set.btcF ? { mode: ST.set.btcMode, w: ST.set.btcWith, a: ST.set.btcAgainst } : null, cap: ST.rep.cap, btN: ST.rep.btN },
      bt: simReport(btActive(), start, end, ST.rep.cap), live: simReport(ST.cards.filter(c => !(ST.set.btcF && c.btcPass === false)), start, end, ST.rep.cap)
    };
    ST.reports.unshift(r); ST.reports = ST.reports.slice(0, 60);
    if (!manual) ST.rep.next = end + ST.rep.days * 24 * HOUR;
    RV++; dirty = true;
    log('結算完成', `回測 ${r.bt.endCap}U（${r.bt.n} 筆）`, `即時 ${r.live.endCap}U（${r.live.n} 筆）`);
    const sg = v => (v > 0 ? '+' : v < 0 ? '−' : '') + Math.abs(v).toFixed(2);
    if (false) dcAll(`📊 **雙週結算**（${tw(start)} ～ ${tw(end)}，每期本金 ${ST.rep.cap}U）\n` +
      `回測：${r.bt.endCap}U（**${sg(r.bt.pnl)}U**，${sg(r.bt.ret)}%），${r.bt.n} 筆，成功率 ${r.bt.rate ?? '—'}%\n` +
      `即時：${r.live.endCap}U（**${sg(r.live.pnl)}U**，${sg(r.live.ret)}%），${r.live.n} 筆，成功率 ${r.live.rate ?? '—'}%`, N => N.enabled);
    REP.msg = '';
  } catch (e) { REP.msg = '結算失敗：' + e.message; log(REP.msg); }
  REP.busy = false;
}
/* 歷史結算：一次往回抓很多期（例如 15 期 × 14 天 ≈ 7 個月），每期一樣用固定本金
   注意：幣安的持倉歷史只保留 30 天，所以更早的期間只用其他四項指標判斷 */
async function getRange(base, per, from, to) {
  const pages = [];
  for (let f = from; f < to; f += 1000 * per) pages.push(getJSON(`${base}&startTime=${f}&limit=1000`).catch(() => []));
  const m = new Map();
  (await Promise.all(pages)).flat().forEach(r => m.set(+r[0], r));
  return [...m.values()].sort((a, b) => a[0] - b[0]);
}
async function historyReports(periods) {
  if (REP.busy) throw new Error('正在結算中，請稍等');
  REP.busy = true;
  try {
    while (BTP.run) await sleep(2000);
    const D = ST.rep.days * 24 * HOUR, live = ST.reports.filter(r => !r.hist).sort((a, b) => a.start - b.start);
    const anchor = live.length ? live[0].start : Date.now();          // 接在第一期正式結算之前，避免重疊
    const t0 = anchor - periods * D, from = t0 - 8 * 24 * HOUR;       // 多抓 8 天當作比較基準
    const S = ST.set, W = S.win, cap = ST.rep.cap, now = Date.now();
    const uni = await BN.universe();
    const list = uni.sort((a, b) => b.qv - a.qv).slice(0, ST.rep.btN || uni.length);
    const trades = []; let idx = 0, done = 0;
    // 🧭 BTC 方向過濾：跟即時進場用同一套規則（BTC 1 小時 K 線多抓 2 天，才算得到最前面的 24 小時漲跌）
    const bkm = new Map((await getRange(`${BF}/fapi/v1/klines?symbol=BTCUSDT&interval=1h`, HOUR, from - 2 * 24 * HOUR, anchor)).map(r => [+r[0], { t: +r[0], o: +r[1], c: +r[4] }]));
    const btcAt = et => { const b = bkm.get(et - HOUR); return btcDirFrom(b ? b.c : 0, btcRef(bkm, et, S.btcMode)); };
    const one = async u => {
      const kr = await getRange(`${BF}/fapi/v1/klines?symbol=${u.id}&interval=1h`, HOUR, from, anchor);
      const k = kr.map(r => ({ t: +r[0], o: +r[1], h: +r[2], l: +r[3], c: +r[4], qv: +r[7], d: 2 * +r[10] - +r[7] }));
      const n = k.length; if (n < 200) return;
      const sr = u.spot ? await getRange(`${BS}/api/v3/klines?symbol=${u.spot}&interval=1h`, HOUR, from, anchor) : [];
      const sm = new Map(sr.map(r => [+r[0], 2 * +r[10] - +r[7]]));
      const fd = k.map(x => x.d), sdv = sr.length ? k.map(x => sm.has(x.t) ? sm.get(x.t) : NaN) : null;
      const sig = [];
      for (let i = 168; i <= n - 2; i++) {
        if (k[i].t + HOUR < t0) continue;
        let hi = -Infinity, lo = Infinity, qv = 0;
        for (let j = i - 23; j <= i; j++) { hi = Math.max(hi, k[j].h); lo = Math.min(lo, k[j].l); qv += k[j].qv; }
        const chg = (k[i].c / k[i - 23].o - 1) * 100, amp = (hi - lo) / lo * 100, pc = (k[i].c / k[i - W].c - 1) * 100;
        if (Math.abs(chg) > S.flat || amp > S.range || qv < S.minVol * 1e4 || Math.abs(pc) > S.flat) continue;
        const Dt = detect(fd.slice(i - 167, i + 1), null, sdv ? sdv.slice(i - 167, i + 1) : null, W);
        if (Dt) sig.push({ i, D: Dt });
      }
      if (!sig.length) return;
      const br = await getRange(`${BF}/fapi/v1/klines?symbol=${u.id}&interval=15m`, 900000, k[sig[0].i].t + HOUR, now);
      const bars = br.map(x => ({ t: +x[0], h: +x[2], l: +x[3], c: +x[4] })).filter(b => b.t + 900000 <= now);
      let free = 0;
      for (const { i, D: Dt } of sig) {
        const et = k[i].t + HOUR; if (et < free) continue;
        const B = S.btcF ? btcAt(et) : null;
        if (B && Dt.abN < btcNeed(Dt.dir, B.d)) continue;      // 沒過 BTC 過濾：不進場，也不擋後面的訊號
        const tr = { bt: 1, sym: u.sym, pid: u.id, dir: Dt.dir, abN: Dt.abN, et, entry: k[i].c, recs: [], fav: 0, adv: 0, end: 0, step: 900000, btcD: B ? B.d : undefined };
        const seg = bars.filter(b => b.t >= et && b.t - et < TRACK_MAX);
        extend(tr, seg); hourClose(tr, tr, seg, 900000);
        delete tr.fav; delete tr.adv;
        trades.push(tr);
        const E = evalTrade(tr); free = E.open ? Infinity : E.exitAt;
      }
    };
    const worker = async () => {
      while (idx < list.length) {
        const u = list[idx++];
        try { await Promise.race([one(u), new Promise((_, no) => setTimeout(() => no(new Error('timeout')), 240000))]); } catch (e) {}
        done++; REP.msg = `歷史回測中：${done}／${list.length} 個幣，已找到 ${trades.length} 筆訊號…（大約 5～10 分鐘）`;
      }
    };
    await Promise.all(Array.from({ length: 4 }, worker));
    const out = [];
    for (let p = 0; p < periods; p++) {
      const start = t0 + p * D, end = start + D;
      out.push({ id: end, start, end, hist: true, cfg: { ...ST.eq, ...ST.trade, btc: ST.set.btcF ? { mode: ST.set.btcMode, w: ST.set.btcWith, a: ST.set.btcAgainst } : null, cap, btN: ST.rep.btN, noOI: end < now - 30 * 24 * HOUR }, bt: simReport(trades, start, end, cap), live: null });
    }
    ST.reports = ST.reports.filter(r => !r.hist).concat(out).sort((a, b) => b.end - a.end).slice(0, 80);
    if (!live.length) ST.rep.next = anchor + D;                       // 下一次正式結算接在歷史的後面
    RV++; dirty = true; REP.msg = '';
    log('歷史結算完成', periods, '期', trades.length, '筆');
  } catch (e) { REP.msg = '歷史結算失敗：' + e.message; log(REP.msg); }
  REP.busy = false;
}
// 每分鐘檢查一次；第一次啟動時馬上結算一期（回測剛好就是最近 14 天），之後每 14 天一次
setInterval(() => { if (!SP_ONLY && !REP.busy && Date.now() >= (ST.rep.next || 0)) settle(false); }, 60000);   // 🗡 特級專用版：不跑 CVD 雙週結算

/* ---------------- 多帳號：每個登入帳號各自的 Bitunix API、自動交易、實盤紀錄、Discord ----------------
   ST.accts[uid] = { bx, lt, ltTrades, notify }（會存檔）；X = 帳號執行中的暫存（持倉、帳戶資金、下單鎖、版本號）
   新註冊的帳號一開始全部是空的；訊號、回測、掃描條件、浮盈／鎖利規則大家共用 */
const RT = new Map();
const OWNER_UID = '852639358';
const VER = '2026-12-31a';                         // 內建的擁有者帳號：永遠是管理員，不能被降級或刪除（密碼不寫在程式裡，repo 是公開的）
function ownerUid() {                                  // 擁有者＝這台伺服器的主人（AWS 提醒、用管理金鑰登入都算他的）；轉讓後存在 ST.owner
  if (ST.owner && ST.users.some(u => u.uid === ST.owner)) return ST.owner;
  if (ST.users.some(u => u.uid === OWNER_UID)) return OWNER_UID;
  if (ST.owner && ST.users.some(u => u.uid === ST.owner)) return ST.owner;
  const a = ST.users.find(u => u.role === 'admin'); return a ? a.uid : '__owner';
}
/* ⏸ 暫停原因：程式裡每個「X.LT.pause = …」都會經過這裡——存進檔案（重開不會不見）、留最近 30 筆紀錄、自動暫停時通知擁有者
   （「伺服器重新啟動，約 1 分鐘後自動恢復」只是暫時狀態，不記錄也不通知） */
const PZ_SELF = /你按了|擁有者|伺服器重新啟動|收回資金|一鍵平倉時選擇暫停|刪除了 Bitunix|換了 Bitunix/;
function pzHook(X) {
  const A = () => ST.accts[X.uid]; let cur = null;
  { const a = A(); if (a && a.pz && a.pz.why) cur = { t: a.pz.t, why: a.pz.why }; }
  Object.defineProperty(X.LT, 'pause', { enumerable: true, configurable: true, get: () => cur, set: v => {
    cur = v || null; const a = A(); if (!a) return;
    if (v && /伺服器重新啟動/.test(v.why || '')) return;
    if (v && v.why) {
      a.pz = { t: v.t || Date.now(), why: v.why }; (a.pzLog = a.pzLog || []).unshift({ t: a.pz.t, why: v.why, on: false }); if (a.pzLog.length > 30) a.pzLog.length = 30;
      if (!PZ_SELF.test(v.why) && !X.uid.endsWith('~sim') && X.uid !== ownerUid()) dcX(ctx(ownerUid()), `⏸ **用戶 ${mdEsc(X.uid)} 的交易自動暫停**：${v.why}
-# 可以到「☰ 選單 → 帳號管理」看原因、幫他重新開始`);
    } else if (a.pz) { a.pz = null; (a.pzLog = a.pzLog || []).unshift({ t: Date.now(), why: '已恢復／重新開始', on: true }); if (a.pzLog.length > 30) a.pzLog.length = 30; }
    dirty = true;
  } });
}
/* 📧 特級交易暫停超過 2 小時：寄信問用戶要不要重新開始（每次暫停只寄一次）
   信裡兩個按鈕 → 打開網站的確認頁，要再按一次才會真的動作（信箱會自動預先打開連結做安全檢查，所以不能點連結就直接開始）
   要 → 照「開始特級交易」的檢查開始，Discord 通知擁有者和用戶；不要 → 告訴他之後要自己手動打開 */
const FOUNDER_MAIL = process.env.FOUNDER_MAIL || 'moocow0216@gmail.com';
const RS_WAIT = 2 * HOUR, RS_EXP = 24 * HOUR;
const rsNo = () => `之後需要的話必須手動打開，系統不會自動開啟。\n有問題可詢問 QEVRAX 創辦人 Email：${FOUNDER_MAIL}`;
function rsTick() {
  if (!mailOn()) return; const now = Date.now(), eco = ecoBlockInfo(now);   // eco＝現在在不在數據公布前的不開單時段
  for (const usr of ST.users) {
    const uid = usr.uid, A = ST.accts[uid]; if (!A || uid === ownerUid() || !A.lt) continue;
    if (A.lt.sp) { if (A.stopAt || A.stopEco || A.rsMail) { A.stopAt = 0; A.stopEco = 0; A.rsMail = 0; dirty = true; } continue; }   // 正在跑特級交易：清掉計時，不提醒
    if (A.lt.spDayAuto) continue;                       // 🛑 單日虧損上限暫停：隔天會自動重新開始，不寄信問
    if (!A.stopAt) { A.stopAt = (A.pz && A.pz.t) || now; A.stopEco = 0; dirty = true; }   // 剛發現停著（暫停或從沒開始）：開始數 2 小時，有暫停事件就從暫停時間算起
    if (eco) { if ((A.stopEco || 0) < eco.until) { A.stopEco = eco.until; dirty = true; } continue; }   // 📅 數據時段：這段時間不算進 2 小時，也不寄；記住時段結束時間，之後要再過 2 小時
    const due = Math.max(A.stopAt, A.stopEco || 0) + RS_WAIT;   // 例：17:00–20:00 有數據 → 20:00 恢復開單後再數 2 小時 → 22:00 才寄
    if (now < due || A.rsMail === A.stopAt || !(usr.bind && usr.bind.email)) continue;
    const X = ctx(uid); if (spStartErr(X)) continue;    // 還沒設定好、沒權限、方案到期（按了也開不起來）：不寄，交給「設定提醒」那邊
    const tok = crypto.randomBytes(24).toString('hex'), paused = !!(A.pz && A.pz.t), sinceT = A.stopAt, hrs = Math.floor((now - sinceT) / HOUR);
    A.rsTok = { h: sha(tok), exp: now + RS_EXP, pz: sinceT }; A.rsMail = A.stopAt; dirty = true;
    const yes = `${SITE}?rs=${tok}&a=yes`, no = `${SITE}?rs=${tok}&a=no`;
    const btn = (href, bg, fg, t) => `<a href="${href}" style="display:inline-block;padding:12px 26px;margin:6px 8px 6px 0;border-radius:10px;background:${bg};color:${fg};font-weight:700;text-decoration:none;font-size:16px">${t}</a>`;
    const why = paused ? String(A.pz.why).replace(/[<>&]/g, '') : '', when = tw(sinceT);
    const lead = paused ? `帳號 ${uid} 的特級交易從 ${when} 暫停到現在（約 ${hrs} 小時）${why ? '，原因：' + why : ''}` : `帳號 ${uid} 已經設定好，但特級交易一直沒有開始（約 ${hrs} 小時）`;
    sendMail(usr.bind.email, paused ? 'QEVRAX：你的特級交易已經暫停超過 2 小時' : 'QEVRAX：你的特級交易還沒開始',
      `你好，\n\n${lead}。\n\n要開始嗎？\n\n要：${yes}\n不要：${no}\n\n打開連結後會有確認頁面，要再按一次才會真的動作。連結 24 小時內有效、只能用一次。\n\nQEVRAX`,
      `<div style="font-family:-apple-system,'PingFang TC','Microsoft JhengHei',sans-serif;max-width:520px;margin:0 auto;padding:24px;background:#12110e;color:#ece6d6;border-radius:14px">
        <h2 style="margin:0 0 12px;color:#f1d77a">${paused ? 'QEVRAX 特級交易已暫停' : 'QEVRAX 特級交易還沒開始'}</h2>
        <p style="line-height:1.7;margin:0 0 ${why ? '6' : '16'}px">${lead}。</p>
        ${why ? `<p style="line-height:1.7;margin:0 0 16px;color:#b8b2a2">原因：${why}</p>` : ''}
        <p style="font-size:17px;font-weight:700;margin:0 0 8px">要開始嗎？</p>
        ${btn(yes, '#22c55e', '#06140a', '要，開始')}${btn(no, '#3a352c', '#ece6d6', '不要')}
        <p style="line-height:1.6;margin:16px 0 0;font-size:13px;color:#8f8a7d">按下去會打開確認頁面，要再按一次才會真的動作。連結 24 小時內有效、只能用一次。</p></div>`)
      .then(() => { log('寄出停著提醒', uid); (A.pzLog = A.pzLog || []).unshift({ t: Date.now(), why: paused ? '已寄信問要不要重新開始' : '已寄信問要不要開始', on: false }); A.pzLog.length = Math.min(A.pzLog.length, 30); })
      .catch(e => { log('停著提醒寄信失敗', uid, e.message); A.rsMail = 0; });
  }
}
setInterval(() => { try { rsTick(); } catch (e) { log('暫停提醒失敗', e.message); } }, 5 * 60000);
/* 🛑→▶️ 因為「特級交易超過單日虧損上限」暫停的：不寄信問，等隔天 00:00（台北時間）單日虧損歸零後自動重新開始
   （不能當天馬上開：單日上限一天只觸發一次，當天重開等於當天沒有上限保護）
   這段時間用戶自己開了、或之後因為別的原因暫停 → 取消自動開始；開始前的檢查沒過 → 不開，改回原本寄信問的流程 */
function spDayResumeTick() {
  const today = new Date(Date.now() + TZ).toISOString().slice(0, 10);
  for (const X of allX()) {
    const A = X.A, L = A && A.lt; if (!L || !L.spDayAuto) continue;
    if (L.sp || !(A.pz && /單日虧損上限/.test(A.pz.why || ''))) { L.spDayAuto = ''; dirty = true; continue; }   // 已經在跑，或現在暫停的原因已經不是單日虧損
    if (L.spDayAuto === today) continue;              // 還是同一天：等到明天
    L.spDayAuto = ''; dirty = true;
    const err = spStartErr(X);
    if (err) { log('單日虧損暫停後沒辦法自動重新開始', X.uid, err); dcX(X, `⚠️ **單日虧損暫停後，特級交易沒辦法自動重新開始**：${mdEsc(err)}\n請到網站處理後手動打開`); continue; }
    L.sp = true; L.spAllOff = false; L.rsSp = false; X.LT.pause = null; touchLT(X);
    if (A.pzLog && A.pzLog[0] && A.pzLog[0].on) A.pzLog[0].why = '單日虧損上限暫停：隔天自動重新開始';
    else { (A.pzLog = A.pzLog || []).unshift({ t: Date.now(), why: '單日虧損上限暫停：隔天自動重新開始', on: true }); A.pzLog.length = Math.min(A.pzLog.length, 30); }
    const EB = ecoBlockInfo(), m = `▶️ **UID：${mdEsc(X.uid)} 的特級交易已自動重新開始**（昨天超過單日虧損上限而暫停，今天單日虧損已歸零）${EB ? `\n📅 現在是數據公布前的停單時段，${tw(EB.until).slice(-11)} 之後才會開始下新單` : ''}`;
    dcX(X, m); if (!X.uid.endsWith('~sim') && X.uid !== ownerUid()) dcX(ctx(ownerUid()), m); log('單日虧損暫停後自動重新開始', X.uid);
  }
}
setInterval(() => { try { spDayResumeTick(); } catch (e) { log('單日虧損自動重新開始失敗', e.message); } }, 60000);
/* 💰 特級交易「當日最多虧幾單」：有特級權限、還沒在新的資金設定按過儲存（沒有 spDayN）→ 開始倒數 3 天（發通知、到期前 1 天再提醒），到期自動設定：
   原本的單日虧損上限不變、分成 5 單 → 每筆保證金＝上限 ÷ 5 ÷ 單筆最大虧損 %（每 0.5U 一格）。保證金只會調小不會調大、最少 1U；
   最少 1U 時單日上限也不要變大（單數往下捨去，最少 1 單）；原本沒有單日上限 → 保證金不變（最少 1U）、直接 5 單。只做一次，之後照用戶自己的設定 */
const SP_AUTO_MS = 3 * 24 * HOUR, SP_AUTO_N = 5;
function spAutoPlan(C) {
  const pct = C.spMaxL == null ? 400 : +C.spMaxL; if (!(pct > 0)) return null;   // 單筆最大虧損設成不限制：算不出每單最多虧
  const k = pct / 100, cur = +C.spMargin || +C.margin || 0.3, L = +C.spDayLoss || 0, r2 = v => Math.round(v * 100) / 100;
  let m, n;
  if (!(L > 0)) { m = Math.max(1, cur); n = SP_AUTO_N; }
  else {
    const m0 = Math.floor(L / SP_AUTO_N / k * 2) / 2;   // 原本的上限分 5 單，每 0.5U 一格往下捨去
    m = Math.max(1, Math.min(cur, m0));
    n = Math.max(1, Math.min(SP_AUTO_N, Math.floor(L / (m * k) + 1e-9)));
  }
  return { m: r2(m), n, day: r2(m * k * n), pct, cur: r2(cur), L: r2(L) };
}
function spAutoTick() {
  const now = Date.now();
  for (const X of allX()) {
    const C = X.A && X.A.lt; if (!C || C.spDayN > 0 || C.spAutoDone || !toolOkUid(X.uid)) continue;
    const P = spAutoPlan(C), how = P ? `每筆保證金 ${P.m}U × ${P.pct}% × ${P.n} 單 ＝ 單日最多虧 ${P.day}U` : '';
    if (!C.spAutoAt0) {                                // 第一次看到：開始倒數
      C.spAutoAt0 = now; touchLT(X);
      dcX(X, `💰 **特級交易的資金設定改版了**：請在 3 天內到「☰ 選單 → 設定 → 💰 資金與交易設定」設定「每筆保證金」和「當日最多虧幾單」並按儲存。\n3 天後還沒設定，系統會自動幫你設定${P ? `：${how}（原本 每筆 ${P.cur}U、單日上限 ${P.L > 0 ? P.L + 'U' : '沒有設定'}）` : ''}`);
      continue;
    }
    if (!C.spAutoRem && now - C.spAutoAt0 >= SP_AUTO_MS - 24 * HOUR) { C.spAutoRem = now; touchLT(X); dcX(X, `⏳ **提醒**：再 1 天，系統會自動幫你設定特級交易的資金${P ? `：${how}` : ''}。想自己設定的話，請到「☰ 選單 → 設定 → 💰 資金與交易設定」按儲存。`); }
    if (now - C.spAutoAt0 < SP_AUTO_MS) continue;
    C.spAutoDone = now;
    if (!P) { touchLT(X); dcX(X, '⚠️ **特級交易的資金沒辦法自動設定**：你的「單筆最大虧損」是不限制，算不出每單最多虧多少。請到「💰 資金與交易設定 → 進階設定」填一個 %（建議 400），再設定當日最多虧幾單。'); log('特級資金自動設定略過（單筆最大虧損不限制）', X.uid); continue; }
    C.spMargin = P.m; C.spDayN = P.n; C.spDayLoss = P.day; touchLT(X);
    dcX(X, `💰 **已自動設定特級交易的資金**（3 天內沒有設定）\n改之前：每筆保證金 ${P.cur}U・單日虧損上限 ${P.L > 0 ? P.L + 'U' : '沒有設定'}\n改之後：${how}\n已經開著的單照原本的金額管理；之後隨時可以到「💰 資金與交易設定」自己改。`);
    log('特級資金自動設定', X.uid, how);
  }
}
setInterval(() => { try { spAutoTick(); } catch (e) { log('特級資金自動設定失敗', e.message); } }, 10 * 60000);
setTimeout(() => { try { spAutoTick(); } catch (e) {} }, 90000);
/* 🧾 註冊滿 3 小時，「資金與交易設定」還沒弄好 → 提醒一次（信箱＋有設 Discord 的話也發），之後不再提醒；只提醒，不會幫他開始
   會被當成「沒設定」的：Bitunix API 金鑰、投入資金（其他欄位一開始就有預設值，會在提醒裡列出來請他確認） */
function setupMissing(uid) {
  const A = ST.accts[uid], L = A && A.lt || {}, m = [];
  if (!(A && A.bx && A.bx.key)) m.push('Bitunix API 金鑰');
  if (!(L.spBudget > 0) || L.spOut) m.push('投入資金');
  if (L.spBudget > 0 && L.spMargin > 0 && L.spMargin * 1.2 > L.spBudget) m.push('每筆保證金（比投入資金還大）');
  return m;
}
function setupTick() {
  const now = Date.now(); if (!ST.setupRmFrom) { ST.setupRmFrom = now; dirty = true; }   // 只提醒這個功能上線之後註冊的帳號（舊帳號不會突然收到）
  for (const usr of ST.users) {
    if (usr.setupRm || usr.uid === ownerUid() || !usr.created || usr.created < ST.setupRmFrom || now - usr.created < 3 * HOUR) continue;
    if (!toolOkUid(usr.uid)) continue;                 // 還在等審核、還不能用特級交易：等開通之後再看
    const miss = setupMissing(usr.uid); usr.setupRm = now; dirty = true;
    if (!miss.length) continue;                        // 都設定好了：不用提醒
    const L = (ST.accts[usr.uid] || {}).lt || {}, hrs = Math.floor((now - usr.created) / HOUR);
    const cur = `每筆保證金 ${L.spMargin ?? L.margin}U、槓桿 ${L.spLev ?? L.lev}x、單日虧損上限 ${(L.spDayLoss ?? L.dayLoss) > 0 ? (L.spDayLoss ?? L.dayLoss) + 'U' : '不限'}、持有 ${Math.round((L.spHold ?? L.hold) / 24 * 10) / 10} 天`;
    const body = `帳號 ${usr.uid} 已經註冊 ${hrs} 小時，「資金與交易設定」還有這些沒設定好：
${miss.map(x => '・' + x).join('\n')}

設定位置：登入網站 →「☰ 選單 → 設定 → 💰 資金與交易設定」。
其他欄位目前是預設值：${cur}，請確認適不適合你。`;
    if (mailOn() && usr.bind && usr.bind.email) sendMail(usr.bind.email, 'QEVRAX：你的交易設定還沒完成', `你好，

${body}

${SITE}

QEVRAX`).then(() => log('寄出設定提醒', usr.uid)).catch(e => log('設定提醒寄信失敗', usr.uid, e.message));
    dcX(ctx(usr.uid), `🧾 **你的交易設定還沒完成**
${body}`);
  }
}
setInterval(() => { try { setupTick(); } catch (e) { log('設定提醒失敗', e.message); } }, 5 * 60000);
/* ---------------- 📅 每月自動結算分析（擁有者自己的單，實盤＋模擬盤一起）----------------
   每個月跨月時，自動把「上一個月」已平倉的特級單做一次統計分析，發 Discord 給擁有者、存進報告（網站可看，含 AI 白話總結）。
   有開關（ST.monthly.on）；結算當天如果擁有者的實盤特級是關閉的，就略過那個月。 */
function mMon() { ST.monthly = ST.monthly || { on: true, lastYM: '', reports: [] }; return ST.monthly; }
const mYM = ts => { const d = new Date(ts + 8 * HOUR); return { y: d.getUTCFullYear(), m: d.getUTCMonth() }; };   // 台北年月（m：0–11）
const mRange = (y, m) => ({ start: Date.UTC(y, m, 1) - 8 * HOUR, end: Date.UTC(m === 11 ? y + 1 : y, (m + 1) % 12, 1) - 8 * HOUR });   // 台北某月的起訖（回 UTC 毫秒）
const mSess = et => { const h = new Date(et).getUTCHours(); return h < 8 ? '亞洲盤' : h < 13 ? '歐洲盤' : '美洲盤'; };
function mClass(t) {   // 跟網站成功率統計同一套：報酬率＝已實現 ÷ 開倉保證金(entry×qty÷槓桿)；>0 成功；0~-10% 且有套保＝撞保本；其餘失敗
  const im0 = t.entry > 0 && (t.qty0 || t.qty) > 0 && t.lev > 0 ? t.entry * (t.qty0 || t.qty) / t.lev : (t.m0 || t.margin || 0);
  const roe = im0 > 0 ? (t.realized || 0) / im0 * 100 : 0;
  if (roe > 0) return 'win';
  return (roe >= -10 && (t.pLk > 0 || t.reason === 'lock')) ? 'be' : 'fail';
}
function mStat(arr) { let win = 0, fail = 0, be = 0, net = 0, gw = 0, gl = 0; for (const t of arr) { const p = ltNet(t); net += p; const c = mClass(t); if (c === 'win') { win++; gw += p; } else if (c === 'be') be++; else { fail++; gl += -p; } } const n = arr.length, dec = win + fail; return { n, win, fail, be, loss: fail, dec, wr: dec ? +(win / dec * 100).toFixed(1) : 0, sl: dec ? +(fail / dec * 100).toFixed(1) : 0, net: +net.toFixed(2), avg: n ? +(net / n).toFixed(2) : 0, pf: gl > 0 ? +(gw / gl).toFixed(2) : (gw > 0 ? 99 : 0) }; }
function mGroup(arr, fn) { const m = new Map(); for (const t of arr) { const k = fn(t); if (k == null || k === '') continue; if (!m.has(k)) m.set(k, []); m.get(k).push(t); } return [...m.entries()].map(([k, a]) => Object.assign({ key: k }, mStat(a))); }
function mSectionText(label, all) {
  if (!all.length) return `── ${label} ──\n這個月沒有已平倉的單。`;
  const ov = mStat(all), symOf = t => (t.sym || '').replace(/USDT$/, ''), dirOf = t => t.dir > 0 ? '做多' : '做空';
  const L = [`── ${label} ──`, `總覽：${ov.n} 筆・勝率 ${ov.wr}%（不含保本）・止損率 ${ov.sl}%・🛡撞保本 ${ov.be} 筆・淨 ${ov.net >= 0 ? '+' : ''}${ov.net}U・平均每筆 ${ov.avg >= 0 ? '+' : ''}${ov.avg}U・獲利因子 ${ov.pf}`];
  const ss = ['亞洲盤', '歐洲盤', '美洲盤'].map(s => { const a = all.filter(t => mSess(t.et) === s); if (!a.length) return null; const x = mStat(a); return `${s} ${x.wr}%（${a.length}筆・淨${x.net >= 0 ? '+' : ''}${x.net}U）`; }).filter(Boolean);
  if (ss.length) L.push('三大盤勝率：' + ss.join('・'));
  const dims = [['幣種', symOf], ['方向', dirOf], ['型態', t => t.ttype === 'ob' ? 'OB' : t.ttype === 'fvg' ? 'FVG' : ''], ['時段', t => mSess(t.et)], ['幣×方向', t => symOf(t) + '・' + (t.dir > 0 ? '多' : '空')], ['幣×時段', t => symOf(t) + '・' + mSess(t.et)], ['方向×時段', t => (t.dir > 0 ? '多' : '空') + '・' + mSess(t.et)]];
  let flags = []; for (const [dim, fn] of dims) for (const g of mGroup(all, fn)) if (g.n >= 4 && g.sl >= 60) flags.push(g);
  flags.sort((a, b) => b.sl - a.sl || a.net - b.net); flags = flags.slice(0, 5);
  if (flags.length) L.push('🚩 最容易止損：' + flags.map(f => `${f.key}（止損${f.sl}%・${f.n}筆）`).join('、'));
  const syms = mGroup(all, symOf).sort((a, b) => a.net - b.net);
  if (syms.length) { const w = syms[0], b = syms[syms.length - 1]; L.push(`最差幣：${w.key} 淨${w.net}U（勝率${w.wr}%）・最好幣：${b.key} 淨${b.net >= 0 ? '+' : ''}${b.net}U（勝率${b.wr}%）`); }
  const dir = mGroup(all, dirOf).sort((a, b) => a.net - b.net).map(g => `${g.key} ${g.wr}%（淨${g.net >= 0 ? '+' : ''}${g.net}U）`);
  if (dir.length) L.push('方向：' + dir.join('・'));
  const ty = mGroup(all, t => t.ttype === 'ob' ? 'OB 回踩' : t.ttype === 'fvg' ? 'FVG 回踩' : '').sort((a, b) => a.net - b.net).map(g => `${g.key} ${g.wr}%`);
  if (ty.length) L.push('型態：' + ty.join('・'));
  const tf = mGroup(all, t => t.tpair === 'h4' ? 'H4' : t.tpair === 'h1' ? 'H1' : '').sort((a, b) => a.net - b.net).map(g => `${g.key} ${g.wr}%`);
  if (tf.length) L.push('週期：' + tf.join('・'));
  const RMAP = { sl: '止損', fail: '止損', tp: '止盈', win: '止盈', lock: '套保', hold: '到期', timeout: '到期', htf: '18D 吞噬出場', flip: '反手', exchange: '交易所/App', liq: '強平', manual: '手動', all: '一鍵平倉' }, RORD = ['止損', '套保', '止盈', '18D 吞噬出場', '到期', '反手', '交易所/App', '強平', '手動', '一鍵平倉'];
  const rg = mGroup(all, t => RMAP[t.reason] || '其他').sort((a, b) => { const ia = RORD.indexOf(a.key), ib = RORD.indexOf(b.key); return (ia < 0 ? 99 : ia) - (ib < 0 ? 99 : ib); });
  if (rg.length) L.push('出場原因（套保排第二）：' + rg.map(g => `${g.key} ${g.n}筆`).join('・'));
  const wins = all.filter(t => ltNet(t) >= 0), losses = all.filter(t => ltNet(t) < 0);
  const aW = wins.length ? wins.reduce((a, t) => a + ltNet(t), 0) / wins.length : 0, aL = losses.length ? Math.abs(losses.reduce((a, t) => a + ltNet(t), 0) / losses.length) : 0, rr = aL > 0 ? +(aW / aL).toFixed(2) : (aW > 0 ? 99 : 0);
  const seq = all.slice().sort((a, b) => (a.exitAt || a.et) - (b.exitAt || b.et)); let e2 = 0, pk = 0, md = 0, cl = 0, ml = 0; for (const t of seq) { const p = ltNet(t); e2 += p; if (e2 > pk) pk = e2; if (pk - e2 > md) md = pk - e2; if (p < 0) { cl++; if (cl > ml) ml = cl; } else cl = 0; }
  L.push(`盈虧比 ${rr}（平均賺 ${aW.toFixed(2)}U／賠 ${aL.toFixed(2)}U）・最大連續止損 ${ml} 筆・最大回撤 -${md.toFixed(2)}U`);
  const H2 = 3600000, fh = all.filter(t => t.flowMs > 0);
  if (fh.length >= 4) { const fb = [['<30分', t => t.flowMs < 30 * 60000], ['30分–2時', t => t.flowMs >= 30 * 60000 && t.flowMs < 2 * H2], ['2–8時', t => t.flowMs >= 2 * H2 && t.flowMs < 8 * H2], ['8時以上', t => t.flowMs >= 8 * H2]].map(([nm, f]) => { const a = fh.filter(f); return a.length ? `${nm} ${mStat(a).wr}%（${a.length}筆）` : null; }).filter(Boolean); if (fb.length) L.push('流程時間(第一步→進場)勝率：' + fb.join('・')); }
  const bh = all.filter(t => typeof t.btcUp === 'number');
  if (bh.length >= 4) { const bg = mGroup(bh, t => t.btcUp === 0 ? 'BTC盤整' : (t.dir === t.btcUp ? '順勢' : '逆勢')).sort((a, b) => a.net - b.net); if (bg.length) L.push('大盤順逆勢：' + bg.map(g => `${g.key} ${g.wr}%（${g.n}筆）`).join('・')); }
  return L.join('\n');
}
function mPick(A, start, end) { return A && A.ltTrades ? A.ltTrades.filter(t => t.status === 'closed' && t.exitAt && t.exitAt >= start && t.exitAt < end && (!SP_ONLY || t.src === 'tool')) : []; }
async function monthlyRun(y, m, manual) {
  const { start, end } = mRange(y, m), own = ownerUid();
  const live = mPick(ST.accts[own], start, end), sim = mPick(ST.accts[own + '~sim'], start, end);
  const label = `${y}年${m + 1}月`, ymKey = `${y}-${String(m + 1).padStart(2, '0')}`;
  const text = `📅 ${label} 月結分析${manual ? '（到目前為止）' : ''}\n\n${mSectionText('實盤', live)}\n\n${mSectionText('模擬盤', sim)}`;
  let ai = '';
  if (AI_KEY && (live.length || sim.length)) { try { ai = await aiSummary(`這是 ${label} 的月結分析（實盤＋模擬盤）。\n\n${text}`); } catch (e) { ai = 'AI 總結失敗：' + e.message; } }
  const M = mMon(); M.reports = (M.reports || []).filter(r => r.ym !== ymKey); M.reports.unshift({ ym: ymKey, label, at: Date.now(), manual: !!manual, live: mStat(live), sim: mStat(sim), text, ai }); M.reports = M.reports.slice(0, 12); dirty = true;
  const sumLine = (nm, a, s) => a.length ? `${nm}：${a.length}筆・勝率${s.wr}%・淨${s.net >= 0 ? '+' : ''}${s.net}U` : `${nm}：這個月沒有單`;
  dcX(ctx(own), `📅 **${label} 月結分析**${manual ? '（手動產生・到目前為止）' : ''}\n${sumLine('實盤', live, mStat(live))}\n${sumLine('模擬盤', sim, mStat(sim))}\n-# 完整分析（容易止損的組合、三大盤勝率${AI_KEY ? '＋AI 白話總結' : ''}）請到「☰ 選單 → 📊 歷史單分析」看`);
  log('月結分析', label, `實盤 ${live.length} 筆、模擬 ${sim.length} 筆`, manual ? '(手動)' : '');
  return M.reports[0];
}
function monthlyTick() {
  const M = mMon(); if (!M.on) return;
  const cur = mYM(Date.now()), curYM = `${cur.y}-${String(cur.m + 1).padStart(2, '0')}`;
  if (!M.lastYM) { M.lastYM = curYM; dirty = true; return; }   // 第一次啟動：記住當月，不回頭補跑舊月份
  if (M.lastYM === curYM) return;                              // 還沒跨月
  const [ly, lm] = M.lastYM.split('-').map(Number), own = ownerUid();
  const liveOn = !!(ST.accts[own] && ST.accts[own].lt && ST.accts[own].lt.sp);
  M.lastYM = curYM; dirty = true;                             // 不管有沒有跑，都往前記一個月，避免重複
  if (!liveOn) { log('月結略過：結算當天實盤是關閉的', `${ly}-${lm}`); return; }   // 🔌 實盤關閉就不結算這個月
  monthlyRun(ly, lm - 1, false).catch(e => log('月結分析失敗', e.message));
}
setInterval(() => { try { monthlyTick(); } catch (e) { log('月結檢查失敗', e.message); } }, 10 * 60000);   // 每 10 分鐘檢查一次是否跨月
/* ---------------- 📈 用戶盈利狀態（擁有者＋管理員看）：每個用戶以「開始特級交易那天」為起點，一個月一期；盈虧、手續費、勝率、暫停／重啟紀錄 ---------------- */
function usAddMonth(ts, k) {                            // 台北牆鐘往後 k 個月、保持同一天（月底不足就取當月最後一天）
  const d = new Date(ts + 8 * HOUR); let Y = d.getUTCFullYear(), M = d.getUTCMonth() + k, D = d.getUTCDate();
  Y += Math.floor(M / 12); M = ((M % 12) + 12) % 12;
  const dim = new Date(Date.UTC(Y, M + 1, 0)).getUTCDate(); if (D > dim) D = dim;
  return Date.UTC(Y, M, D, d.getUTCHours(), d.getUTCMinutes(), d.getUTCSeconds()) - 8 * HOUR;
}
const usDate = ts => { const d = new Date(ts + 8 * HOUR); return `${d.getUTCFullYear()}/${String(d.getUTCMonth() + 1).padStart(2, '0')}/${String(d.getUTCDate()).padStart(2, '0')}`; };
function usOne(uid) {
  const usr = ST.users.find(x => x.uid === uid), A = ST.accts[uid]; if (!usr || !A) return null;
  const L = A.lt || {}, now = Date.now();
  const trades = (A.ltTrades || []).filter(t => t.status === 'closed' && t.exitAt && (!SP_ONLY || t.src === 'tool'));
  const firstEt = trades.reduce((m, t) => Math.min(m, t.et || Infinity), Infinity);
  const anchor = L.spStartAt > 0 ? L.spStartAt : (isFinite(firstEt) ? firstEt : 0);
  const pzl = A.pzLog || [], months = [];
  if (anchor > 0) for (let i = 0; i < 600; i++) {
    const s = usAddMonth(anchor, i); if (s >= now) break;
    const e = usAddMonth(anchor, i + 1), arr = trades.filter(t => t.exitAt >= s && t.exitAt < e);
    const st = mStat(arr); let gross = 0, fee = 0, fund = 0;
    for (const t of arr) { gross += t.realized || 0; fee += Math.abs(t.fee || 0); fund += t.funding || 0; }
    const pauses = [];
    for (let k = pzl.length - 1; k >= 0; k--) { const ev = pzl[k]; if (ev.on || !(ev.t >= s && ev.t < e)) continue;   // on:false ＝暫停事件
      let reAt = 0; for (let j = k - 1; j >= 0; j--) if (pzl[j].on && pzl[j].t >= ev.t) { reAt = pzl[j].t; break; }   // 之後第一筆 on:true ＝重啟
      pauses.push({ at: ev.t, why: ev.why, reAt }); }
    if (A.pz && A.pz.t >= s && A.pz.t < e && !pauses.some(p => p.at === A.pz.t)) pauses.push({ at: A.pz.t, why: A.pz.why, reAt: 0 });   // 目前還暫停著
    months.push({ i: i + 1, from: usDate(s), to: usDate(e - DAYMS), n: st.n, wr: st.wr, sl: st.sl, be: st.be,
      gross: +gross.toFixed(2), fee: +fee.toFixed(2), fund: +fund.toFixed(2), net: st.net, pauses });
  }
  months.reverse();   // 最新的月份排前面
  const tN = months.reduce((a, m) => a + m.n, 0), tNet = months.reduce((a, m) => a + m.net, 0), tFee = months.reduce((a, m) => a + m.fee, 0), tGross = months.reduce((a, m) => a + m.gross, 0);
  const tWin = trades.filter(t => mClass(t) === 'win').length, tDec = trades.filter(t => mClass(t) !== 'be').length;
  const via = refVia(usr);
  return { uid, role: usr.role, owner: uid === ownerUid(), anchor, running: !!L.sp, api: !!(A.bx && A.bx.key),
    via: via ? via.name : '', viaUid: via && via.uid || '', pz: A.pz ? { t: A.pz.t, why: A.pz.why } : null, months,
    tot: { n: tN, net: +tNet.toFixed(2), fee: +tFee.toFixed(2), gross: +tGross.toFixed(2), wr: tDec ? +(tWin / tDec * 100).toFixed(1) : 0 } };
}
function usReport() {
  const own = ownerUid(), out = [];
  for (const usr of ST.users) { try { const r = usOne(usr.uid); if (r) out.push(r); } catch (e) { log('用戶盈利狀態計算失敗', usr.uid, e.message); } }
  out.sort((a, b) => (b.uid === own ? 1 : 0) - (a.uid === own ? 1 : 0) || b.tot.net - a.tot.net);
  return out;
}
function rsFind(tok) {                                 // 用信裡的憑證找到帳號
  const h = sha(String(tok || '')); if (!/^[0-9a-f]{48}$/.test(String(tok || ''))) return null;
  for (const usr of ST.users) { const A = ST.accts[usr.uid]; if (A && A.rsTok && A.rsTok.h === h) return { usr, A }; }
  return null;
}
function spStartErr(X) {                               // 開始特級交易前的檢查（用戶自己按、擁有者在後台幫他按，都用同一套）
  const C = X.A.lt;
  if (!toolOkUid(X.uid)) return '這個帳號還沒解鎖特級咒具（沒有權限、方案到期或試用結束）';
  if (!hasKey(X)) return '這個帳號還沒設定 Bitunix API 金鑰';
  if (!(C.spBudget > 0) || C.spOut) return C.spOut ? '特級交易的資金已經全部收回，要先重新填投入資金' : '還沒填特級交易的投入資金';
  const ov = ltOver(X); if (ov) return `資金分配超過：${ov}`;
  const B = ltSpEq(X); if (B.eq <= 0) return `特級交易的目前資金是 ${B.eq.toFixed(2)}U（投入 ${C.spBudget}U），開始了也會馬上暫停，要先重新填投入資金`;
  return '';
}
function ctx(uid) {
  uid = String(uid || ownerUid());
  if (!ST.accts[uid]) {
    if (uid.endsWith('~sim')) {                          // 🧪 第一次開模擬盤：交易設定照抄實盤（投入資金、開關、統計不抄），資金從 0 開始
      const B = (ST.accts[uid.slice(0, -4)] || {}).lt || {}, keep = ['margin', 'lev', 'mode', 'maxOpen', 'dayLoss', 'tp', 'sl', 'step', 'hold', 'btcF', 'spLev', 'spMargin', 'spDayLoss', 'spTp', 'spStep', 'spSl', 'spHold'];
      const lt = { ...DEF_LT }; for (const k of keep) if (B[k] != null) lt[k] = B[k];
      ST.accts[uid] = { bx: { ...DEF_BX, sim: true, key: 'sim', secret: 'sim', bal: 0, pos: [], hist: [], ord: [], lev: {} }, lt, ltTrades: [], notify: { ...DEF_NOTIFY } };
    } else ST.accts[uid] = { bx: { ...DEF_BX }, lt: { ...DEF_LT }, ltTrades: [], notify: { ...DEF_NOTIFY } };
    dirty = true;
  }
  { const L = ST.accts[uid].lt; for (const [k, f] of [['spLev', 'lev'], ['spMargin', 'margin'], ['spDayLoss', 'dayLoss'], ['spTp', 'tp'], ['spStep', 'step'], ['spSl', 'sl'], ['spHold', 'hold']]) if (L[k] == null) L[k] = L[f]; }
  let X = RT.get(uid);
  if (!X) { X = { uid, BX: { pos: [], acct: null, at: 0, err: '', seeded: false, warned: {} }, LT: { lev: {}, busy: new Set(), msg: '', dayHit: '', dayPnl: 0 }, v: Date.now(), polling: false, managing: false }; RT.set(uid, X); pzHook(X); }
  X.A = ST.accts[uid]; X.sim = uid.endsWith('~sim'); X.base = X.sim ? uid.slice(0, -4) : uid;
  if (X.sim && ST.accts[X.base]) X.A.notify = ST.accts[X.base].notify;   // 模擬盤用本人的 Discord 設定（通知前面會加「模擬盤」）
  return X;
}
const allX = () => Object.keys(ST.accts).map(ctx);
{ if (!ST.owner && ST.users.some(u => u.uid === OWNER_UID)) ST.owner = OWNER_UID; const o = ST.users.find(u => u.uid === ownerUid()); if (o) o.role = 'admin'; }
srxInit();   // 🔮 仙人指路初始化
goldInit();  // 🥇 黃金策略初始化
/* 🥇 黃金策略：只看幣安 XAUUSDT，30m 找結構＋5m 進場，只發訊號＋做勝率統計（不自動下單）。擁有者專用、鎖密碼
   支撐壓力＝30m 收盤的 ZigZag 轉折（突破就消失）；1號K 實體收破 S/R＋2號K 同方向收（跌破後續跌、突破後續漲） → 進場框；
   框＝1號K開盤↔2號K極值，止損＝框外緣，盈虧比 1.5；2號K 之後任一根碰框 → 5m 用「結構轉換(收盤)」或「實體吞沒」觸發。 */
const GOLD = { px: 0, pxAt: 0, k30: [], k5: [], levels: [], lastErr: '', lastPoll: 0, dataOk: false, last30: 0, last5: 0, lastK: 0, pages: 0, histDone: false, histErr: 0, filled: false, busy: false, unlock: {} };
function goldInit() {
  if (!ST.gold) ST.gold = { on: true, pct: 1.5, swingL: 2, rr: 1.5, setups: [], trades: [] };
  const g = ST.gold;
  if (g.pct == null) g.pct = 1.5; if (g.swingL == null) g.swingL = 2; if (g.rr == null) g.rr = 1.5;
  if (!Array.isArray(g.setups)) g.setups = []; if (!Array.isArray(g.trades)) g.trades = [];
  return g;
}
// ---- 純邏輯（跟 gold_core 單元測試過的完全一樣） ----
function gldZigzag(cl, pct) {
  const n = cl.length, piv = []; if (n < 2) return piv; const th = pct / 100;
  let dir = 0, hiPx = cl[0], hiIdx = 0, loPx = cl[0], loIdx = 0;
  for (let i = 1; i < n; i++) {
    const c = cl[i]; if (c > hiPx) { hiPx = c; hiIdx = i; } if (c < loPx) { loPx = c; loIdx = i; }
    if (dir >= 0 && c <= hiPx * (1 - th)) { piv.push({ idx: hiIdx, price: hiPx, kind: 'H' }); dir = -1; hiPx = c; hiIdx = i; loPx = c; loIdx = i; }
    else if (dir <= 0 && c >= loPx * (1 + th)) { piv.push({ idx: loIdx, price: loPx, kind: 'L' }); dir = 1; hiPx = c; hiIdx = i; loPx = c; loIdx = i; }
  }
  return piv.filter(p => p.idx > 0);
}
function gldLevels(k30, pct) { return gldZigzag(k30.map(x => x.c), pct).map(p => ({ price: p.price, side: p.kind === 'H' ? 'res' : 'sup', idx: p.idx, t: k30[p.idx] ? k30[p.idx].t : 0 })); }
function gldActiveLevels(k30, pct) { return gldLevels(k30, pct).filter(L => { for (let i = L.idx + 1; i < k30.length; i++) { if (L.side === 'res' ? k30[i].c > L.price : k30[i].c < L.price) return false; } return true; }); }
function gldEngulf(prev, cur, dir) {
  const pT = Math.max(prev.o, prev.c), pB = Math.min(prev.o, prev.c), cT = Math.max(cur.o, cur.c), cB = Math.min(cur.o, cur.c);
  const covers = cT >= pT && cB <= pB && (cT - cB) > 0;
  return dir === 'short' ? (cur.c < cur.o && covers) : (cur.c > cur.o && covers);
}
function gldLastSwing(k5, L, kind) {
  for (let i = k5.length - 1 - L; i >= L; i--) {
    let ok = true; for (let j = 1; j <= L && ok; j++) { if (kind === 'H') { if (!(k5[i].h >= k5[i - j].h && k5[i].h >= k5[i + j].h)) ok = false; } else { if (!(k5[i].l <= k5[i - j].l && k5[i].l <= k5[i + j].l)) ok = false; } }
    if (ok) return { idx: i, price: kind === 'H' ? k5[i].h : k5[i].l };
  }
  return null;
}
function gldStruct(k5, dir, L) {
  if (k5.length < L * 2 + 2) return false; const last = k5[k5.length - 1];
  if (dir === 'short') { const s = gldLastSwing(k5.slice(0, -1), L, 'L'); return !!s && last.c < s.price; }
  const s = gldLastSwing(k5.slice(0, -1), L, 'H'); return !!s && last.c > s.price;
}
function gldBox(oneK, twoK, dir) { return dir === 'short' ? { top: oneK.o, bot: twoK.h, sl: oneK.o } : { top: twoK.l, bot: oneK.o, sl: oneK.o }; }
function gldTp(entry, sl, dir, rr) { const risk = Math.abs(entry - sl); return dir === 'short' ? entry - rr * risk : entry + rr * risk; }
function gldFindSetup(k30, levels, i2) {
  if (i2 < 1 || i2 >= k30.length) return null; const oneK = k30[i2 - 1], twoK = k30[i2];
  for (const lv of levels) {
    if (lv.side === 'sup') { if (oneK.c < lv.price && oneK.o >= lv.price && twoK.c < twoK.o) { const b = gldBox(oneK, twoK, 'short'); if (b.top > b.bot) return { dir: 'short', level: lv.price, oneT: oneK.t, twoT: twoK.t, ...b }; } }
    else { if (oneK.c > lv.price && oneK.o <= lv.price && twoK.c > twoK.o) { const b = gldBox(oneK, twoK, 'long'); if (b.top > b.bot) return { dir: 'long', level: lv.price, oneT: oneK.t, twoT: twoK.t, ...b }; } }
  }
  return null;
}
// 從頭到尾只掃一次：邊走邊記「還沒被突破」的支撐壓力，資料上萬根也很快（結果跟 gldActiveLevels＋gldFindSetup 一根一根算的一樣）
function gldScan(k, pct) {
  const n = k.length, th = pct / 100, lines = [], boxes = []; let act = [];
  if (n < 2) return { act, lines, boxes };
  let dir = 0, hiPx = k[0].c, hiIdx = 0, loPx = k[0].c, loIdx = 0;
  const pivot = (idx, price, side) => { if (idx > 0) { const L = { price, side, idx, t: k[idx].t, end: 0 }; lines.push(L); act.push(L); } };
  const step = i => {
    const c = k[i].c;
    if (act.some(L => L.side === 'res' ? c > L.price : c < L.price)) act = act.filter(L => { const b = L.side === 'res' ? c > L.price : c < L.price; if (b) L.end = k[i].t; return !b; });
    if (c > hiPx) { hiPx = c; hiIdx = i; } if (c < loPx) { loPx = c; loIdx = i; }
    if (dir >= 0 && c <= hiPx * (1 - th)) { pivot(hiIdx, hiPx, 'res'); dir = -1; hiPx = loPx = c; hiIdx = loIdx = i; }
    else if (dir <= 0 && c >= loPx * (1 + th)) { pivot(loIdx, loPx, 'sup'); dir = 1; hiPx = loPx = c; hiIdx = loIdx = i; }
  };
  for (let i = 2; i < n; i++) {                        // 這時 act＝第 i-2 根收盤時還有效的（1號K 突破之前）
    const su = gldFindSetup(k, act, i); if (su) boxes.push({ ...su, end: 0, i });
    step(i - 1);
  }
  step(n - 1);
  return { act, lines, boxes };
}
// ---- 資料（幣安 XAUUSDT 公開 API） ----
const GLD_SYM = 'XAUUSDT';
async function gldKlines(interval, limit, endTime) {
  const r = await fetch(`https://fapi.binance.com/fapi/v1/klines?symbol=${GLD_SYM}&interval=${interval}&limit=${limit}${endTime ? `&endTime=${endTime}` : ''}`, { signal: AbortSignal.timeout(15000) });
  if (!r.ok) throw new Error(`klines ${interval} HTTP ${r.status}`);
  const j = await r.json(); if (!Array.isArray(j)) throw new Error('klines 格式不對');
  return j.map(k => ({ t: +k[0], o: +k[1], h: +k[2], l: +k[3], c: +k[4] }));
}
const GLD_PAGE = 1500, GLD_PAGES = 40;                  // 歷史一次抓 1500 根（約 31 天），最多往回 40 次（約 3 年）；黃金合約上市以來的全部資料都會抓到
async function gldOlder() {                            // 往回補一頁更早的 30m K 線；每次輪詢只補一頁，不會一口氣打爆幣安的限制
  if (GOLD.histDone || !GOLD.k30.length) return;
  try {
    const first = GOLD.k30[0].t, old = (await gldKlines('30m', GLD_PAGE, first - 1)).filter(k => k.t < first);
    GOLD.k30 = old.concat(GOLD.k30); GOLD.pages++; GOLD.histErr = 0;
    if (old.length < GLD_PAGE || GOLD.pages >= GLD_PAGES) { GOLD.histDone = true; log(`黃金策略：歷史 K 線讀完，共 ${GOLD.k30.length} 根，從 ${new Date(GOLD.k30[0].t).toISOString().slice(0, 10)} 開始`); }
  } catch (e) { if (++GOLD.histErr >= 20) { GOLD.histDone = true; log('黃金策略：更早的歷史讀不到，先用現有的', GOLD.k30.length, '根'); } }
}
function gldMerge(k) {                                 // 最新的 K 線接到歷史後面；中間有缺（例如斷線太久）就整個重抓
  const a = GOLD.k30; if (!k.length) return;
  if (!a.length || k[0].t > a[a.length - 1].t + 1800000) { GOLD.k30 = k; GOLD.pages = 0; GOLD.histDone = false; GOLD.histErr = 0; return; }
  let i = a.length; while (i > 0 && a[i - 1].t >= k[0].t) i--;
  GOLD.k30 = a.slice(0, i).concat(k);
}
async function gldPrice() { const r = await fetch(`https://fapi.binance.com/fapi/v1/ticker/price?symbol=${GLD_SYM}`); if (!r.ok) throw new Error(`price HTTP ${r.status}`); const j = await r.json(); return +j.price; }
const gfmt = n => (Number.isFinite(+n) ? (+n).toFixed(2) : '—');
// ---- 💵 美元強弱（只顯示、只記錄，不會擋訊號） ----
// 力道 z＝最近 4 小時漲跌（跟 4 小時前那一小時的中間價比）÷ 這個貨幣「平常 4 小時會動多少」（最近 120 根 1h）；美元強度 %＝z 換成常態分布的百分位：50%＝沒動、越高美元越強（歐元跌＝美元強，所以反過來算）。
// 美日、歐元的強度都 ≥ 70%＝美元強；都 ≤ 30%＝美元弱；其他都算不明（只有美日動，常常是日圓自己的事，例如日銀干預）。
// 價格：每分鐘用 Yahoo 外匯校正一次，中間每秒用幣安現貨（BTC/JPY ÷ BTC/USDT、EUR/USDT）補即時變動；Yahoo 拿不到就全部用幣安現貨。
const USD = { at: 0, hAt: 0, busy: false, tick: false, err: '', src: '', st: '', jpy: null, eur: null, liveAt: 0, B: null, m: null, h: null };
const USD_H = 3600000, USD_M5 = 300000;
async function usdYahoo(sym, iv, range) {
  const r = await fetch(`https://query1.finance.yahoo.com/v8/finance/chart/${encodeURIComponent(sym)}?interval=${iv}&range=${range}`, { signal: AbortSignal.timeout(12000), headers: { 'User-Agent': 'Mozilla/5.0', Accept: 'application/json' } });
  if (!r.ok) throw new Error(`Yahoo HTTP ${r.status}`);
  const x = (((await r.json()).chart || {}).result || [])[0], c = x && x.indicators.quote[0].close, m = new Map(), M = iv === '1h' ? USD_H : USD_M5; if (!c || !x.timestamp) throw new Error('Yahoo 格式不對');
  x.timestamp.forEach((t, i) => { if (c[i] > 0) m.set(Math.floor(t * 1000 / M) * M, c[i]); });
  const k = [...m].sort((a, b) => a[0] - b[0]); if (k.length < 60) throw new Error('Yahoo K 線不夠');
  return { k, px: +x.meta.regularMarketPrice || k[k.length - 1][1], t: (+x.meta.regularMarketTime || 0) * 1000 };
}
async function usdSpot(iv) {
  const g = async sym => { const r = await fetch(`https://data-api.binance.vision/api/v3/klines?symbol=${sym}&interval=${iv}&limit=400`, { signal: AbortSignal.timeout(12000) }); if (!r.ok) throw new Error(`幣安現貨 HTTP ${r.status}`); return (await r.json()).map(k => [+k[0], +k[4]]); };
  const [bj, bu, e] = await Promise.all([g('BTCJPY'), g('BTCUSDT'), g('EURUSDT')]), m = new Map(bu), j = bj.filter(k => m.has(k[0])).map(k => [k[0], k[1] / m.get(k[0])]), w = k => ({ k, px: k[k.length - 1][1], t: Date.now() });
  return [w(j), w(e)];
}
const usdWeekend = t => { const d = new Date(t), w = d.getUTCDay(), h = d.getUTCHours(); return w === 6 || (w === 5 && h >= 22) || (w === 0 && h < 22); };
async function usdSync() {                             // 每分鐘：拿 5m K 線（算「4 小時前的價格」）和校正價；每 30 分鐘更新一次平常的波動
  if (USD.busy || Date.now() - USD.at < 60000) return; USD.busy = true; USD.at = Date.now();
  try {
    const needH = !USD.h || Date.now() - USD.hAt > 1800000; let b, h, src = 'Yahoo 外匯';
    try { [b, h] = await Promise.all([Promise.all([usdYahoo('JPY=X', '5m', '5d'), usdYahoo('EURUSD=X', '5m', '5d')]), needH ? Promise.all([usdYahoo('JPY=X', '1h', '1mo'), usdYahoo('EURUSD=X', '1h', '1mo')]) : null]); USD.err = ''; }
    catch (e) {
      USD.err = e.message; if (USD.B && USD.src === 'Yahoo 外匯' && Date.now() - USD.okAt < 600000) return;   // Yahoo 偶爾失敗：10 分鐘內先沿用，價格照樣每秒動
      [b, h] = await Promise.all([usdSpot('5m'), needH ? usdSpot('1h') : null]); src = '幣安現貨換算';
    }
    if (h) { USD.h = h.map(x => x.k); USD.hAt = Date.now(); }
    const same = src === USD.src; USD.src = src; USD.okAt = Date.now();
    USD.B = b.map((x, i) => { const o = USD.B && USD.B[i], y = src === '幣安現貨換算' ? 0 : USD.m && Date.now() - USD.liveAt < 15000 ? Math.log(x.px / USD.m[i]) : null;   // Yahoo 和幣安之間的固定價差，慢慢校正才不會跳
      return { ...x, base: y == null ? null : same && o && o.base != null ? o.base * .7 + y * .3 : y }; });
  } catch (e) { USD.err = e.message || String(e); }
  finally { USD.busy = false; }
}
async function usdTick() {                             // 每秒：幣安現貨即時價 → 漲跌、強度
  usdSync(); if (USD.tick) return; USD.tick = true;
  try {
    const r = await fetch('https://data-api.binance.vision/api/v3/ticker/bookTicker?symbols=%5B%22BTCJPY%22,%22BTCUSDT%22,%22EURUSDT%22%5D', { signal: AbortSignal.timeout(4000) }); if (!r.ok) throw new Error('HTTP ' + r.status);
    const m = {}; for (const x of await r.json()) m[x.symbol] = (+x.bidPrice + +x.askPrice) / 2;
    const v = [m.BTCJPY / m.BTCUSDT, m.EURUSDT]; if (!v.every(x => x > 0 && Number.isFinite(x))) throw new Error('報價不對');
    USD.m = USD.m && Date.now() - USD.liveAt < 15000 ? USD.m.map((o, i) => o * Math.pow(v[i] / o, .2)) : v;   // 平滑約 5 秒，分數才不會亂跳
    USD.liveAt = Date.now();
    if (USD.B && USD.liveAt - USD.okAt < 30000) USD.B.forEach((b, i) => { if (b.base == null) b.base = Math.log(b.px / USD.m[i]); });   // 剛開機：校正價先到、即時價後到
  } catch (e) {} finally { USD.tick = false; }
  usdCalc(Date.now());
}
function usdRef(k, now) {                              // 4 小時前的基準價：前後各半小時（3.5～4.5 小時前）的中位數，那一刻剛好急漲急跌也不會影響；資料不夠（剛開盤）就用 4 小時前最後一根
  const T = now - 4 * USD_H, w = []; let last = null;
  for (const x of k) { const t = x[0] + USD_M5; if (t <= T) last = x[1]; if (Math.abs(t - T) <= USD_H / 2) w.push(x[1]); }
  if (w.length < 6) return last;
  w.sort((a, b) => a - b); const i = w.length >> 1; return w.length % 2 ? w[i] : (w[i - 1] + w[i]) / 2;
}
function usdOne(B, h, mid, now, inv) {                 // 一個貨幣：現價、4 小時漲跌 %、力道、美元強度 %
  const live = mid && B.base != null, px = live ? mid * Math.exp(B.base) : B.px, a = h.filter(k => k[0] + USD_H <= now), n = a.length; if (n < 121) return null;
  let s = 0; for (let i = n - 120; i < n; i++) s += Math.log(a[i][1] / a[i - 1][1]) ** 2;
  const ref = usdRef(B.k, now); if (!ref) return null;
  const mv = Math.log(px / ref), sd = Math.sqrt(s / 120), z = sd > 0 ? mv / (sd * 2) : 0;
  return { px, chg: (Math.exp(mv) - 1) * 100, z, s: Math.min(99, Math.max(1, Math.round(usdPct(inv ? -z : z)))), line: h.slice(-47).map(k => +k[1].toPrecision(6)).concat(+px.toPrecision(6)) };
}
function usdPct(z) {                                   // 常態分布百分位（0～100）
  const t = 1 / (1 + .2316419 * Math.abs(z)), p = 1 - .3989422804 * Math.exp(-z * z / 2) * t * (.31938153 + t * (-.356563782 + t * (1.781477937 + t * (-1.821255978 + t * 1.330274429))));
  return 100 * (z >= 0 ? p : 1 - p);
}
const usdState = (j, e) => j >= 70 && e >= 70 ? 'strong' : j <= 30 && e <= 30 ? 'weak' : 'mixed';
function usdCalc(now) {
  if (!USD.B || !USD.h) return;
  if (now - USD.okAt > 2 * USD_H) { USD.st = ''; USD.jpy = USD.eur = null; return; }   // 斷線太久：不拿舊的當現在
  const shut = USD.src === '幣安現貨換算' ? usdWeekend(now) : USD.B.some(b => now - b.t > USD_H + (now - USD.okAt)), fresh = !shut && USD.m && now - USD.liveAt < 15000;
  const [j, e] = USD.B.map((b, i) => usdOne(b, USD.h[i], fresh ? USD.m[i] : 0, shut ? Math.min(b.t, now) : now, i === 1));
  if (!j || !e) { USD.st = ''; return; }
  USD.jpy = j; USD.eur = e; USD.st = shut ? 'shut' : usdState(j.s, e.s); USD.upAt = fresh ? USD.liveAt : USD.okAt;
}
const usdSign = v => (v >= 0 ? '+' : '') + (+v).toFixed(2) + '%';
const usdSide = t => { const s = (t.usd || {}).st; return s === 'strong' ? (t.dir === 'short' ? 'with' : 'against') : s === 'weak' ? (t.dir === 'long' ? 'with' : 'against') : 'none'; };   // 美元強＋做空黃金＝順；美元強＋做多＝逆
const USD_NM = { strong: '美元強', weak: '美元弱', mixed: '方向不明', shut: '外匯休市' };
// ---- 處理 ----
async function goldPoll() {
  const g = goldInit(); if (!g.on || GOLD.busy) return; GOLD.busy = true;
  try {
    GOLD.px = await gldPrice(); GOLD.pxAt = Date.now(); goldTrack(g);   // 每秒用即時價追 TP/SL
    if (Date.now() - GOLD.lastK >= 15000) {                            // K 線每 15 秒抓一次（訊號只在收盤變）
      GOLD.lastK = Date.now();
      const k30 = await gldKlines('30m', 200), k5 = await gldKlines('5m', 200);
      gldMerge(k30); GOLD.k5 = k5; GOLD.dataOk = true;
      const c30 = GOLD.k30.slice(0, -1), c5 = k5.slice(0, -1);              // 幣安最後一根未收，去掉
      const t30 = c30.length ? c30[c30.length - 1].t : 0;
      if (GOLD.histDone && t30 && t30 !== GOLD.last30) { GOLD.last30 = t30; gold30Closed(c30, g); }
      if (GOLD.histDone && !GOLD.filled) await goldFill(c30, g);
      const t5 = c5.length ? c5[c5.length - 1].t : 0;
      if (t5 && t5 !== GOLD.last5) { GOLD.last5 = t5; gold5Closed(c5, g); }
    }
    if (!GOLD.histDone) { await gldOlder(); if (GOLD.histDone) GOLD.lastK = 0; }   // 歷史讀完才開始判斷訊號
    GOLD.lastErr = '';
  } catch (e) { GOLD.lastErr = e.message || String(e); }
  finally { GOLD.busy = false; GOLD.lastPoll = Date.now(); }
}
async function goldFill(c30, g) {                      // 開機後補一次：伺服器沒在跑（或舊版）時形成的進場框，還沒打穿止損、價格也還沒回來碰過的，照樣拿來等進場
  const k5 = await gldKlines('5m', 1000); GOLD.filled = true; if (!k5.length) return;
  for (const b of goldDraw(g, c30).boxes) {
    const from = b.twoT + 1800000;
    if (b.end || from < k5[0].t || g.setups.some(s => s.dir === b.dir && s.twoT === b.twoT) || g.trades.some(t => t.dir === b.dir && t.top === b.top && t.bot === b.bot)) continue;
    if (k5.some(k => k.t >= from && k.l <= b.top && k.h >= b.bot)) continue;   // 已經回框過：進場時機過了，不補
    const s = { id: 'g' + b.twoT.toString(36) + (b.dir === 'short' ? 's' : 'l'), dir: b.dir, level: b.level, top: b.top, bot: b.bot, sl: b.sl, oneT: b.oneT, twoT: b.twoT, at: from, armed: false };
    g.setups.push(s); dirty = true; try { dcX(ctx(ownerUid()), goldSetupMsg(s)); } catch (e) {}
  }
  if (g.setups.length > 20) g.setups = g.setups.slice(-20);
}
function gold30Closed(c30, g) {
  const last = c30.length - 1;
  const su = goldDraw(g, c30).boxes.find(x => x.i === last);   // 用「1號K 突破之前」還有效的全部支撐壓力去比
  if (su && !g.setups.some(s => s.dir === su.dir && s.twoT === su.twoT)) {
    g.setups.push({ id: 'g' + Date.now().toString(36) + Math.floor(Math.random() * 100), dir: su.dir, level: su.level, top: su.top, bot: su.bot, sl: su.sl, oneT: su.oneT, twoT: su.twoT, at: Date.now(), armed: false });
    if (g.setups.length > 20) g.setups = g.setups.slice(-20);
    dirty = true; try { dcX(ctx(ownerUid()), goldSetupMsg(g.setups[g.setups.length - 1])); } catch (e) {}
  }
  const n0 = g.setups.length;                          // 2號K 之後任何一根 30m 收盤打穿止損 → 框失效（伺服器停機期間打穿的，重開後也會清掉）
  g.setups = g.setups.filter(s => { for (let i = last; i >= 0 && c30[i].t > s.twoT; i--) if (s.dir === 'short' ? c30[i].c > s.sl : c30[i].c < s.sl) return false; return true; });
  if (g.setups.length !== n0) dirty = true;
  const bar = c30[last];
  for (const s of g.setups) if (!s.armed && bar.t > s.twoT && bar.l <= s.top && bar.h >= s.bot) { s.armed = true; dirty = true; }
}
function gold5Closed(c5, g) {
  if (c5.length < 5) return; const prev = c5[c5.length - 2], last = c5[c5.length - 1];
  for (const s of g.setups) if (!s.armed && last.t >= s.twoT + 1800000 && last.l <= s.top && last.h >= s.bot) { s.armed = true; dirty = true; }   // 2號K 收盤之後碰到框就算回框（2號K 自己不算）
  for (const s of g.setups.filter(x => x.armed && !x.done)) {
    if (!(last.l <= s.top && last.h >= s.bot)) continue;              // 這根 5m 要碰到框
    const eng = gldEngulf(prev, last, s.dir), str = gldStruct(c5, s.dir, g.swingL);
    if (!eng && !str) continue;
    const entry = last.c, sl = s.sl; if (!(s.dir === 'short' ? entry < sl : entry > sl)) continue;
    const tr = { id: s.id, dir: s.dir, entry, sl, tp: gldTp(entry, sl, s.dir, g.rr), trig: eng ? '吞沒' : '結構轉換', at: Date.now(), status: 'open', level: s.level, top: s.top, bot: s.bot, oneT: s.oneT, twoT: s.twoT, usd: USD.st ? { st: USD.st, jc: +USD.jpy.chg.toFixed(2), js: USD.jpy.s, ec: +USD.eur.chg.toFixed(2), es: USD.eur.s } : null };
    g.trades.unshift(tr); if (g.trades.length > 300) g.trades = g.trades.slice(0, 300);
    s.done = true; dirty = true; try { dcX(ctx(ownerUid()), goldEntryMsg(tr)); } catch (e) {}
  }
  g.setups = g.setups.filter(s => !s.done);
}
function goldTrack(g) {
  const px = GOLD.px; if (!px) return;
  for (const t of g.trades) {
    if (t.status !== 'open') continue; let hit = null;
    if (t.dir === 'short') { if (px >= t.sl) hit = 'loss'; else if (px <= t.tp) hit = 'win'; }
    else { if (px <= t.sl) hit = 'loss'; else if (px >= t.tp) hit = 'win'; }
    if (hit) { t.status = hit; t.exitPx = px; t.exitAt = Date.now(); dirty = true; try { dcX(ctx(ownerUid()), goldCloseMsg(t)); } catch (e) {} }
  }
}
function goldStats(g) {
  const cl = g.trades.filter(t => t.status !== 'open'), win = cl.filter(t => t.status === 'win').length, loss = cl.filter(t => t.status === 'loss').length, n = win + loss;
  const byd = d => { const a = cl.filter(t => t.dir === d), w = a.filter(t => t.status === 'win').length; return { n: a.length, win: w, loss: a.length - w }; };
  return { n, win, loss, wr: n ? Math.round(win / n * 100) : null, R: +(win * g.rr - loss).toFixed(2), open: g.trades.filter(t => t.status === 'open').length, short: byd('short'), long: byd('long'),
    usd: Object.fromEntries(['with', 'against', 'none'].map(k => { const a = cl.filter(t => t.usd && usdSide(t) === k); return [k, { n: a.length, win: a.filter(t => t.status === 'win').length }]; })) };
}
function goldSetupMsg(s) { return `🥇 **黃金策略｜新設定（${s.dir === 'short' ? '空' : '多'}）**\n收破 ${gfmt(s.level)}，進場框 ${gfmt(s.bot)}～${gfmt(s.top)}，止損 ${gfmt(s.sl)}。\n等價格回到框內、5m 出現結構轉換或吞沒就會通知進場。`; }
function goldEntryMsg(t) { return `🥇 **黃金策略｜進場訊號（${t.dir === 'short' ? '做空' : '做多'}）**\n方式：${t.trig}\n進場 ${gfmt(t.entry)}　止損 ${gfmt(t.sl)}　止盈 ${gfmt(t.tp)}（1.5R）${t.usd ? `${t.usd.js == null ? '' : `\n💴 美日 4 小時 ${usdSign(t.usd.jc)}・美元強度 ${t.usd.js}%\n💶 歐元 4 小時 ${usdSign(t.usd.ec)}・美元強度 ${t.usd.es}%`}\n💵 ${USD_NM[t.usd.st]}${{ with: '（順美元方向）', against: '（⚠️ 逆美元方向）', none: '' }[usdSide(t)]}` : ''}\n⚠️ 只是訊號提醒，沒有自動下單。`; }
function goldCloseMsg(t) { return `🥇 黃金策略｜${t.status === 'win' ? '✅ 止盈 1.5R' : '❌ 止損'}（${t.dir === 'short' ? '空' : '多'}）進場 ${gfmt(t.entry)} → 出場 ${gfmt(t.exitPx)}`; }
// 支撐壓力線（end＝被突破那根的時間，0＝還有效）、出現過的進場框（end＝30m 收盤打穿止損那根）；有新的 30m 收盤、歷史補進來、門檻改了才重算
function goldDraw(g, c = GOLD.k30.slice(0, -1)) {
  const key = `${c.length ? c[0].t : 0}|${c.length ? c[c.length - 1].t : 0}|${c.length}|${g.pct}`;
  if (GOLD.draw && GOLD.draw.key === key) return GOLD.draw;
  const S = gldScan(c, g.pct), boxes = S.boxes.slice(-12);
  for (const b of boxes) { const x = c.slice(b.i + 1).find(k => b.dir === 'short' ? k.c > b.sl : k.c < b.sl); if (x) b.end = x.t; }
  GOLD.levels = S.act;
  return (GOLD.draw = { key, act: S.act, broken: S.lines.filter(L => L.end).slice(-30), boxes });
}
function goldView() {
  const g = goldInit(), dr = goldDraw(g);
  return { on: g.on, pct: g.pct, swingL: g.swingL, rr: g.rr, px: GOLD.px, pxAt: GOLD.pxAt, dataOk: GOLD.dataOk, lastErr: GOLD.lastErr, lastPoll: GOLD.lastPoll,
    levels: dr.act.slice(-14), setups: g.setups.slice(-12), trades: g.trades.slice(0, 50).map(t => (t.usd ? { ...t, us: usdSide(t) } : t)), usd: { st: USD.st, src: USD.src, okAt: USD.upAt || 0, err: USD.err, jpy: USD.jpy, eur: USD.eur }, stats: goldStats(g), now: Date.now(), lines: dr.broken.concat(dr.act).map(L => ({ price: L.price, side: L.side, t: L.t, end: L.end })), boxes: dr.boxes, nAct: dr.act.length, from: GOLD.k30.length ? GOLD.k30[0].t : 0, histDone: GOLD.histDone,
    k30: GOLD.k30.slice(-80).map(k => [k.t, k.o, k.h, k.l, k.c]) };
}
setInterval(() => { const g = ST.gold; if (!g || !g.on) return; usdTick(); if (Date.now() - GOLD.lastPoll < 700) return; goldPoll().catch(() => {}); }, 1000);
// 這個帳號實盤用的規則：成功線、出場方式跟大家一樣；浮虧失敗線、鎖利上調間距、最長持有用自己的設定
const TT = X => ({ ...ST.trade, tp: X.A.lt.tp || ST.trade.tp, sl: X.A.lt.sl, step: X.A.lt.step, hold: X.A.lt.hold });
const TS = X => { const L = X.A.lt; return { ...ST.trade, exit: 'lock', tp: L.spTp || L.tp, sl: L.spSl || L.sl, step: L.spStep ?? L.step, hold: L.spHold || L.hold, lev: L.spLev || L.lev, tpCut: L.spTpCut ?? ST.trade.tpCut }; };   // 🗡 特級交易自己的出場規則（tpCut：到 1:1 先平幾 %）
const TSX = X => { const L = X.A.lt; return { ...ST.trade, exit: 'lock', tp: L.spTp || L.tp, sl: L.spSl || L.sl, step: L.spStep ?? L.step, hold: L.srxHold || 1e7, lev: L.lev, tpCut: L.srxTpCut ?? ST.trade.tpCut }; };   // 🔮 仙人指路出場規則：止損 K8 影線（pSl）＋套框分批出場（10R 出 50%、20R 出 30%、50R 出 20%，見 SRX_TPL）＋18D 吞噬全出；不套保、沒有持有期限（除非自己設 srxHold）
const SRX_TPL = [[5, 0.5], [6, 0.3], [8, 0.2]];   // 🔮 套框分批出場：[幾 R, 原本倉位的幾成]（2026-12-12 擁有者改成 5R 出 50%、6R 出 30%、8R 出 20%；原本是 10R／20R／50R）
const SRX_TPLV = 2, SRX_JV = 6, SRX_BE = 2.5, SRX_FEE = 0.0006;   // SRX_FEE：歷史訊號每邊手續費（Bitunix 吃單 0.06%，2026-12-15 起扣）          // 止盈表的版本（開著的單換新表用）、歷史訊號判法的版本（換了就全部重判）；SRX_BE：到幾 R 把止損移到開倉價（保本，2026-12-13 加）
const srxTpPx = (t, i) => t.entry + t.dir * SRX_TPL[i][0] * Math.abs(t.entry - (t.sl0 || t.pSl));   // 止盈還是照 K8 影線（sl0）算 R，止損改守 0.6 不影響止盈價位
const SRX_SL6 = 0.6;   // 🔮 止損守 0.6：0＝K8 影線（原本的止損）、1＝進場價 → 止損＝進場 −（1−0.6）×（進場−K8 影線）
const srxSl6 = (entry, sl0) => entry - (1 - SRX_SL6) * (entry - sl0);
const srxSlmOf = C => C && C.srxSlm === 'k8' ? 'k8' : '06';   // 🔮 每個人自己選的止損：'06' 守 0.6（預設）／'k8' K8 影線
const srxSlPx = (m, entry, sl0) => m === 'k8' ? sl0 : srxSl6(entry, sl0);
const srxSlName = m => m === 'k8' ? 'K8 影線止損' : '止損守 0.6';
const TRule = (X, t) => (t && t.src === 'tool' ? TS(X) : t && t.src === 'srx' ? TSX(X) : TT(X));
const hasKey = X => !!(X.A.bx.sim || (X.A.bx.key && X.A.bx.secret));
const dcX = (X, msg) => { if (X.sim) return; dcSend(msg, X.A.notify); };   // 只傳到這個帳號自己的 Discord；模擬盤不發（訊息太多）   // 只傳到這個帳號自己的 Discord（模擬盤傳到本人的 Discord，前面加「模擬盤」）
function dcAll(content, ok = () => true) {             // 大家共用的通知（訊號、數據公布、結算）：每個帳號自己的 Discord 各傳一次，同一個 Webhook 不重複
  const seen = new Set();
  for (const X of allX()) {
    const N = X.A.notify; if (!N.webhook || !ok(N, X) || seen.has(N.webhook)) continue;
    seen.add(N.webhook); dcSend(typeof content === 'function' ? content(X) : content, N);
  }
}

/* ---------------- Bitunix 持倉 ---------------- */
// 簽名：digest = SHA256(nonce + timestamp + apiKey + 排序後的 query 參數 + body)；sign = SHA256(digest + secret)
const BXAPI = process.env.BITUNIX_API || 'https://fapi.bitunix.com';
const sha = x => crypto.createHash('sha256').update(x, 'utf8').digest('hex');
async function bxGet(path, params, cfg) {              // cfg 一定要指定是哪個帳號的金鑰，不能有預設值
  if (cfg && cfg.sim) return simApi(cfg, path, params);   // 🧪 模擬盤
  if (!cfg || !cfg.key) throw new Error('沒有指定 Bitunix 金鑰');
  params = params || {};
  const keys = Object.keys(params).sort();
  const qs = keys.map(k => k + params[k]).join(''), url = BXAPI + path + (keys.length ? '?' + keys.map(k => `${k}=${encodeURIComponent(params[k])}`).join('&') : '');
  const nonce = crypto.randomBytes(16).toString('hex'), ts = String(Date.now());
  const sign = sha(sha(nonce + ts + cfg.key + qs) + cfg.secret);
  const r = await fetch(url, { headers: { 'api-key': cfg.key, nonce, timestamp: ts, sign, language: 'en-US', 'Content-Type': 'application/json' }, signal: AbortSignal.timeout(15000) });
  const j = await r.json().catch(() => ({}));
  if (!r.ok || j.code !== 0) throw new Error(j.msg ? `Bitunix：${j.msg}（${j.code}）` : 'Bitunix HTTP ' + r.status);
  return j.data;
}
// 持倉方向：雙向持倉回傳 LONG／SHORT，單向持倉可能回傳 BUY／SELL，兩種都要認得
const sideDir = v => { const x = String(v || '').toUpperCase(); return x === 'LONG' || x === 'BUY' ? 1 : x === 'SHORT' || x === 'SELL' ? -1 : 0; };
const num = v => { const n = +v; return Number.isFinite(n) ? n : 0; };
/* ---------------- 🧪 模擬盤：管理員、擁有者可以切換。模擬帳號＝「UID~sim」，跟實盤完全分開（資金、持倉、紀錄、設定各一份）
   下單、平倉、止損、查持倉都照 Bitunix API 的回傳格式在伺服器裡模擬，所以自動交易、特級交易的邏輯完全一樣；成交價用幣安最新價，手續費照設定 ---------------- */
const SIMK = '~sim';
const isSimId = id => String(id).endsWith(SIMK), baseUid = id => String(id).replace(/~sim$/, '');
const simFee = () => ((ST.eq && ST.eq.fee) ?? 0.05) / 100;
function simPx(sym) { const p = PX.map[sym]; if (!(p > 0)) throw new Error(`模擬盤：拿不到 ${sym} 的最新價`); return p; }
const simDir = p => (p.side === 'LONG' ? 1 : -1);
const simUpnl = p => simDir(p) * ((PX.map[p.symbol] || p.avgOpenPrice) - p.avgOpenPrice) * p.qty;
function simAcct(S) {                                 // 模擬帳戶：權益＝餘額＋未實現；可用＝餘額－保證金（未實現的盈虧不能拿來開新倉，比較保守）
  const margin = S.pos.reduce((a, p) => a + p.margin, 0), upnl = S.pos.reduce((a, p) => a + simUpnl(p), 0);
  return { margin, upnl, eq: S.bal + upnl, avail: S.bal - margin };
}
function simClose(S, p, q, px, liq) {                 // 平掉 q 的數量（全部或部分）：盈虧、手續費進餘額
  q = Math.min(q, p.qty); const pnl = simDir(p) * (px - p.avgOpenPrice) * q, fee = q * px * simFee();
  S.bal += pnl - fee; p.realizedPNL += pnl; p.fee += fee; p.margin -= p.margin * (q / p.qty); p.qty -= q; p.mtime = Date.now();
  if (p.qty <= 1e-12) {
    S.pos = S.pos.filter(x => x !== p);
    S.hist.unshift({ positionId: p.positionId, symbol: p.symbol, side: p.side, realizedPNL: p.realizedPNL, fee: p.fee, funding: 0, closePrice: px, liqQty: liq ? q : 0, ctime: p.ctime, mtime: p.mtime });
    if (S.hist.length > 300) S.hist.length = 300;
  }
}
const simOut = p => ({ positionId: p.positionId, symbol: p.symbol, side: p.side, qty: String(p.qty), leverage: p.leverage, marginMode: 'CROSS', avgOpenPrice: String(p.avgOpenPrice), margin: String(p.margin),
  unrealizedPNL: String(simUpnl(p)), realizedPNL: String(p.realizedPNL), fee: String(p.fee), funding: '0', liqPrice: '0', ctime: p.ctime, mtime: p.mtime, positionMode: 'HEDGE' });
function simApi(S, path, b) {                         // 照 Bitunix API 的路徑和格式回傳
  b = b || {}; S.pos = S.pos || []; S.hist = S.hist || []; S.ord = S.ord || []; S.lev = S.lev || {}; S.bal = +S.bal || 0;
  const find = id => S.pos.find(p => p.positionId === String(id));
  switch (path) {
    case '/api/v1/futures/account': { const a = simAcct(S); return [{ available: String(a.avail), frozen: '0', margin: String(a.margin), crossUnrealizedPNL: String(a.upnl), isolationUnrealizedPNL: '0', bonus: '0' }]; }
    case '/api/v1/futures/position/get_pending_positions': return S.pos.filter(p => !b.symbol || p.symbol === b.symbol).map(simOut);
    case '/api/v1/futures/position/get_history_positions': return { positionList: S.hist.filter(h => b.positionId ? h.positionId === String(b.positionId) : !b.symbol || h.symbol === b.symbol).slice(0, +b.limit || 20) };
    case '/api/v1/futures/trade/get_history_orders': return { orderList: S.ord.filter(o => !b.symbol || o.symbol === b.symbol).slice(0, +b.limit || 20) };
    case '/api/v1/futures/account/change_leverage': S.lev[b.symbol] = +b.leverage; return {};
    case '/api/v1/futures/account/change_margin_mode': return {};
    case '/api/v1/futures/tpsl/get_pending_orders': return S.pos.filter(p => (!b.symbol || p.symbol === b.symbol) && (!b.positionId || p.positionId === String(b.positionId)) && (p.sl || p.tp)).map(p => ({ id: 'sl-' + p.positionId, positionId: p.positionId, slPrice: p.sl ? String(p.sl) : '', tpPrice: p.tp ? String(p.tp) : '' }));
    case '/api/v1/futures/tpsl/position/modify_order': case '/api/v1/futures/tpsl/position/place_order': {
      const p = find(b.positionId); if (!p) throw new Error('模擬盤：找不到這筆持倉');
      if (+b.slPrice > 0) p.sl = +b.slPrice; if (+b.tpPrice > 0) p.tp = +b.tpPrice; return { orderId: 'sl-' + p.positionId };
    }
    case '/api/v1/futures/tpsl/cancel_order': { const p = S.pos.find(x => 'sl-' + x.positionId === String(b.orderId)); if (p) { p.sl = 0; p.tp = 0; } return {}; }
    case '/api/v1/futures/trade/flash_close_position': { const p = find(b.positionId); if (!p) throw new Error('模擬盤：找不到這筆持倉'); simClose(S, p, p.qty, simPx(p.symbol)); return {}; }
    case '/api/v1/futures/trade/close_all_position': { for (const p of S.pos.filter(x => x.symbol === b.symbol)) simClose(S, p, p.qty, simPx(p.symbol)); return {}; }
    case '/api/v1/futures/trade/place_order': {
      const px = simPx(b.symbol), q = +b.qty, side = String(b.side).toUpperCase();
      if (!(q > 0)) throw new Error('模擬盤：數量不對');
      if (b.tradeSide === 'CLOSE' || b.reduceOnly) {   // 平倉：雙向持倉用 positionId；單向用 reduceOnly（SELL 平多、BUY 平空）
        const p = b.positionId ? find(b.positionId) : S.pos.find(x => x.symbol === b.symbol && x.side === (side === 'SELL' ? 'LONG' : 'SHORT'));
        if (!p) throw new Error('模擬盤：找不到要平的持倉'); simClose(S, p, q, px); return { orderId: 'so' + Date.now() };
      }
      const lev = S.lev[b.symbol] || 20, margin = q * px / lev, fee = q * px * simFee(), a = simAcct(S);
      if (a.avail - fee < margin) throw new Error(`模擬盤：可用資金不足（可用 ${a.avail.toFixed(2)}U，這筆要 ${(margin + fee).toFixed(2)}U）`);
      const pside = side === 'BUY' ? 'LONG' : 'SHORT', now = Date.now(); S.bal -= fee;
      let p = S.pos.find(x => x.symbol === b.symbol && x.side === pside);
      if (p) { p.avgOpenPrice = (p.avgOpenPrice * p.qty + px * q) / (p.qty + q); p.qty += q; p.margin += margin; p.fee += fee; p.mtime = now; }
      else { S.nid = (S.nid || 0) + 1; p = { positionId: 'sim' + now.toString(36) + S.nid, symbol: b.symbol, side: pside, qty: q, leverage: lev, avgOpenPrice: px, margin, realizedPNL: 0, fee, ctime: now, mtime: now, sl: 0, tp: 0 }; S.pos.push(p); }
      if (+b.slPrice > 0) p.sl = +b.slPrice; if (+b.tpPrice > 0) p.tp = +b.tpPrice;
      S.ord.unshift({ orderId: 'so' + now, clientId: b.clientId || '', symbol: b.symbol, side, ctime: now }); if (S.ord.length > 100) S.ord.length = 100;
      return { orderId: 'so' + now };
    }
  }
  throw new Error('模擬盤不支援這個操作：' + path);
}
setInterval(() => {                                    // 每 2 秒：模擬交易所的止損、止盈單；權益歸零就全部強平（全倉）
  for (const A of Object.values(ST.accts)) {
    const S = A.bx; if (!S.sim || !(S.pos && S.pos.length)) continue;
    for (const p of [...S.pos]) {
      const px = PX.map[p.symbol]; if (!(px > 0)) continue; const d = simDir(p);
      if (p.sl > 0 && d * (px - p.sl) <= 0) { simClose(S, p, p.qty, d > 0 ? Math.min(px, p.sl) : Math.max(px, p.sl)); dirty = true; continue; }
      if (p.tp > 0 && d * (px - p.tp) >= 0) { simClose(S, p, p.qty, p.tp); dirty = true; }
    }
    if (S.pos.length && simAcct(S).eq <= 0) { for (const p of [...S.pos]) simClose(S, p, p.qty, PX.map[p.symbol] || p.avgOpenPrice, true); dirty = true; }
  }
}, 2000);
const bxEquity = X => { if (X.sim && X.A.bx && X.A.bx.sim && !X.BX.acct) { try { return simAcct(X.A.bx).eq; } catch (e) {} } const A = X.BX.acct; return A ? A.avail + A.frozen + A.margin + A.cross + A.iso : 0; };   // 模擬盤還沒讀到帳戶時，直接用模擬資金算
const msT = v => (v > 0 && v < 1e12 ? v * 1000 : v);   // 交易所回傳的時間有時是秒、有時是毫秒，統一成毫秒
const bxMapPos = data => (Array.isArray(data) ? data : []).map(p => ({
  id: String(p.positionId), sym: p.symbol, dir: sideDir(p.side), side: p.side, qty: num(p.qty), lev: num(p.leverage), mode: p.marginMode,
  entry: num(p.avgOpenPrice), margin: num(p.margin), upnl: num(p.unrealizedPNL), rpnl: num(p.realizedPNL), fee: num(p.fee), funding: num(p.funding),
  liq: num(p.liqPrice), ctime: msT(num(p.ctime)), mtime: msT(num(p.mtime)), pmode: p.positionMode
}));
async function bxPoll(X) {
  const C = X.A.bx, BX = X.BX, N = X.A.notify;
  if (!hasKey(X)) { BX.pos = []; BX.acct = null; BX.err = ''; return; }
  try {
    const data = await bxGet('/api/v1/futures/position/get_pending_positions', {}, C);
    const acct = await bxGet('/api/v1/futures/account', { marginCoin: 'USDT' }, C).catch(() => null);
    const pos = bxMapPos(data);
    const prev = new Map(BX.pos.map(p => [p.id, p])), now = new Map(pos.map(p => [p.id, p]));
    if (false && BX.seeded && C.notify && N.enabled) {              // 手動單的開倉／平倉不發 Discord（使用者要求）；自動單另外有 🤖 通知
      const botPos = p => X.A.ltTrades.some(t => t.positionId === p.id || (t.sym === p.sym && t.dir === p.dir && Date.now() - t.et < 60000));   // 自動交易的單另外通知
      for (const p of pos) if (!prev.has(p.id) && !botPos(p)) dcX(X, `📥 **Bitunix 開倉** ${p.dir > 0 ? '🟢 做多' : '🔴 做空'} **${mdEsc(p.sym)}**\n開倉價 ${fpx(p.entry)}・${p.lev}x ${p.mode === 'CROSS' ? '全倉' : '逐倉'}・數量 ${p.qty}・保證金 ${p.margin.toFixed(2)}U${p.liq > 0 ? `\n強平價 ${fpx(p.liq)}` : ''}`);
      for (const p of BX.pos) if (!now.has(p.id) && !botPos(p)) dcX(X, `📤 **Bitunix 平倉** ${p.dir > 0 ? '做多' : '做空'} **${mdEsc(p.sym)}**\n開倉價 ${fpx(p.entry)}・${p.lev}x\n平倉前最後一次讀到的未實現損益 **${p.upnl >= 0 ? '+' : '−'}${Math.abs(p.upnl).toFixed(2)}U**（實際以交易所為準）`);
    }
    if (false && C.liq && N.enabled) for (const p of pos) {         // 快爆倉提醒：已關閉（使用者要求不要發）
      if (!X.A.ltTrades.some(t => t.status === 'open' && t.positionId === p.id)) continue;
      const px = PX.map[p.sym]; if (!(px > 0 && p.liq > 0)) continue;
      const d = Math.abs(px - p.liq) / px * 100;
      if (d <= C.liqPct && Date.now() - (BX.warned[p.id] || 0) > 30 * 60000) {
        BX.warned[p.id] = Date.now();
        dcX(X, `⚠️ **快爆倉了** ${p.dir > 0 ? '做多' : '做空'} **${mdEsc(p.sym)}**：現價 ${fpx(px)}，強平價 ${fpx(p.liq)}，只差 **${d.toFixed(2)}%**`);
      }
    }
    BX.pos = pos; BX.at = Date.now(); BX.err = ''; BX.seeded = true;
    manTrack(X, pos).catch(e => log('手動單紀錄失敗', X.uid, e.message));
    if (Date.now() - (BX.tpslAt || 0) > 30000) {       // 手動單在交易所設的止盈止損（只讀，給網站的部位工具用），每 30 秒讀一次
      BX.tpslAt = Date.now(); const m = new Map();
      const syms = [...new Set(pos.filter(p => !X.A.ltTrades.some(t => t.status === 'open' && t.positionId === p.id)).map(p => p.sym))];
      for (const sym of syms) {
        try {
          const L = await bxGet('/api/v1/futures/tpsl/get_pending_orders', { symbol: sym }, C);
          for (const o of Array.isArray(L) ? L : (L && (L.orderList || L.list)) || []) {
            const id = String(o.positionId || ''); if (!id) continue;
            const r = m.get(id) || {}; if (+o.tpPrice > 0) r.tp = +o.tpPrice; if (+o.slPrice > 0) r.sl = +o.slPrice; m.set(id, r);
          }
        } catch (e) {}
      }
      BX.tpsl = m;
    }
    await ltReconcile(X, pos).catch(e => { BX.err = '對帳出錯：' + e.message; log('對帳出錯', X.uid, e.message); });   // 對帳的程式錯誤不要擋住後面的帳戶資金更新（CRAWLER 卡片會顯示這個錯誤）
    if (acct) { const a = Array.isArray(acct) ? acct[0] : acct; BX.acct = a ? { avail: num(a.available), frozen: num(a.frozen), margin: num(a.margin), cross: num(a.crossUnrealizedPNL), iso: num(a.isolationUnrealizedPNL), bonus: num(a.bonus) } : null; }
    if (acct && BX.acct) await flowCheck(X, pos).catch(e => log('資金進出對帳失敗', X.uid, e.message));   // 💵 每分鐘對一次：錢包變化 vs 倉位盈虧＋手續費＋資金費
    const L = X.A.lt, eqNow = bxEquity(X);
    if (!(L.startCap > 0) && L.budget > 0) { L.startCap = L.budget; L.startAt = L.startAt || Date.now(); touchLT(X); }
    else if (!(L.startCap > 0) && eqNow >= 1) {          // 第一次看到帳戶有 1U 以上：實盤統計就從這個金額、這個時間開始（零頭不算，避免一直重複通知）
      L.startCap = Math.round(eqNow * 100) / 100; L.startAt = Date.now(); touchLT(X);
      dcX(X, X.sim ? `💰 模擬帳戶資金 **${L.startCap}U**，模擬盤統計從現在開始計算` : `💰 偵測到 Bitunix 帳戶資金 **${L.startCap}U**，實盤統計從現在開始計算`);
    }
  } catch (e) { BX.err = e.message; }
}
/* ================= 💵 資金進出紀錄：Bitunix 沒有提供「入金／劃轉紀錄」的 API，所以用對帳推算 =================
   合約錢包餘額（可用＋凍結＋保證金，不含浮盈）正常只會因為倉位而變：已實現盈虧、手續費、資金費（手動單、自動單都算，部分平倉也算）
   每分鐘比一次：錢包的變化 − 所有倉位這段時間的（已實現盈虧 − 手續費 ＋ 資金費）＝對不上的差額
   差額超過 1U（或 0.1%）而且連續兩次都一樣（排除讀取時間差）→ 記成入金（多出來）或轉出（少掉），發 Discord；平倉紀錄交易所還沒出來時先等，最多 20 分鐘 */
const FLOW_GAP = +process.env.FLOW_GAP || 60000;
const posNet = p => num(p.realizedPNL != null ? p.realizedPNL : p.rpnl) - Math.abs(num(p.fee)) + num(p.funding);   // 一個倉位到目前為止對錢包的影響
const posNet2 = p => { const r = num(p.realizedPNL != null ? p.realizedPNL : p.rpnl), f = num(p.funding); return [r - Math.abs(num(p.fee)) + f, r + f]; };   // [已實現不含手續費（照文件）, 已實現已經扣過手續費]：對帳時兩種都試，避免開倉手續費被扣兩次 → 誤報入金
const flowW = A => A.avail + A.frozen + A.margin;
const flowDay = t => new Date(t + TZ).toISOString().slice(0, 10);
async function flowHist(X, id) {                       // 已經平掉的倉位：去交易所拿最後的數字（拿到就快取）
  const F = X.A.flow; if (Array.isArray(F.h[id])) return F.h[id];
  try { const r = await bxGet('/api/v1/futures/position/get_history_positions', { positionId: id }, X.A.bx); const h = (r && r.positionList || []).find(x => String(x.positionId) === id); if (h) return F.h[id] = posNet2(h); } catch (e) {}
  return null;
}
async function flowCheck(X, pos) {
  if (X.sim || !X.BX.acct || !hasKey(X)) return;
  const now = Date.now(), F = X.A.flow = X.A.flow || { b: null, h: {}, pend: null, list: [], day: null };
  if (now - (F.at || 0) < FLOW_GAP) return; F.at = now;
  const W = flowW(X.BX.acct), cur = {}; for (const p of pos) cur[p.id] = posNet2(p);
  const d = flowDay(now); if (!F.day || F.day.d !== d) { F.day = { d, w: W, at: now }; dirty = true; }   // 每天（台北時間）第一次的錢包餘額，給「今天」的統計用
  const base = () => { F.first = F.first || now; F.b = { at: now, w: W, n: cur }; F.pend = null; const keep = new Set(Object.keys(cur)); for (const k of Object.keys(F.h)) if (!keep.has(k)) delete F.h[k]; if (now - (F.sv || 0) > 600000) { F.sv = now; dirty = true; } };   // 對帳基準 10 分鐘存一次檔就好
  if (!F.b || Object.values(F.b.n).some(v => !Array.isArray(v))) return base();   // 舊版存的基準（單一數字）：重新開始
  const dn = [0, 0], unres = [], B = F.b, Z = [0, 0];
  for (const [id, v] of Object.entries(cur)) { const o = B.n[id] || Z; dn[0] += v[0] - o[0]; dn[1] += v[1] - o[1]; }   // 還開著的倉位：這段時間多了多少（新開的從 0 算，開倉手續費在這裡）
  for (const [id, v] of Object.entries(B.n)) if (!(id in cur)) {                    // 這段時間平掉的倉位
    const f = await flowHist(X, id); if (f == null) unres.push(id); else { dn[0] += f[0] - v[0]; dn[1] += f[1] - v[1]; }
  }
  const tol = Math.max(1, Math.abs(W) * 0.001);
  const D = [W - B.w - dn[0], W - B.w - dn[1]], ok = () => D.findIndex(d => Math.abs(d) <= tol);
  if (ok() < 0) {                                      // 對不上：可能有「開了又馬上平掉」的單，去交易所撈這段時間的平倉紀錄補進來
    try {
      const r = await bxGet('/api/v1/futures/position/get_history_positions', { startTime: B.at - 120000, endTime: now, limit: 100 }, X.A.bx);
      for (const h of r && r.positionList || []) { const id = String(h.positionId); if (id in B.n || id in cur || !(msT(num(h.mtime)) > B.at)) continue; const v = posNet2(h); D[0] -= v[0]; D[1] -= v[1]; }   // 只算上次對帳之後才平掉、而且上次還沒看到的
    } catch (e) {}
  }
  const m = ok();
  if (m >= 0) { if (Math.abs(D[0] - D[1]) > tol && F.feeIn !== m) { F.feeIn = m; log('資金對帳：Bitunix 已實現盈虧', m ? '已經含手續費' : '不含手續費', X.uid); } return base(); }   // 對得上：往前推進（順便記下交易所是哪一種算法）
  const diff = D[F.feeIn === 1 ? 1 : F.feeIn === 0 ? 0 : (Math.abs(D[1]) < Math.abs(D[0]) ? 1 : 0)];   // 兩種都對不上＝真的有入金／轉出：用確認過的算法算金額
  if (unres.length && (!F.pend || now - F.pend.at < 20 * 60000)) { if (!F.pend) F.pend = { d: diff, at: now }; return; }   // 平倉紀錄還沒出來：先等
  if (!F.pend || Math.abs(diff - F.pend.d) > tol) { F.pend = { d: diff, at: now }; return; }   // 第一次看到：等下一次確認（排除讀取時間差）
  const rec = { t: now, d: +diff.toFixed(2), w0: +B.w.toFixed(2), w1: +W.toFixed(2), from: B.at, unres: unres.length || undefined };
  F.list.unshift(rec); if (F.list.length > 300) F.list.length = 300;
  base(); flowMsg(X, rec);
}
function flowMsg(X, r) {
  const inn = r.d > 0, amt = Math.abs(r.d).toFixed(2);
  dcX(X, `${inn ? '💰 **偵測到入金 +' : '📤 **偵測到轉出 −'}${amt}U**\n合約錢包 ${r.w0}U → ${r.w1}U，扣掉這段時間所有倉位（手動單＋自動單）的盈虧、手續費、資金費後，${inn ? '多出' : '少了'} ${amt}U${r.unres ? `\n⚠️ 有 ${r.unres} 筆平倉交易所還查不到細節，數字可能有誤差` : ''}\n（${tw(r.from).slice(-11)}～${tw(r.t).slice(-11)}；可以在網站「☰ 選單 → 資金進出紀錄」查看）`);
}
function flowOut(X) {                                  // 給網站：紀錄＋今天的對帳
  const F = X.A.flow || {}, A = X.BX.acct, now = Date.now(), W = A ? flowW(A) : null, d = flowDay(now);
  const today = (F.list || []).filter(r => flowDay(r.t) === d), inn = today.filter(r => r.d > 0).reduce((a, r) => a + r.d, 0), out = today.filter(r => r.d < 0).reduce((a, r) => a + r.d, 0);
  const D = F.day && F.day.d === d ? F.day : null;
  return { list: (F.list || []).slice(0, 300), since: F.b ? (F.first || F.b.at) : null, pend: F.pend ? { d: +F.pend.d.toFixed(2), at: F.pend.at } : null, checkAt: F.at || null,
    today: D && W != null ? { w0: +D.w.toFixed(2), at0: D.at, w: +W.toFixed(2), inn: +inn.toFixed(2), out: +out.toFixed(2), trade: +(W - D.w - inn - out).toFixed(2), upnl: +(A.cross + A.iso).toFixed(2), eq: +(W + A.cross + A.iso).toFixed(2) } : null };
}
async function bxPollOne(X) { if (X.polling) return; X.polling = true; try { await bxPoll(X); } finally { X.polling = false; } }
async function bxPollAll() { for (const X of allX()) if (hasKey(X) || X.BX.pos.length) await bxPollOne(X); }   // 一個帳號一個帳號輪流讀，不會同時打太多請求
setInterval(bxPollAll, 10000); setTimeout(bxPollAll, 3000);

/* ================= 自動下單（Bitunix 實盤，每個帳號各自下單） =================
   • 新訊號出現時，每個「開始交易」的帳號各自用自己的金鑰市價開倉；開倉單同時帶交易所止損（失敗線）
   • 伺服器每 3 秒看一次價格：碰到成功線＝開始鎖利（或固定出場），之後浮盈每多 step% 鎖利線上調一格；跑回鎖利線、持有到期、碰到失敗線就平倉
   • 每 10 秒對一次交易所持倉：手動平倉、部分平倉、交易所止損、強平都會被記錄下來
   • 預設暫停；單日虧損超過上限自動暫停；伺服器重開也會先暫停 */
const LTP = { pairs: new Map(), pairsAt: 0 };          // Bitunix 交易對清單：公開資料，大家共用
const touchLT = X => { X.v++; dirty = true; };
async function bxPost(path, body, cfg) {
  if (cfg && cfg.sim) { const r = simApi(cfg, path, body); dirty = true; return r; }   // 🧪 模擬盤
  if (!cfg || !cfg.key) throw new Error('沒有指定 Bitunix 金鑰');
  const b = JSON.stringify(body), nonce = crypto.randomBytes(16).toString('hex'), ts = String(Date.now());
  const sign = sha(sha(nonce + ts + cfg.key + b) + cfg.secret);
  const r = await fetch(BXAPI + path, { method: 'POST', headers: { 'api-key': cfg.key, nonce, timestamp: ts, sign, language: 'en-US', 'Content-Type': 'application/json' }, body: b, signal: AbortSignal.timeout(15000) });
  const j = await r.json().catch(() => ({}));
  if (!r.ok || j.code !== 0) throw new Error(j.msg ? `${j.msg}（${j.code}）` : 'HTTP ' + r.status);
  return j.data;
}
async function ltPair(sym) {
  if (Date.now() - LTP.pairsAt > HOUR || !LTP.pairs.size) {
    const r = await fetch(BXAPI + '/api/v1/futures/market/trading_pairs', { signal: AbortSignal.timeout(15000) }).then(x => x.json());
    if (r && r.code === 0 && Array.isArray(r.data)) { LTP.pairs = new Map(r.data.map(x => [x.symbol, x])); LTP.pairsAt = Date.now(); }
  }
  return LTP.pairs.get(sym) || null;
}
const fl = (v, d) => { const m = 10 ** d; return Math.floor(v * m + 1e-9) / m; };
const pxStr = (v, d) => (+v).toFixed(Math.max(0, Math.min(10, d)));
const ltOpenTrades = X => X.A.ltTrades.filter(t => t.status === 'open');
// 算進實盤統計的單：起算之後開的，加上起算那時還開著、或起算之後才平倉的（不然重新起算後，原本開著的單會被漏掉）
const inStat = (t, startAt) => t.et >= (startAt || 0) || t.status === 'open' || (t.exitAt || 0) >= (startAt || 0);
function ltNet(t) { return (t.realized || 0) - Math.abs(t.fee || 0) + (t.funding || 0); }   // 已實現損益－手續費＋資金費
// 這組自動交易目前「自己的」資金：起始投入＋從起算時間開始所有單的淨損益（持有中的含未實現）
// 💰 資金分配：合約總資金（沒填＝整個帳戶）分給一般、特級兩邊，兩邊的投入資金加起來不能超過它
function ltAllocCheck(X, nB, sB) {
  const C = X.A.lt, a = bxEquity(X), cap = C.pool > 0 ? C.pool : a, sp = toolOkUid(X.uid) ? sB : 0, tot = nB + sp;
  if (!(a > 0)) return X.sim ? '模擬帳戶目前沒有資金，請先到「☰ 選單 → 設定 → 交易模式」存入模擬資金' : '還沒讀到合約帳戶的資金，請等 10 秒再試';
  const tol = Math.max(0, +C.allocTol || 0);                // 容許差額：帳戶因為虧損、手續費比分配的少一點點，還是可以設、可以開單
  if (tot > cap + tol + 0.009) { const nCh = nB !== (C.budget || 0); return `資金不足：一般 ${nB}U＋特級 ${sp}U＝${+tot.toFixed(2)}U，超過${C.pool > 0 ? '合約總資金' : '合約帳戶'} ${cap.toFixed(2)}U，${nCh ? '一般' : '特級'}交易最多只能設 ${Math.max(0, cap + tol - (nCh ? sp : nB)).toFixed(2)}U${tol ? `（含容許差額 ${tol}U）` : ''}`; }
  return '';
}
function ltOver(X) {                                  // 💰 分配超過：兩邊的投入資金加起來超過合約總資金，或兩邊目前的資金加起來超過帳戶 → 不開新單
  if (SP_ONLY) return '';                              // 🗡 特級專用版：不擋單（虧損、手動單、轉出讓帳戶比特級資金少，照樣能交易；真的沒錢時「可用餘額不足」會擋），只在設定頁提醒 → ltLow
  const C = X.A.lt, a = bxEquity(X); if (!(a > 0)) return '';
  const s = toolOkUid(X.uid), nB = C.budget || 0, sB = s ? C.spBudget || 0 : 0, cap = C.pool > 0 ? C.pool : a;
  const tol = Math.max(0, +C.allocTol || 0);           // 容許差額（預設 10U）：帳戶比分配的少這麼多以內，照樣開單
  if (nB + sB > cap + tol + 0.009) return `一般 ${nB}U＋特級 ${sB}U＝${+(nB + sB).toFixed(2)}U，超過${C.pool > 0 ? '合約總資金' : '合約帳戶'} ${cap.toFixed(2)}U 已經超過容許差額 ${tol}U`;
  const n = nB > 0 ? ltBotEq(X).eq : 0, p = sB > 0 ? ltSpEq(X).eq : 0, lim = Math.min(cap, a);
  if (n + p > lim + tol + 0.01) return `一般目前 ${n.toFixed(2)}U＋特級目前 ${p.toFixed(2)}U＝${(n + p).toFixed(2)}U，超過${C.pool > 0 && C.pool < a ? '合約總資金' : '帳戶'} ${lim.toFixed(2)}U`;
  return '';
}
function ltLow(X) {                                   // ⚠️ 特級資金比合約帳戶多（手動單虧損、從合約轉出）：只提醒，建議調低投入資金
  const C = X.A.lt, a = bxEquity(X); if (!(a > 0) || !(C.spBudget > 0) || C.spOut) return null;
  const e = ltSpEq(X).eq, d = e - a; return d > Math.max(1, a * 0.01) ? { eq: +e.toFixed(2), acct: +a.toFixed(2), diff: +d.toFixed(2) } : null;
}
// 🖐 手動單的虧損：一般、特級各扣一半（只有一邊有設投入資金就全部扣那一邊）；只算那一邊設定投入資金之後平倉的
function ltManShare(X, sp) {
  const C = X.A.lt, M = X.A.man, n = C.budget > 0, s = C.spBudget > 0 && toolOkUid(X.uid);
  if (SP_ONLY) return 0;                               // 🗡 特級專用版：手動單分開算（資金曲線有自己的一條線），不扣特級交易的資金；帳戶真的不夠錢時 ltOver 還是會擋
  if (!M || !M.list || !(sp ? s : n)) return 0;
  const since = sp ? C.spBudAt || C.spStartAt || 0 : C.budAt || C.startAt || 0;
  return (n && s ? 0.5 : 1) * M.list.filter(m => m.pnl < 0 && m.at >= since).reduce((v, m) => v + m.pnl, 0);
}
function ltBudEq(X) {                                 // 一般交易的投入資金
  return { ...ltBotEq(X), at: X.A.lt.budAt || X.A.lt.startAt || 0 };
}
function ltSpEq(X) {                                  // 🗡 特級交易的資金：投入資金＋設定之後特級單的盈虧 − 收回的 − 手動單虧損分攤
  const C = X.A.lt, since = C.spBudAt || C.spStartAt || 0, man = ltManShare(X, true); let e = (C.spBudget || 0) - (C.spWd || 0) + man, used = 0;
  for (const t of X.A.ltTrades) { if (t.src !== 'tool' || !inStat(t, since)) continue; e += ltNet(t) + (t.status === 'open' ? (t.upnl || 0) : 0); if (t.status === 'open') used += t.margin || t.m0 || 0; }
  return { eq: e, used, free: e - used, man };
}
function ltBotEq(X) {                                 // 一般自動交易的資金（不含 🗡 特級交易）：投入資金＋設定之後一般單的盈虧 − 收回的 − 手動單虧損分攤
  const C = X.A.lt, b = C.budget > 0, since = b ? C.budAt || C.startAt || 0 : C.startAt || 0, man = ltManShare(X, false);
  let e = (b ? C.budget : C.startCap || 0) - (C.wd || 0) + man, used = 0;
  for (const t of X.A.ltTrades) { if (t.src === 'tool' || !inStat(t, since)) continue; e += ltNet(t) + (t.status === 'open' ? (t.upnl || 0) : 0); if (t.status === 'open') used += t.margin || t.m0 || 0; }
  return { eq: e, used, free: e - used, man };
}
async function manTrack(X, pos) {                     // 🖐 手動單：記下開著的手動倉位；平倉後到交易所查實際盈虧（扣手續費、加減資金費），虧的錢分攤到一般、特級
  const M = X.A.man = X.A.man || { open: {}, list: [] }, own = id => X.A.ltTrades.some(t => t.positionId === id);
  for (const p of pos) if (!own(p.id) && !M.open[p.id] && !X.LT.busy.has(p.sym) && Date.now() - ((X.LT.opening || {})[p.sym] || 0) > 120000) { M.open[p.id] = { sym: p.sym, dir: p.dir, at: Date.now() }; dirty = true; }
  for (const [id, o] of Object.entries(M.open)) {
    if (pos.some(p => p.id === id)) continue;
    if (own(id)) { delete M.open[id]; dirty = true; continue; }   // 其實是自動單（或改成自動單了）
    let h = null; try { const r = await bxGet('/api/v1/futures/position/get_history_positions', { positionId: id }, X.A.bx); h = (r && r.positionList || []).find(x => String(x.positionId) === id) || null; } catch (e) {}
    if (!h) { o.miss = (o.miss || 0) + 1; if (o.miss > 30) { delete M.open[id]; dirty = true; } continue; }   // 查不到就過一陣子再查，查 30 次（約 5 分鐘）還是沒有就放棄
    const pnl = num(h.realizedPNL) - Math.abs(num(h.fee)) + num(h.funding);
    M.list.unshift({ id, sym: o.sym, dir: o.dir, pnl, at: Date.now() }); if (M.list.length > 300) M.list.length = 300; delete M.open[id]; dirty = true; touchLT(X);
    // 手動單不發 Discord（使用者要求）；虧損一樣照規則分攤到一般、特級，設定頁會顯示
  }
}
// 📅 美國高影響數據：公布前 4 小時到公布後 4 小時不開新單、不反手（幾個數據的時段重疊就接在一起）；已開的單照常管理
const twDay = t => new Date(t + TZ).toISOString().slice(0, 10);
const ECO_PRE = 4 * HOUR, ECO_RESUME = 4 * HOUR;
const ecoToday = (t = Date.now()) => ECO.list.filter(e => e.imp === 'H' && twDay(e.t) === twDay(t));
function ecoWins() {                                   // 所有不開單的時段（重疊的合併）
  const W = [];
  for (const e of ECO.list.filter(e => e.imp === 'H').sort((a, b) => a.t - b.t)) {
    const f = e.t - ECO_PRE, u = e.t + ECO_RESUME, w = W[W.length - 1];
    if (w && f <= w.until) { w.until = Math.max(w.until, u); w.list.push(e); } else W.push({ from: f, until: u, list: [e] });
  }
  return W;
}
function ecoBlockInfo(t = Date.now()) { return ecoWins().find(w => w.from <= t && t < w.until) || null; }   // 現在在不在不開單的時段
const ecoBlock = (t = Date.now()) => ecoBlockInfo(t);
const ecoNext = (t = Date.now()) => ecoWins().find(w => t < w.until && w.from - t < 24 * HOUR) || null;   // 現在或 24 小時內的下一個時段
const ecoNames = L => L.map(e => `${e.zh || e.title} ${tw(e.t).slice(-5)}`).join('、');
const ecoSpan = w => `${tw(w.from).slice(-11)}～${tw(w.until).slice(-11)}`;
const ecoEmb = (title, color, desc, fields, footer) => ({ embeds: [{ title, color, ...(desc ? { description: desc } : {}), fields: fields.filter(Boolean), footer: { text: footer }, timestamp: new Date().toISOString() }] });
const ecoFv = e => [e.forecast ? `預測 ${e.forecast}` : '', e.previous ? `前值 ${e.previous}` : ''].filter(Boolean).join('　');
const ecoF = e => xF(`🇺🇸 ${e.zh || e.title}`, `${tw(e.t).slice(-5)}${ecoFv(e) ? '　' + ecoFv(e) : ''}`, false);
function ecoDayTick() {                               // 有數據的日子早上先預告；開始停單、恢復開單時各通知一次
  const now = Date.now(), B = ecoBlockInfo(now), day = twDay(now);
  if (ST.ecoDay !== day && ecoToday(now).length) {      // 📦 數據通知都用卡片（2026-12-15 擁有者覺得文字太雜）
    ST.ecoDay = day; dirty = true; const W = ecoNext(now);
    dcAll(ecoEmb(`📅 今天（${day.slice(5).replace('-', '/')}）有美國重要數據`, 0xf59e0b, '', [...ecoToday(now).map(e => ecoF(e)), W ? xF('⏸ 停單時段', ecoSpan(W), false) : null], '公布前後各 4 小時自動交易不開新單・🔮 仙人指路照常'), N => N.enabled);
  }
  if (B && !ST.ecoUntil) { ST.ecoUntil = B.until; dirty = true; dcAll(ecoEmb('⏸ 數據公布前 4 小時・暫停開新單', 0x64748b, '', [xF('數據', B.list.map(e => `${tw(e.t).slice(-5)}　${e.zh || e.title}`).join('\n'), false), xF('▶️ 恢復', tw(B.until).slice(-11))], '已經開著的單照常管理・🔮 仙人指路照常開單'), N => N.enabled); }
  else if (B && ST.ecoUntil !== B.until) { ST.ecoUntil = B.until; dirty = true; }
  else if (!B && ST.ecoUntil) { ST.ecoUntil = 0; dirty = true; dcAll(ecoEmb('▶️ 數據公布已過 4 小時・恢復開新單', 0x22c55e, '', [], '自動交易照常運作'), N => N.enabled); }
}
setInterval(ecoDayTick, 60000); setTimeout(ecoDayTick, 90000);
const toolOkUid = uid => { if (SP_ONLY) return true; uid = String(uid).replace(/~sim$/, ''); return uid === ownerUid() || ST.tool.grants.includes(uid); };   // 模擬盤跟本人一樣   // 🗡 有特級咒具權限
/* 🚫 Bitunix 不開放 API 下單的幣（錯誤 710002：This trading pair does not currently support trading via OpenAPI，例如 SOXL 這類美股代幣）
   第一次下單被拒就記到硬碟，7 天內真實帳號和模擬盤都不再下單（模擬盤也略過，績效才跟真實帳號對得上）；7 天後再試一次，看 Bitunix 有沒有開放 */
const POS_GONE_RE = /找不到這筆持倉|找不到要平的持倉|position\s+not\s+exist|\b30004\b/i;   // 倉位已經不在（Bitunix 回 30004 Position not exist）：交易所的止損先觸發、或手動平掉了 → 去確認、結案，不要一直重試
const API_NO_RE = /710002|not\s+currently\s+support\s+trading\s+via\s+open\s*api/i, API_NO_FILE = path.join(DATA_DIR, 'api-no.json');
let API_NO = {}; try { API_NO = JSON.parse(fs.readFileSync(API_NO_FILE, 'utf8')) || {}; } catch (e) {}
const apiNo = s => API_NO[s] > 0 && Date.now() - API_NO[s] < 7 * 24 * HOUR;
function apiNoAdd(s) { API_NO[s] = Date.now(); try { fs.writeFileSync(API_NO_FILE, JSON.stringify(API_NO)); } catch (e) {} }
// 📈 股票永續合約（例如 SNDKUSDT）：每個 Bitunix 帳號要自己在 App／網頁版簽署協議才能交易，沒簽的帳號下單會回 710003。
//    這是「帳號」的問題，不是幣的問題（有簽的人照樣能下），所以只記在那個帳號底下：24 小時內這個帳號的這個幣自動略過，之後再試一次（簽好了就恢復）
const STOCK_NO_RE = /710003|stock\s+perpetual\s+trading\s+permissions?\s+not\s+activated/i;
const STOCK_HOW = '打開 Bitunix App（先更新到最新版）或 Bitunix 網頁版，進入這個幣的合約交易頁面，照畫面提示簽署「股票永續合約」協議開通權限';
const stockNo = (X, s) => { const m = X.A.bx.stkNo; return !!(m && m[s] > 0 && Date.now() - m[s] < 24 * HOUR); };
async function ltOpen(X, c) {
  const C = X.A.lt, K = X.A.bx, LT = X.LT, BX = X.BX, sp = c.src === 'tool', k8 = c.src === 'srx';   // k8：🔮 仙人指路
  let M = sp ? C.spMargin || C.margin : C.margin; const LV = k8 ? C.lev : sp ? C.spLev || C.lev : C.lev, BUD = k8 ? C.srxCap : sp ? C.spBudget : C.budget, NM = k8 ? '仙人指路' : sp ? '特級交易' : '自動交易';   // 🗡 特級交易用自己的設定（先替換再插入，避免這行也被換掉）   // sp：🗡 特級交易（特級咒具的訊號）
  const skip = (why, once) => {                         // ⏭️ 不下單的原因：一般交易寫在持倉區；🗡 特級交易另外發 Discord；🔮 仙人指路發 Discord
    LT.msg = why; if (k8) { (LT.srxSkip = LT.srxSkip || []).unshift({ t: Date.now(), sym: c.sym, dir: c.dir, why }); if (LT.srxSkip.length > 20) LT.srxSkip.length = 20; dcX(X, `⏭️ **🔮 仙人指路沒有下單** ${c.dir > 0 ? '🟢 做多' : '🔴 做空'} **${mdEsc(c.sym)}**：${why}`); return; }
    if (!sp) return;
    (LT.spSkip = LT.spSkip || []).unshift({ t: Date.now(), sym: c.sym, dir: c.dir, ty: c.ttype || '', why }); if (LT.spSkip.length > 20) LT.spSkip.length = 20;
    if (once) { const d = new Date(Date.now() + TZ).toISOString().slice(0, 10); if (LT.spOnce === d + once) return; LT.spOnce = d + once; }
    dcX(X, `⏭️ **🗡 特級交易沒有下單** ${c.dir > 0 ? '🟢 做多' : '🔴 做空'} **${mdEsc(c.sym)}**：${why}`);
  };
  if (SP_ONLY && !sp && !k8) return;                   // 🗡 特級專用版：一般交易不開單（🔮 仙人指路放行）
  if (billLocked(X.uid)) return skip('方案到期，請續費');   // 💳 月費到期：不開新單
  if (refLocked(X.uid)) return skip(refLockMsg(X.uid));   // 🎟 邀請碼還沒通過／被撤銷：不開新單
  if (!(k8 ? C.srxOn && srxUnlocked(X.uid) : sp ? C.sp && toolOkUid(X.uid) : C.on) || !hasKey(X)) return;   // 🔮 仙人指路：要開啟且已解鎖
  if (k8 && srxTradfi(c.sym) && usClosed()) return skip(`${c.sym.replace(/USDT$/, '')} 是美股／黃金這類非加密幣：美國假日（${usClosed()}）一律不開單`);
  if (k8) { const v = await srxBtcNow(c.sym).catch(() => null); c.btcC = v; if (v != null && v >= SRX_BTCMAX) return skip(`最近 24 小時跟 BTC 走勢相似度 ${v}%（${SRX_BTCMAX}% 以上），太跟著 BTC 走，不下單`); }   // 🔮 BTC 相似度太高不開
  if (LT.busy.has(c.sym)) return skip('同一個幣正在下單中（另一個訊號剛好同時出現），這次略過');
  if (!sp && C.btcF && c.btcPass === false) return skip(`${c.sym} 沒過 BTC 方向過濾（${c.abN} 項，需要 ${c.btcNeed} 項），不下單`);
  if (!k8) { const B = ecoBlockInfo(); if (B) return skip(`美國重要數據（${ecoNames(B.list)}）前後 4 小時不開新單，${tw(B.until).slice(-11)} 恢復`, 'eco'); }
  LT.busy.add(c.sym); (LT.opening = LT.opening || {})[c.sym] = Date.now();   // 下單中：對帳時不要把這筆當成「沒被記到的單」接回去
  try {
    if (k8) { const mo = C.srxMaxOpen || 0; if (mo && ltOpenTrades(X).filter(t => t.src === 'srx').length >= mo) return skip(`🔮 仙人指路已達最多同時持倉 ${mo} 筆，${c.sym} 這次不下單`); }
    else if (C.maxOpen && ltOpenTrades(X).length >= C.maxOpen) return skip(`已達最多同時持倉 ${C.maxOpen} 筆，${c.sym} 這次不下單`);
    if (BX.pos.some(p => p.sym === c.sym && p.dir === c.dir) || ltOpenTrades(X).some(t => t.sym === c.sym && t.dir === c.dir)) { const own = ltOpenTrades(X).find(t => t.sym === c.sym && t.dir === c.dir); return skip(`這個幣已經有${c.dir > 0 ? '多單' : '空單'}（${own ? (own.src === 'tool' ? '特級交易的單' : '一般自動單') : '手動單'}），同方向不加碼`); }   // 這個幣已經有同方向的倉位：不加碼（雙向持倉下會被交易所合成一個倉位，分不清是誰的）
    { const opp = BX.pos.filter(p => p.sym === c.sym && p.dir !== c.dir), oppT = ltOpenTrades(X).some(t => t.sym === c.sym && t.dir !== c.dir);
      if (opp.length || oppT) {                        // 有反方向的倉位（另一套系統的單或手動單）：只有「雙向持倉」才能多空雙開，單向持倉下反方向的單會把原本的倉位抵銷掉
        const hedge = opp.length > 0 && opp.every(p => String(p.pmode || '').toUpperCase() === 'HEDGE');
        if (!hedge) return skip(`${c.sym} 已經有反方向的倉位，帳戶${opp.length ? '是單向持倉' : '的持倉模式還讀不到'}，不能多空雙開，這次不下單（要雙開請到 Bitunix 改成「雙向持倉」）`);
      }
    }
    const pr = await ltPair(c.sym);
    if (!pr) return skip(`Bitunix 沒有 ${c.sym}，略過`);
    if (pr.symbolStatus !== 'OPEN') return skip(`${c.sym} 在 Bitunix 暫停交易，略過`);
    if (apiNo(c.sym)) return skip(`${c.sym} 是 Bitunix 不開放 API 下單的幣（只能在 App 手動交易），自動交易略過`, 'api' + c.sym);
    if (stockNo(X, c.sym)) return skip(`${c.sym} 是股票永續合約，你的 Bitunix 帳號還沒開通股票永續交易權限，這次略過（開通方法：${STOCK_HOW}）`, 'stk' + c.sym);
    const px = PX.map[c.sym] || c.last; let lev = Math.max(1, Math.min(LV, +pr.maxLeverage || LV)), levCut = '';
    const slm = k8 ? srxSlmOf(C) : '06';                 // 🔮 自己選的止損：守 0.6／K8 影線
    if (k8) {                                            // 🔮 仙人指路：槓桿一律下該幣種最大，改用「調低保證金」把打到止損的虧損壓到設定的最多虧 X（止損金額固定，只有點位跟著選的止損變）
      lev = Math.max(1, +pr.maxLeverage || LV);
      if (!(px > 0) || !(c.sl > 0) || c.dir * (px - c.sl) <= 0) return skip(`${c.sym} 現價 ${fpx(px)} 已經超過 K8 止損 ${fpx(c.sl)}，不下單`);
      const eqBase = C.srxCap > 0 ? C.srxCap : bxEquity(X), maxLossU = C.srxUnit === 'pct' ? eqBase * (+C.srxMax || 0) / 100 : (+C.srxMax || 0);
      if (!(maxLossU > 0)) return skip('還沒設定「每筆最多虧多少」，先到設定填好再開仙人指路');
      const dist = Math.abs(px - srxSlPx(slm, px, c.sl)) / px; M = maxLossU / (lev * dist);   // 用「實際止損」的距離算倉位：0.6 比較近 → 倉位比較大，打到止損一樣虧 maxLossU
      levCut = `🔮 ${mdEsc(c.sym)} ${srxSlName(slm)}離現價 ${(dist * 100).toFixed(2)}%，用最大 ${lev}x、保證金約 ${M.toFixed(2)}U，打到止損最多虧約 ${maxLossU.toFixed(2)}U`;
    }
    if (sp && c.sl > 0 && px > 0) {                     // 🛡 單筆最大虧損（預設 400%）：止損點位不變，只按比例調低槓桿——例如打到止損會虧 500% → 槓桿 × 4/5（無條件捨去成整數）
      const ML = C.spMaxL == null ? 400 : +C.spMaxL, dist = Math.abs(px - c.sl) / px;
      if (ML > 0 && dist > 0 && dist * lev * 100 > ML) {
        const cap = Math.floor(ML / 100 / dist);
        if (cap < 1) return skip(`${c.sym} 止損離現價 ${(dist * 100).toFixed(1)}%，就算用 1x 打到止損也會虧保證金的 ${(dist * 100).toFixed(0)}%，超過單筆最大虧損 ${ML}%，不下單`);
        levCut = `🛡 ${mdEsc(c.sym)} 止損離現價 ${(dist * 100).toFixed(2)}%，用 ${lev}x 打到止損會虧保證金的 ${(dist * lev * 100).toFixed(0)}%，這筆改用 **${cap}x**（最多虧約 ${(dist * cap * 100).toFixed(0)}%）`;
        lev = cap;
      }
    }
    if (BX.acct && BX.acct.avail < M * 1.2) return skip(`可用餘額不足（${BX.acct.avail.toFixed(2)}U），${c.sym} 不下單`);
    if (k8) {                                            // 🔮 仙人指路：總資金上限＝已用保證金（只算仙人指路的單）＋這筆不超過 srxCap
      if (C.srxCap > 0) { const used = ltOpenTrades(X).filter(t => t.src === 'srx').reduce((s, t) => s + (t.margin || 0), 0); if (used + M > C.srxCap) return skip(`🔮 仙人指路資金上限 ${C.srxCap}U 不夠（已用 ${used.toFixed(1)}U、這筆要 ${M.toFixed(1)}U）`); }
    }
    else if (BUD > 0) {                                // 只用你設定的投入資金，不碰帳戶裡其他的錢
      const B = sp ? ltSpEq(X) : ltBudEq(X);
      if (B.eq <= 0) { if (sp) C.sp = false; else C.on = false; LT.pause = { t: Date.now(), why: `${sp ? '特級交易的' : ''}投入資金用完` }; touchLT(X); dcX(X, `🛑 **${sp ? '🗡 特級交易的' : ''}投入資金 ${BUD}U 已經用完**（目前 ${B.eq.toFixed(2)}U），${NM}已暫停`); return; }
      if (B.free < M * 1.2) return skip(`投入資金剩 ${B.free.toFixed(2)}U 可用（設定 ${BUD}U），${c.sym} 不下單`);
    }
    if (!k8) { const ov = ltOver(X); if (ov) return skip(`資金分配超過：${ov}，請到「☰ 選單 → 設定」調低投入資金，${c.sym} 不下單`, 'over'); }
    const qty = fl(M * lev / px, +pr.basePrecision || 0);
    if (!(qty > 0) || qty < +pr.minTradeVolume) { LT.msg = `${c.sym} 用 ${M}U×${lev}x 買不到最小下單量（${pr.minTradeVolume}），略過`; dcX(X, `⏭️ ${mdEsc(c.sym)} 下單量太小，略過（最小 ${pr.minTradeVolume}，需要的保證金比 ${M}U 多）`); return; }
    const key = C.mode + lev;
    if (LT.lev[c.sym] !== key) {
      await bxPost('/api/v1/futures/account/change_margin_mode', { marginMode: C.mode, symbol: c.sym, marginCoin: 'USDT' }, K).catch(() => {});
      await bxPost('/api/v1/futures/account/change_leverage', { symbol: c.sym, leverage: lev, marginCoin: 'USDT' }, K);
      LT.lev[c.sym] = key;
    }
    // 失敗線用「設定的槓桿」換算價格（例如 100x、−250% ＝ 價格反向 2.5%）；幣只支援 50x 時實際虧損是 −125%，但跟訊號模擬同一個價格出場
    const T = sp ? TS(X) : k8 ? TSX(X) : TT(X), pSL = (sp || k8) && c.sl > 0, qp = +pr.quotePrecision || 4;   // 🗡 FVG／OB、🔮 仙人指路 K8：止損＝影線價格，止盈 1:1＋套保跟蹤
    if (pSL && c.dir * (px - c.sl) <= 0) return skip(`${c.sym} 現價 ${fpx(px)} 已經超過止損 ${fpx(c.sl)}，不下單`);
    const slPx = pSL ? (k8 ? srxSlPx(slm, px, c.sl) : c.sl) : px * (1 - c.dir * T.sl / 100 / LV);   // 🔮 仙人指路：交易所止損直接掛選的止損（0.6 或 K8 影線）
    const base = { symbol: c.sym, qty: String(qty), side: c.dir > 0 ? 'BUY' : 'SELL', tradeSide: 'OPEN', orderType: 'MARKET', clientId: 'q' + Date.now().toString(36) }, t0 = Date.now();
    let o, exSL = true;
    try { o = await bxPost('/api/v1/futures/trade/place_order', { ...base, slPrice: pxStr(slPx, qp), slStopType: 'MARK_PRICE', slOrderType: 'MARKET' }, K); }
    catch (e) {                                       // 帶止損失敗就改成不帶，止損改由伺服器監控
      if (!/sl|stop|price/i.test(e.message)) throw e;
      exSL = false; o = await bxPost('/api/v1/futures/trade/place_order', base, K);
    }
    let p = null;                                      // 交易所處理需要時間：最多重試 6 次（約 9 秒）拿到這筆倉位的編號，沒有編號伺服器就管不到它
    const tk = X.A.ltTrades.filter(x => x.status === 'open' && x.positionId).map(x => x.positionId);   // 🔒 分倉模式：同幣同方向可能有你剛手動開的倉位 → 只認「沒被管理、在這張單之後才開、數量最接近」的那一筆
    for (let k = 0; k < 6 && !p; k++) {
      await sleep(1500); const ps = await bxGet('/api/v1/futures/position/get_pending_positions', { symbol: c.sym }, K).catch(() => []);
      const cand = (ps || []).filter(x => sideDir(x.side) === c.dir && !tk.includes(String(x.positionId)) && !(msT(num(x.ctime)) > 0 && msT(num(x.ctime)) < t0 - 5000));
      cand.sort((a, b) => Math.abs(num(a.qty) - qty) - Math.abs(num(b.qty) - qty)); p = cand[0] || null;
    }
    if (!p) log('開倉後查不到倉位編號，之後對帳時再認領', X.uid, c.sym);
    const t = {
      id: 'lt-' + Date.now(), sym: c.sym, dir: c.dir, card: c.id, abN: c.abN, et: Date.now(), lev,
      entry: p ? num(p.avgOpenPrice) : px, qty: p ? num(p.qty) : qty, qty0: p ? num(p.qty) : qty, margin: p ? num(p.margin) : M, m0: p ? num(p.margin) || M : M,
      positionId: p ? String(p.positionId) : '', orderId: o && o.orderId, status: 'open', ruleLev: k8 ? lev : LV, src: sp ? 'tool' : k8 ? 'srx' : '', ttype: c.ttype || '', tpair: c.tpair || '',
      flowMs: (() => { const k = ST.cards.find(x => x.id === c.id) || c; const s = k.brkAt || k.touchAt || k.t || 0; return s > 0 ? Date.now() - s : 0; })(),   // ⏳ 流程時間：第一步（結構 CHoCH/BOS）到進場
      btcUp: (() => { try { return btcNow().d; } catch (e) { return 0; } })(),   // 🌊 進場當下 BTC 方向（1 漲 / -1 跌 / 0 盤整），之後看順勢逆勢
      ...(pSL ? { pSl: k8 ? slPx : c.sl, ...(k8 ? { sl0: c.sl, sl6: slm === '06' ? 1 : 0, slm } : {}), pTp: (p ? num(p.avgOpenPrice) : px) + (k8 ? SRX_TPL[0][0] : 1) * ((p ? num(p.avgOpenPrice) : px) - c.sl) } : {}), ...(k8 ? { tpN: 0, tplV: SRX_TPLV, ...(c.btcC != null ? { btcC: c.btcC } : {}) } : {}),   // 🔮 仙人指路：pTp＝下一批止盈價（第一批）；btcC＝進場時 BTC 相似度
      realized: 0, fee: p ? num(p.fee) : 0, funding: 0, closes: [], locked: false, fav: 0, adv: 0, exSL, prec: +pr.basePrecision || 0, minQty: +pr.minTradeVolume || 0
    };
    if (t.positionId) X.A.ltTrades = X.A.ltTrades.filter(o => !(o.status === 'open' && o.found && o.positionId === t.positionId));   // 同一筆倉位如果已經被「自動接回」，以這筆開倉紀錄為準，不要變成兩筆
    X.A.ltTrades.unshift(t); X.A.ltTrades = X.A.ltTrades.slice(0, 2000); touchLT(X);
    if (exSL && t.positionId) ltOwnSl(X, t, t0).catch(() => {});   // 🔒 趁現在（你還來不及手動加單）把機器人自己的止損單編號記下來，之後套保只認這幾張
    if (API_NO[c.sym]) { delete API_NO[c.sym]; try { fs.writeFileSync(API_NO_FILE, JSON.stringify(API_NO)); } catch (e) {} log('解除 API 封鎖', c.sym); }   // 之前被擋、現在開得了 → 不用等 7 天
    if (K.stkNo && K.stkNo[c.sym]) { delete K.stkNo[c.sym]; dirty = true; }   // 📈 股票永續權限開通了：清掉略過紀錄
    log('自動開倉', X.uid, c.sym, c.dir > 0 ? '做多' : '做空', qty, '@', t.entry);
    if (pSL) { dcX(X, `${k8 ? '🔮 **仙人指路開倉**（' + (c.tpair === 'A' ? '18D→日' : '日→3H') + ' K8）\n' : ''}${c.dir > 0 ? '🟢' : '🔴'} **${mdEsc(c.sym)}** 已下單・${c.dir > 0 ? '做多' : '做空'}・${lev}x${levCut ? '\n' + levCut : ''}${exSL ? (k8 ? `\n${slm === 'k8' ? `K8 影線止損：${fpx(t.pSl)}` : `止損守 0.6：${fpx(t.pSl)}（K8 ${c.dir > 0 ? '最低' : '最高'} ${fpx(t.sl0)}）`}\n分批止盈：${SRX_TPL.map(([r, f], i) => `${r}R（${srxTpPx(t, i) > 0 ? fpx(srxTpPx(t, i)) : '價格到不了'}）出 ${Math.round(f * 100)}%`).join('、')}\n18D 出現${c.dir > 0 ? '黑吞' : '紅吞'}就全數出場` : `\n止損 ${fpx(t.pSl)}（訊號的 SL）、到 1:1（${fpx(t.pTp)}）先平 ${T.tpCut == null ? 100 : T.tpCut}%，價格每走 1% 套保一次（第 1 次保本）`) : `\n🚨 交易所止損沒掛上，改由機器人到 ${fpx(t.pSl)} 出場`}`); return; }
    dcX(X, `${sp ? `🗡 **特級交易開倉**（${c.tpair === 'h4' ? '4H→15 分' : '1H→5 分'}）` : '🤖 **自動開倉**'} ${c.dir > 0 ? '🟢 做多' : '🔴 做空'} **${mdEsc(c.sym)}**\n成交價 ${fpx(t.entry)}・${lev}x 全倉・數量 ${t.qty}・保證金約 ${t.margin.toFixed(2)}U\n${exSL ? `交易所止損 ${fpx(slPx)}（−${pctK(T.sl, lev / LV)}%）` : '⚠️ 交易所止損沒設成功，改由伺服器監控'}\n出場規則：浮盈 **+${pctK(T.tp, lev / LV)}%** 開始鎖利、浮虧 **−${pctK(T.sl, lev / LV)}%** 停損${lev !== LV ? `\n-# 這個幣最高 ${lev}x，你設 ${LV}x：停利停損按 ${lev}÷${LV} 縮小（你的 +${T.tp}%／−${T.sl}%），出場價格不變` : ''}`);
  } catch (e) {
    if (API_NO_RE.test(e.message)) {                   // 🚫 Bitunix 不開放 API 下單的幣（美股代幣等）：記起來，之後真實帳號和模擬盤都略過
      apiNoAdd(c.sym); LT.msg = `${c.sym} 不開放 API 下單，之後自動略過`; log(X.uid, LT.msg);
      dcX(X, `⏭️ **${mdEsc(c.sym)} 不能自動下單**：Bitunix 不開放這個幣用 API 交易（只能在 App 手動下單），之後這個幣的訊號會自動略過，模擬盤也一起略過`); return;
    }
    if (STOCK_NO_RE.test(e.message)) {                 // 📈 這個帳號還沒開通股票永續合約：記在這個帳號底下，24 小時內這個幣略過，不會一直失敗、一直通知
      (K.stkNo = K.stkNo || {})[c.sym] = Date.now(); dirty = true;
      LT.msg = `${c.sym} 沒下單：你的 Bitunix 帳號還沒開通股票永續合約交易權限`; log(X.uid, LT.msg);
      dcX(X, `📈 **${mdEsc(c.sym)} 沒下單：你的 Bitunix 帳號還沒開通「股票永續合約」交易權限**\n${STOCK_HOW}。\n開通之前，這個幣的訊號 24 小時內會自動略過；之後會再試一次，開通了就會恢復正常下單`);
      const d = new Date(Date.now() + TZ).toISOString().slice(0, 10);   // 告訴擁有者是誰沒開通（每個帳號一天最多一次）
      if (!X.sim && X.uid !== ownerUid() && LT.stkOwnDay !== d) { LT.stkOwnDay = d; dcX(ctx(ownerUid()), `📈 **用戶 ${mdEsc(X.uid)} 還沒開通 Bitunix 股票永續合約**，${mdEsc(c.sym)} 沒下單成功\n-# 請提醒他到 Bitunix App（更新到最新版）或網頁版簽署股票永續協議`); }
      return;
    }
    LT.msg = `${c.sym} 自動下單失敗：${e.message}`; log(X.uid, LT.msg); dcX(X, `❗ **自動下單失敗** ${mdEsc(c.sym)}：${mdEsc(e.message)}`); }
  finally { LT.busy.delete(c.sym); }
}
// 🛡 把交易所上這筆單的止損改到指定價格（特級交易套保用）；改失敗沒關係，伺服器還是會照這個價格平倉
/* 以前的問題：開倉時帶的止損在 Bitunix 是「分批止盈止損」單，舊程式卻只去改「持倉止盈止損」；改不到就新掛一張，
   而且不管成功失敗都照樣發「止損移到…保本」，實際上交易所可能根本沒有新的止損（HYPE 就是這樣）。
   現在：① 先找這筆倉位現有的止損單，直接改它 ② 改不了再依序試「持倉止損」「分批止損」新掛 ③ 再查一次交易所，確定新價格真的在上面
   ④ 確定之後才取消舊的止損單 ⑤ 結果寫進通知；失敗的話每分鐘自動重試，伺服器也會照新價格幫你平倉 */
async function ltOwnSl(X, t, t0) {                    // 開倉後記下機器人自己的止損單：有倉位編號＝同一筆；沒有編號＝數量一樣、在這張單送出之後建立
  await sleep(1500);
  const L = await bxGet('/api/v1/futures/tpsl/get_pending_orders', { symbol: t.sym, positionId: t.positionId, limit: 50 }, X.A.bx);
  const A = Array.isArray(L) ? L : (L && (L.orderList || L.list)) || [], q0 = t.qty0 || t.qty;
  const ids = A.filter(o => +o.slPrice > 0 && (() => { const pid = String(o.positionId || ''); if (pid && pid !== '0') return pid === String(t.positionId); const q = +o.slQty || 0, ct = msT(num(o.ctime)); return Math.abs(q - q0) <= Math.max(1e-9, q0 * 1e-6) && ct >= t0 - 5000 && ct <= t0 + 60000; })()).map(o => String(o.id));
  if (ids.length) { t.slOids = ids; touchLT(X); }
}
/* 🔮 仙人指路分批止盈掛到交易所（2026-12-15）：伺服器當機、更新、斷線時，到價一樣會在交易所出場。
   還沒出的每一批各掛一張「只帶止盈」的單（數量＝那一批）；機器人看倉位數量變少就知道哪一批成交了。
   掛不上去（幣太小、交易所不給）就照舊由機器人到價平倉 */
const srxTpOrders = async (X, t) => { const L = await bxGet('/api/v1/futures/tpsl/get_pending_orders', { symbol: t.sym, positionId: t.positionId, limit: 50 }, X.A.bx); const A = Array.isArray(L) ? L : (L && (L.orderList || L.list)) || []; return A.filter(o => +o.tpPrice > 0 && !(+o.slPrice > 0)); };
async function srxTpCancel(X, t) {                       // 把機器人掛的止盈單全部取消（改回機器人自己出場、或這筆已經結束）
  const ids = new Set((t.tpOids || []).map(String)); t.tpOids = []; t.exTP = false; touchLT(X);
  if (!ids.size) return;
  const L = await srxTpOrders(X, t).catch(() => []);
  for (const o of L) if (ids.has(String(o.id))) await bxPost('/api/v1/futures/tpsl/cancel_order', { symbol: t.sym, orderId: String(o.id) }, X.A.bx).catch(() => {});
}
async function srxPlaceTps(X, t) {
  const p = X.BX.pos.find(x => x.id === t.positionId), N = t.tpN || 0; if (!p || !(p.qty > 0) || N >= SRX_TPL.length) return;
  const pr = await ltPair(t.sym).catch(() => null), prec = pr ? +pr.basePrecision || 0 : t.prec || 0, minQ = pr ? +pr.minTradeVolume || 0 : t.minQty || 0, qp = pr ? +pr.quotePrecision || 4 : 6;
  const left = SRX_TPL.slice(N).reduce((s, x) => s + x[1], 0), Q = []; let used = 0;
  for (let i = N; i < SRX_TPL.length; i++) { const q = i === SRX_TPL.length - 1 ? fl(p.qty - used, prec) : fl(p.qty * SRX_TPL[i][1] / left, prec); used += q; Q.push([i, q, srxTpPx(t, i)]); }
  if (Q.some(([, q, px]) => !(q > 0) || q < minQ || !(px > 0))) { t.tpNote = '數量太小或價格到不了，由機器人到價出場'; touchLT(X); return; }
  const ok = [];
  try {
    for (const [i, q, px] of Q) { await bxPost('/api/v1/futures/tpsl/place_order', { symbol: t.sym, positionId: t.positionId, tpPrice: pxStr(px, qp), tpStopType: 'LAST_PRICE', tpOrderType: 'MARKET', tpQty: String(q) }, X.A.bx); ok.push([i, q, px]); await sleep(300); }
    await sleep(800); const L = await srxTpOrders(X, t);
    const ids = ok.map(([, q, px]) => { const o = L.find(o => Math.abs(+o.tpPrice - +pxStr(px, qp)) <= Math.pow(10, -qp) / 2 + 1e-12); return o ? String(o.id) : ''; });
    if (ids.some(x => !x)) throw new Error('送出了但交易所上看不到止盈單');
    Object.assign(t, { tpOids: ids, exTP: true, tpQ: Q.map(([i, q]) => [i, q]), tpNote: '' }); touchLT(X);
  } catch (e) {
    t.tpNote = `交易所止盈掛不上去（${e.message}），由機器人到價出場`; t.tpOids = ok.length ? (await srxTpOrders(X, t).catch(() => [])).map(o => String(o.id)) : []; await srxTpCancel(X, t); log('仙人指路止盈掛單失敗', X.uid, t.sym, e.message);
  }
}
async function ltSlPx(X, t, slPx) {
  const K = X.A.bx, pr = await ltPair(t.sym).catch(() => null), sp = pxStr(slPx, pr ? +pr.quotePrecision || 4 : 6), errs = [];
  const tick = Math.pow(10, -(pr ? +pr.quotePrecision || 4 : 6)), near = v => v > 0 && Math.abs(v - +sp) <= tick / 2 + 1e-12;   // 跟「送到交易所、照價格精度四捨五入之後」的價格比（以前跟沒四捨五入的比，永遠對不上 → 一直重掛）
  /* 🔒 只認機器人自己的止損單（2026-11-30 修正）：以前「沒有倉位編號」的止盈止損單也當成自己的 → 分倉模式下，同幣同方向你手動開的單（開倉時一起設的止盈止損）
        會被機器人改成套保價、或被取消，結果兩單一起出場。現在：有倉位編號＝只認自己這筆；沒有編號＝要「數量跟機器人這筆一樣、在機器人開倉前後 2 分鐘內建立」或之前已經認過的，才算機器人的 */
  const q0 = t.qty0 || t.qty, mine = o => {
    const pid = String(o.positionId || ''); if (pid && pid !== '0') return pid === String(t.positionId);
    if ((t.slOids || []).includes(String(o.id))) return true;
    if ((t.slOids || []).length) return false;          // 已經知道自己是哪幾張：其他沒編號的一律不碰
    const q = +o.slQty || +o.tpQty || 0, ct = msT(num(o.ctime));
    return q > 0 && Math.abs(q - q0) <= Math.max(1e-9, q0 * 1e-6) && ct > 0 && Math.abs(ct - t.et) <= 120000;
  };
  const list = async () => { const L = await bxGet('/api/v1/futures/tpsl/get_pending_orders', { symbol: t.sym, positionId: t.positionId, limit: 50 }, K); const A = Array.isArray(L) ? L : (L && (L.orderList || L.list)) || []; return A.filter(o => +o.slPrice > 0 && mine(o)); };
  t.slTry = Date.now(); t.slChk = true;
  let L = await list().catch(e => { errs.push('查止損單：' + e.message); return []; });
  const hadIt = L.some(o => near(+o.slPrice));
  if (!hadIt) {
    const cur = L[0], qty = String((cur && +cur.slQty) || t.qty);
    const tries = [
      ...(cur ? [['改現有止損單', '/api/v1/futures/tpsl/modify_order', { orderId: String(cur.id), slPrice: sp, slStopType: 'MARK_PRICE', slOrderType: 'MARKET', slQty: qty,
        ...(+cur.tpPrice > 0 ? { tpPrice: String(cur.tpPrice), tpStopType: cur.tpStopType || 'MARK_PRICE', tpOrderType: cur.tpOrderType || 'MARKET', tpQty: String(cur.tpQty || qty) } : {}) }]] : []),   // 同一張單上如果也有止盈，原樣帶回去，不會被改掉
      ['改持倉止損', '/api/v1/futures/tpsl/position/modify_order', { symbol: t.sym, positionId: t.positionId, slPrice: sp, slStopType: 'MARK_PRICE' }],
      ['新掛持倉止損', '/api/v1/futures/tpsl/position/place_order', { symbol: t.sym, positionId: t.positionId, slPrice: sp, slStopType: 'MARK_PRICE' }],
      ['新掛分批止損', '/api/v1/futures/tpsl/place_order', { symbol: t.sym, positionId: t.positionId, slPrice: sp, slStopType: 'MARK_PRICE', slOrderType: 'MARKET', slQty: String(t.qty) }],
    ];
    for (const [nm, path, body] of tries) {
      try { await bxPost(path, body, K); await sleep(700); L = await list().catch(() => L); if (L.some(o => near(+o.slPrice))) break; errs.push(nm + '：送出了但交易所上看不到'); }
      catch (e) { errs.push(nm + '：' + e.message); }
    }
  }
  const ok = L.some(o => near(+o.slPrice));
  const keep = L.find(o => near(+o.slPrice));
  if (ok) { t.slOids = [String(keep.id)]; for (const o of L) if (o !== keep && !(+o.tpPrice > 0)) await bxPost('/api/v1/futures/tpsl/cancel_order', { symbol: t.sym, orderId: String(o.id) }, K).catch(() => {}); }   // 確定新的在了，才取消「機器人自己」其他的止損單（帶著止盈的不取消）
  const api = !ok && errs.some(e => API_NO_RE.test(e));   // 🚫 Bitunix 不開放這個幣用 API 改止損：再試也沒用
  t.slPx = ok ? slPx : t.slPx; t.exSL = ok; t.slFail = ok ? 0 : api ? 99 : (t.slFail || 0) + 1; t.slErr = ok ? '' : errs.slice(-2).join('；'); touchLT(X);
  if (api) { t.apiNo = true; t.srvSL = true; }   // 🤖 交易所不給改止損：不封鎖這個幣，新的止損由機器人記住、到價送單平倉（開倉時的原始止損還在交易所上當保險）
  if (!ok) log('交易所止損移動失敗', X.uid, t.sym, sp, t.slErr);
  return { ok, err: t.slErr, fixed: ok && !hadIt, api };
}
// 🛡 把交易所上的止損改成目前設定的浮虧 %：先改「持倉止損」，沒有的話就新掛一張；舊的止損單取消掉
async function ltSyncSL(X, kind) {                     // kind：'n'＝只同步一般、'sp'＝只同步特級、不給＝全部（每筆照自己的規則）
  const K = X.A.bx, T = kind === 'sp' ? TS(X) : TT(X), ok = [], bad = [], skip = [];
  for (const t of ltOpenTrades(X)) {
    if (!t.positionId || (kind === 'sp' && t.src !== 'tool') || (kind === 'n' && t.src === 'tool') || t.pSl > 0) continue;   // FVG／OB 策略的單：止損是價格，不跟著設定改
    const T = TRule(X, t);
    const rl = t.ruleLev || t.lev, slPx = t.entry * (1 - t.dir * T.sl / 100 / rl), px = PX.map[t.sym];
    if (px > 0 && t.dir * (px - slPx) <= 0) { skip.push(t.sym); continue; }     // 現價已經超過新的止損：伺服器下一輪就會平倉，不用掛
    const pr = await ltPair(t.sym).catch(() => null), sp = pxStr(slPx, pr ? +pr.quotePrecision || 4 : 6);
    const body = { symbol: t.sym, positionId: t.positionId, slPrice: sp, slStopType: 'MARK_PRICE' };
    let oid = null;
    try { oid = (await bxPost('/api/v1/futures/tpsl/position/modify_order', body, K) || {}).orderId; }
    catch (e1) {
      try { oid = (await bxPost('/api/v1/futures/tpsl/position/place_order', body, K) || {}).orderId; }
      catch (e2) { bad.push(`${t.sym}（${e2.message}）`); continue; }
    }
    try {                                              // 其他價格不一樣的止損單取消，免得舊的比較近先觸發
      const L = await bxGet('/api/v1/futures/tpsl/get_pending_orders', { symbol: t.sym, positionId: t.positionId, limit: 20 }, K);
      for (const o of Array.isArray(L) ? L : []) if (o.slPrice && String(o.positionId || '') === String(t.positionId) && !(+o.tpPrice > 0) && String(o.id) !== String(oid) && Math.abs(+o.slPrice / slPx - 1) > 1e-6) await bxPost('/api/v1/futures/tpsl/cancel_order', { symbol: t.sym, orderId: String(o.id) }, K).catch(() => {});
    } catch (e) {}
    t.slPx = slPx; t.exSL = true; ok.push(t.sym);
    await sleep(250);
  }
  touchLT(X);
  if (ok.length || bad.length) dcX(X, `🛡 **${kind === 'sp' ? '🗡 特級交易的' : ''}交易所止損已改成 −${T.sl}%**（槓桿開不到 ${T.lev}x 的幣按比例縮小）：成功 ${ok.length} 筆${bad.length ? `，失敗 ${bad.length} 筆：${mdEsc(bad.join('、'))}` : ''}${skip.length ? `；${skip.join('、')} 已經超過新的止損，伺服器會直接平倉` : ''}\n-# 改失敗的單，伺服器還是會照 −${T.sl}% 幫你平倉`);
}
// 🔄 反手：手上有這個幣「反方向」的自動單 → 先市價平掉、確認倉位消失，再照新訊號開倉（手動單不動）
// 幣開不到你設定的槓桿：停利、停損、鎖利間距都按「實際槓桿 ÷ 設定槓桿」縮小（出場價格不變），通知裡顯示這筆單真正的報酬率
const rk = (t, rl) => (t.lev > 0 && rl > 0 ? t.lev / rl : 1);
const pctK = (v, k) => { const x = v * k; return Math.abs(x - Math.round(x)) < 0.05 ? String(Math.round(x)) : x.toFixed(1); };
async function ltFlipOpen(X, c) {
  if (SP_ONLY && c.src !== 'tool') return;
  const sp = c.src === 'tool', LT = X.LT, opp = ltOpenTrades(X).filter(t => t.sym === c.sym && t.dir !== c.dir && t.positionId && (sp ? t.src === 'tool' : t.src !== 'tool'));   // 🗡 特級只反手特級自己的單
  if (sp && !(X.A.lt.sp && toolOkUid(X.uid))) return;
  if (!opp.length) return ltOpen(X, c);
  if (!sp && X.A.lt.btcF && c.btcPass === false) { LT.msg = `${c.sym} 出現反方向訊號，但沒過 BTC 方向過濾，維持原本的單`; return; }
  if (ecoBlock()) { LT.msg = `${c.sym} 出現反方向訊號，但在美國重要數據前後 4 小時內，維持原本的單`; return; }
  if (LT.flip && LT.flip.has(c.sym)) return;
  (LT.flip = LT.flip || new Set()).add(c.sym);
  try {
    for (const t of opp) {
      t.closing = true;                                // 不讓每 3 秒的管理同時去平這一筆
      try { await ltClosePos(X, t.positionId, 1, 'flip'); }
      catch (e) { t.closing = false; dcX(X, `❗ **反手失敗** ${mdEsc(c.sym)}：原本的${t.dir > 0 ? '多單' : '空單'}平不掉（${mdEsc(e.message)}），不開新單`); return; }
    }
    const ids = new Set(opp.map(t => t.positionId)), still = () => X.BX.pos.some(p => ids.has(p.id)) || ltOpenTrades(X).some(t => ids.has(t.positionId));
    for (let i = 0; i < 8; i++) {                      // 等交易所確認「被反手的那幾筆」真的平掉了（最多約 12 秒）；雙開時這個幣可能還有另一套系統的倉位，不算
      await sleep(1500); await bxPollOne(X);
      if (!still()) break;
    }
    for (const t of opp) t.closing = false;
    if (X.BX.pos.some(p => ids.has(p.id))) { dcX(X, `❗ **反手**：${mdEsc(c.sym)} 原本的倉位還在，這次不開新單，請到交易所確認`); return; }
    if (X.BX.pos.some(p => p.sym === c.sym && p.dir === c.dir)) {   // 雙開時：這個幣已經有同方向的倉位（另一套系統或手動單），平掉就好，不再加開
      dcX(X, `🔄 **${c.src === 'tool' ? '🗡 特級交易' : ''}反手** ${mdEsc(c.sym)}：原本的${opp[0].dir > 0 ? '多單' : '空單'}已平倉；這個幣已經有${c.dir > 0 ? '多單' : '空單'}（另一套系統或手動單），不再加開`); return;
    }
    dcX(X, `🔄 **${c.src === 'tool' ? '🗡 特級交易' : ''}反手** ${mdEsc(c.sym)}：原本的${opp[0].dir > 0 ? '多單' : '空單'}已平倉，改${c.dir > 0 ? '做多' : '做空'}`);
    await ltOpen(X, c);
  } finally { LT.flip.delete(c.sym); }
}
// 平倉：pct＝1 全部（閃電平倉）；其他比例用市價平倉單
function closeBody(p, q) {
  return p.pmode === 'HEDGE'
    ? { symbol: p.sym, qty: String(q), side: p.dir > 0 ? 'BUY' : 'SELL', tradeSide: 'CLOSE', positionId: p.id, orderType: 'MARKET' }   // 官方文件：雙向持倉平多用 BUY＋CLOSE
    : { symbol: p.sym, qty: String(q), side: p.dir > 0 ? 'SELL' : 'BUY', orderType: 'MARKET', reduceOnly: true };
}
async function fullClose(X, p, onlyThis) {             // 三種方法依序試，前一種失敗才用下一種；onlyThis＝只能動這一筆（不用整個幣種全平，免得平到同幣種的手動單）
  const K = X.A.bx, errs = [];
  try { await bxPost('/api/v1/futures/trade/flash_close_position', { positionId: p.id }, K); return; } catch (e) { errs.push('閃電平倉：' + e.message); }
  // 「單幣全平」（close_all_position）已拿掉：會連同幣種的手動單一起平
  try { await bxPost('/api/v1/futures/trade/place_order', closeBody(p, p.qty), K); return; } catch (e) { errs.push('市價平倉：' + e.message); }
  throw new Error(errs.join('；'));
}
/* 📤 出場通知（精簡）：誰出場（交易所／機器人）、碰到什麼價、淨損益 */
function exitMsg(X, t, reason, net) {
  const U = `淨損益 **${net >= 0 ? '+' : '−'}${Math.abs(net).toFixed(2)}U**`, S = `**${mdEsc(t.sym)}**`;
  let why = reason, by = '機器人已出場';
  if (reason === 'exchange' || reason === 'liq') {         // 交易所那邊平掉的：看平倉價最接近哪一條線
    by = '交易所已出場'; const px = t.closePx || 0, L = [['lock', t.pLk], ['fail', t.pSl], ['win', t.pTp]].filter(x => x[1] > 0 && px > 0);
    if (reason !== 'liq' && L.length) { L.sort((a, b) => Math.abs(a[1] - px) - Math.abs(b[1] - px)); const [k, v] = L[0]; if (Math.abs(v - px) / v < 0.004 && !(k === 'lock' && !(t.pLk && t.dir * (t.pLk - t.pSl) > 0))) why = k; }
  }
  const lk = t.pLk > 0 ? fpx(t.pLk) : '';
  const head = { lock: t.src === 'srx' ? `🛡 ${S} 回到開倉價 ${lk}・🔮 仙人指路保本出場・${by}` : `🛡 ${S} 價格抵達套保價 ${lk}・${by}`, win: `🎯 ${S} 已止盈・${by === '交易所已出場' ? '交易所自動出場' : by}`, fail: `❌ ${S} 已止損・${by === '交易所已出場' ? '交易所自動出場' : by}`,
    timeout: `⏱ ${S} 持有到期・機器人已出場`, htf: `🔮 ${S} 18D 出現${t.dir > 0 ? '黑吞' : '紅吞'}・仙人指路全數出場`, manual: `🖐 ${S} 手動平倉`, all: `🛑 ${S} 一鍵平倉`, flip: `🔄 ${S} 反手平倉`, liq: `💥 ${S} 被強平`, exchange: `📤 ${S} 交易所平倉（或你在 App 平倉）` }[why] || `📤 ${S} 已出場`;
  return `${head}・${U}`;
}
async function ltClosePos(X, positionId, pct, reason) {
  const K = X.A.bx, p = X.BX.pos.find(x => x.id === positionId);
  if (!p) throw new Error('找不到這筆持倉，可能已經平倉了');
  const t = X.A.ltTrades.find(x => x.status === 'open' && x.positionId === positionId);
  if (t) { t.pendReason = reason; t.pendAt = Date.now(); }
  if (pct >= 0.999) { await fullClose(X, p, true); return 'full'; }   // 只平這一筆：分倉模式下同幣種可能還有你的手動單，不能用「單幣全平」
  const pr = await ltPair(p.sym), prec = pr ? +pr.basePrecision || 0 : (t ? t.prec : 0), minQ = pr ? +pr.minTradeVolume || 0 : 0;
  let q = fl(p.qty * pct, prec);
  if (!(q > 0) || q < minQ) throw new Error(`這個比例平倉數量太小（最少 ${minQ}）`);
  if (p.qty - q < minQ) { await fullClose(X, p, true); return 'full'; }
  await bxPost('/api/v1/futures/trade/place_order', closeBody(p, q), K);
  await sleep(1500);                                  // 安全檢查：倉位如果反而變大，代表方向錯了，立刻全平並暫停
  const ps = await bxGet('/api/v1/futures/position/get_pending_positions', { symbol: p.sym }, K).catch(() => null);
  const n = ps && ps.find(x => String(x.positionId) === positionId);
  if (n && num(n.qty) > p.qty + 1e-12) {
    await bxPost('/api/v1/futures/trade/flash_close_position', { positionId }, K).catch(() => {});
    X.A.lt.on = false; X.A.lt.sp = false; X.LT.pause = { t: Date.now(), why: `部分平倉異常（${p.sym}）` }; touchLT(X);
    dcX(X, `🚨 **部分平倉異常**：${mdEsc(p.sym)} 倉位變大，已全部平倉並暫停自動交易，請檢查交易所`);
    throw new Error('部分平倉後倉位變大，已緊急全部平倉並暫停自動交易');
  }
  return 'part';
}
// 每 3 秒：照規則管理每個帳號自動開的單（帳號之間互不影響，一個帳號出錯不會卡住其他帳號）
const hgEx = (t, lv) => `🛡 **${mdEsc(t.sym)}** 交易所已套保・套保價 ${fpx(lv)}`, hgBot = (t, lv, why) => `🛡 **${mdEsc(t.sym)}** 機器人鎖定套保・套保價 ${fpx(lv)}${why ? `（${why}）` : ''}`;
const srvSlMsg = (t, lv) => hgBot(t, lv, `交易所不給改，原本的止損 ${fpx(t.pSl)} 留著當保險`);
/* ⏪ 每 3 分鐘：回頭看過去 5 分鐘（伺服器停過的話從上次檢查開始，最多 2 小時）的 1 分 K，價格有沒有碰到「機器人平倉的價格」
   ——伺服器重啟、斷線、或插針太快 3 秒沒看到，都靠這個補上。碰到了就交給主迴圈立刻平倉；沒碰到不發任何通知 */
async function bxKl1m(sym, from) {
  try {
    const r = await fetch(`${BXAPI}/api/v1/futures/market/kline?symbol=${sym}&interval=1m&limit=200&startTime=${from}`, { signal: AbortSignal.timeout(10000) }).then(x => x.json());
    const L = Array.isArray(r && r.data) ? r.data : [];
    const B = L.map(x => ({ t: +(x.time ?? x.ts ?? x[0]), h: +(x.high ?? x.h ?? x[2]), l: +(x.low ?? x.l ?? x[3]) })).filter(b => b.t >= from - 60000 && b.h > 0 && b.l > 0);
    if (B.length) return B.sort((a, b) => a.t - b.t);
  } catch (e) {}
  const R = await toolKl(sym, '1m', 130, 0).catch(() => []);   // Bitunix 抓不到 → 用 Binance（有這個幣的話）
  return R.filter(b => b.t >= from - 60000);
}
async function ltCatchUp() {
  const now = Date.now();
  for (const X of allX()) for (const t of ltOpenTrades(X)) {
    if (!(t.pSl > 0) || !t.positionId || t.closing || t.cuWhy) continue;
    const from = Math.max(now - 2 * HOUR, t.et, Math.min(now - 5 * 60000, t.cuAt || now));
    const stop = t.pLk && t.dir * (t.pLk - t.pSl) > 0 ? t.pLk : t.pSl;
    const watchStop = !(stop === t.pSl && t.exSL) && !(t.exSL && t.slPx > 0 && Math.abs(t.slPx - stop) / stop < 1e-6);   // 交易所上已經掛著這個止損的，交易所自己會處理
    let B; try { B = await bxKl1m(t.sym, from); } catch (e) { continue; }
    t.cuAt = now; if (!B.length) continue;
    for (const b of B) {                                 // 照時間順序，先碰到哪個算哪個
      const hit = (t.dir > 0 ? b.l <= stop : b.h >= stop), win = t.src !== 'srx' && t.pTp > 0 && (t.dir > 0 ? b.h >= t.pTp : b.l <= t.pTp);   // 🔮 仙人指路是分批出場，不能在這裡一次全平
      if (watchStop && hit) { t.cuWhy = stop === t.pSl ? 'fail' : 'lock'; break; }
      if (win) { t.cuWhy = 'win'; break; }
    }
    if (t.cuWhy) { log('回頭檢查：碰到機器人平倉價', X.uid, t.sym, t.cuWhy); touchLT(X); }
  }
  if (allX().some(X => ltOpenTrades(X).some(t => t.cuWhy))) ltManage().catch(() => {});
}
setInterval(() => { ltCatchUp().catch(e => log('回頭檢查失敗', e.message)); }, 3 * 60000);
// 沒有 Bitunix 金鑰（刪掉了、或解不開）：讀不到交易所，也下不了單，不管理（不然會一直發「找不到這筆持倉」）
async function ltManage() { for (const X of allX()) { if (X.managing || !ltOpenTrades(X).length || !hasKey(X)) continue; X.managing = true; try { await ltManageX(X); } catch (e) { log('管理自動單失敗', X.uid, e.message); } finally { X.managing = false; } } }
async function ltManageX(X) {
  const now = Date.now();
  for (const t of ltOpenTrades(X)) {
    const T = TRule(X, t);                             // 🗡 特級交易用自己的停損、鎖利、持有天數
    const px = PX.map[t.sym]; if (!(px > 0) || !t.positionId || t.closing || (X.LT.flip && X.LT.flip.has(t.sym))) continue;
    const rl = t.ruleLev || t.lev;                     // 規則用的槓桿：新單＝你設定的槓桿（跟訊號模擬一致）；更新前開的舊單照原本的實際槓桿
    const roe = t.dir * (px / t.entry - 1) * rl * 100;
    t.cur = px; t.roe = roe; t.fav = Math.max(t.fav || 0, roe); t.adv = Math.min(t.adv || 0, roe);
    let why = '';
    if (t.pSl > 0 && t.src === 'srx') {                 // 🔮 仙人指路：止損守 0.6 不動（不套保），套框分批出場 10R／20R／50R，18D 吞噬全出（t.srxOut）
      const N = t.tpN || 0;
      if (t.sl6 && !t.pLk && !t.srvSL && (t.slFail || 0) > 0 && t.slFail < 30 && now - (t.slTry || 0) > 60000 && t.dir * (px - t.pSl) > 0)   // 止損改 0.6 時交易所沒改成功：每分鐘重試（最多 30 次）
        ltSlPx(X, t, t.pSl).then(r => { if (r.ok) dcX(X, `🔮 ${mdEsc(t.sym)} 交易所止損已改到 0.6（${fpx(t.pSl)}）`); else if (r.api || t.slFail >= 30) t.srvSL = true; }).catch(() => {});
      const r0 = Math.abs(t.entry - (t.sl0 || t.pSl));   // 🛡 保本：價格到 2.5R（R 照 K8 影線算，跟止盈一樣）→ 止損移到開倉價
      const hiR = r0 > 0 ? (t.fav || 0) / (rl * 100) * t.entry / r0 : 0;   // 開倉以來最多曾經跑到幾 R（手上的舊單：之前到過 2.5R、現在還在開倉價有利那邊的，也移到開倉價）
      if (!(t.pLk > 0) && r0 > 0 && (t.dir * (px - t.entry) >= SRX_BE * r0 || hiR >= SRX_BE && t.dir * (px - t.entry) > 0.002 * t.entry)) {
        t.pLk = t.entry; t.beAt = now; t.slNote = ''; touchLT(X);
        const head = `🛡 **🔮 仙人指路保本** ${mdEsc(t.sym)}（${t.dir > 0 ? '做多' : '做空'}）到 ${SRX_BE}R（${fpx(t.entry + t.dir * SRX_BE * r0)}），止損移到開倉價 **${fpx(t.entry)}**`;
        if (t.srvSL) { t.slNote = 'bot'; dcX(X, `${head}（交易所不給改，由機器人到價出場）`); }
        else ltSlPx(X, t, t.entry).then(r => { t.slNote = r.ok ? 'ex' : 'bot'; if (r.api) t.srvSL = true; dcX(X, `${head}${r.ok ? '（交易所止損已改）' : r.api ? '（交易所不給改，由機器人到價出場）' : '（交易所暫時改不了，每分鐘重試；機器人到價也會出場）'}`); })
          .catch(() => { t.slNote = 'bot'; dcX(X, `${head}（交易所暫時改不了，每分鐘重試；機器人到價也會出場）`); });
      } else if (t.pLk > 0 && t.slNote === 'bot' && !t.srvSL && (t.slFail || 0) > 0 && t.slFail < 30 && now - (t.slTry || 0) > 60000 && t.dir * (px - t.pLk) > 0)   // 保本沒改成功：每分鐘重試（最多 30 次）
        ltSlPx(X, t, t.pLk).then(r => { if (r.ok) { t.slNote = 'ex'; dcX(X, `🛡 ${mdEsc(t.sym)} 交易所止損已改到開倉價（${fpx(t.pLk)}）`); } else if (r.api || t.slFail >= 30) t.srvSL = true; }).catch(() => {});
      const ps = X.BX.pos.find(x => x.id === t.positionId);
      if (!ps && t.positionId && X.BX.at && now - X.BX.at < 60000 && now - t.et > 60000) {   // 交易所上已經沒有這筆倉位（通常是止損／保本先在交易所觸發了）：不要再掛止盈、分批出場，直接去交易所確認、結案
        if (now - (t.goneTry || 0) > 30000) { t.goneTry = now; ltGone(X, t).catch(() => {}); }
        continue;
      }
      if (ps && !t.exTP && !t.srxOut && N < SRX_TPL.length && (t.tpTries || 0) < 3 && now - (t.tpTry || 0) > 30 * 60000) {   // 🔮 止盈單還沒掛到交易所：掛上去（失敗 30 分鐘後再試，最多 3 次）
        t.tpTry = now; t.tpTries = (t.tpTries || 0) + 1; srxPlaceTps(X, t).then(() => { if (/數量太小/.test(t.tpNote || '')) t.tpTries = 9; }).catch(() => {});
      }
      if (t.exTP && ps && t.tpQ && ps.qty > 0) {          // 交易所的止盈單成交了幾批：看倉位剩多少
        const tol = Math.max(t.minQty || 0, (t.qty0 || ps.qty) * 0.005); let n2 = N;
        for (const [i] of t.tpQ) if (i >= N && ps.qty <= t.tpQ.filter(([j]) => j > i).reduce((s, [, q]) => s + q, 0) + tol) n2 = i + 1;
        if (n2 > N) {
          for (let i = N; i < n2; i++) { const [R, f] = SRX_TPL[i], nx = SRX_TPL[i + 1]; dcX(X, `🎯 **🔮 仙人指路分批止盈** ${mdEsc(t.sym)}（${t.lev}x）：到 ${R}R（${fpx(srxTpPx(t, i))}）出 ${Math.round(f * 100)}%（交易所止盈單成交）${nx ? `，下一批 ${nx[0]}R（${fpx(srxTpPx(t, i + 1))}）出 ${Math.round(nx[1] * 100)}%` : ''}`); }
          t.tpN = n2; t.pTp = srxTpPx(t, Math.min(n2, SRX_TPL.length - 1)); t.tpSeen = 0; touchLT(X); continue;
        }
      }
      const stop = t.pLk > 0 && t.dir * (t.pLk - t.pSl) > 0 ? t.pLk : t.pSl;
      if (t.dir * (px - stop) <= 0) why = stop === t.pSl ? 'fail' : 'lock';
      else if (t.srxOut) why = 'htf';
      else if (N < SRX_TPL.length && t.dir * (px - srxTpPx(t, N)) >= 0 && t.exTP) {   // 止盈單在交易所上：讓交易所成交；到價 90 秒還沒成交才改回機器人自己平
        if (!t.tpSeen) t.tpSeen = now;
        if (now - t.tpSeen > 90000) { t.closing = true; try { await srxTpCancel(X, t); dcX(X, `⚠️ ${mdEsc(t.sym)} 交易所止盈單到價 90 秒還沒成交，取消掉、改由機器人平倉`); } finally { t.closing = false; } }
        continue;
      }
      else if (N < SRX_TPL.length && t.dir * (px - srxTpPx(t, N)) >= 0) {
        const left = SRX_TPL.slice(N).reduce((s, x) => s + x[1], 0), frac = N === SRX_TPL.length - 1 ? 1 : SRX_TPL[N][1] / left;   // 這一批佔「剩下倉位」的比例
        if (frac >= 0.999) why = 'win';
        else {
          t.closing = true;
          try {
            const r = await ltClosePos(X, t.positionId, frac, 'tp_part'); t.tpN = N + 1; t.pTp = srxTpPx(t, N + 1); touchLT(X);
            const [R, f] = SRX_TPL[N], nx = SRX_TPL[N + 1];
            if (r === 'full') { t.pendReason = 'win'; dcX(X, `🎯 **🔮 仙人指路止盈** ${mdEsc(t.sym)} 到 ${R}R（剩餘數量太小，直接全平）`); }
            else dcX(X, `🎯 **🔮 仙人指路分批止盈** ${mdEsc(t.sym)}（${t.lev}x）：到 ${R}R（${fpx(srxTpPx(t, N))}）出 ${Math.round(f * 100)}%，下一批 ${nx[0]}R（${fpx(srxTpPx(t, N + 1))}）出 ${Math.round(nx[1] * 100)}%`);
          } catch (e) {
            if (POS_GONE_RE.test(e.message)) { if (now - (t.goneTry || 0) > 30000) { t.goneTry = now; ltGone(X, t).catch(() => {}); } }   // 倉位已經不在：不是止盈失敗，去交易所確認、結案，不發警告
            else if (!t.tpErrAt || now - t.tpErrAt > 5 * 60000) { t.tpErrAt = now; dcX(X, `⚠️ ${mdEsc(t.sym)} 分批止盈沒成功（${mdEsc(e.message)}），會再試`); }
          }
          t.closing = false; continue;
        }
      }
      if (why && t.exTP) srxTpCancel(X, t).catch(() => {});   // 要全部出場了：交易所上剩下的止盈單一起取消
    }
    else if (t.pSl > 0) {                               // 🗡 FVG／OB 策略：照價格止損、止盈 1:1；🛡 價格每往有利方向走 1%（100x＝+100%）就套保一次
      const k = Math.floor(t.dir * (px / t.entry - 1) * 100 + 1e-9);
      if (k >= 1) { const lv = t.entry * (1 + t.dir * (k - 1) / 100);
        if (!t.pLk || t.dir * (lv - t.pLk) > 0) { const first = !t.pLk; t.pLk = lv; t.lockLv = +((k - 1) * t.lev).toFixed(0); touchLT(X);
          t.slNote = '';
          if (t.srvSL) { t.slNote = 'bot'; dcX(X, hgBot(t, lv)); }
          else ltSlPx(X, t, lv).then(r => { t.slNote = r.ok ? 'ex' : 'bot'; dcX(X, r.ok ? hgEx(t, lv) : r.api ? srvSlMsg(t, lv) : hgBot(t, lv, '交易所暫時改不了，每分鐘重試')); })
            .catch(() => { t.slNote = 'bot'; dcX(X, hgBot(t, lv, '交易所暫時改不了，每分鐘重試')); }); } }
      if (t.pLk && ((t.slFail || 0) > 0 && t.slFail < 30 && t.slFail !== 99 || !t.slChk || !t.slV2 && t.slFail !== 99) && now - (t.slTry || 0) > 60000) {   // slV2：這版上線後每筆套保過的單都重新檢查一次，順便清掉之前重複掛的止損單
        t.slV2 = true;   // 上次沒改成功：每分鐘重試（最多 30 次）；更新前已經套保的單，先檢查一次交易所上有沒有這個止損
        const was = t.slFail || 0, chk = !!t.slChk; t.slTry = now; ltSlPx(X, t, t.pLk).then(r => { const lv = t.pLk; if (r.api) { if (t.slNote !== 'bot') dcX(X, srvSlMsg(t, lv)); t.slNote = 'bot'; return; } if (r.ok) { if (t.slNote === 'bot' || (was > 0 && t.slNote !== 'ex')) dcX(X, hgEx(t, lv)); t.slNote = 'ex'; } else if (t.slFail === 30) { dcX(X, hgBot(t, lv, '交易所一直改不了，改由機器人出場')); t.slNote = 'bot'; } }).catch(() => {});   // 只有狀態改變才通知（機器人→交易所），不再發「重試成功」
      }
      const stop = t.pLk && t.dir * (t.pLk - t.pSl) > 0 ? t.pLk : t.pSl;
      if (t.dir * (px - stop) <= 0) why = stop === t.pSl ? 'fail' : 'lock';
      else if (!t.tpDone && t.dir * (px - t.pTp) >= 0) {   // 🎯 到 1:1：照 tpCut 先平一部分，剩下讓套保線跟（tpCut=100 全平＝舊行為；0 不固定止盈）
        const cut = T.tpCut == null ? 100 : Math.max(0, Math.min(100, +T.tpCut || 0));
        if (cut >= 100) why = 'win';
        else {
          t.tpDone = true;                               // 這筆的「1:1 固定止盈」只處理一次（失敗會重設重試）
          if (cut > 0) {
            t.closing = true;
            try {
              const r = await ltClosePos(X, t.positionId, cut / 100, 'tp_part');
              touchLT(X);
              if (r === 'full') { t.pendReason = 'win'; dcX(X, `🎯 **止盈** ${mdEsc(t.sym)} 到 1:1（剩餘數量太小，直接全平）`); }
              else dcX(X, `🎯 **部分止盈** ${mdEsc(t.sym)}（${t.lev}x）：到 1:1 先平 ${cut}%，剩下 ${100 - cut}% 讓套保線跟，跑回鎖利線或到期才全平`);
            } catch (e) { t.tpDone = false; if (POS_GONE_RE.test(e.message)) { if (now - (t.goneTry || 0) > 30000) { t.goneTry = now; ltGone(X, t).catch(() => {}); } } else if (!t.tpErrAt || now - t.tpErrAt > 5 * 60000) { t.tpErrAt = now; dcX(X, `⚠️ ${mdEsc(t.sym)} 部分止盈沒成功（${mdEsc(e.message)}），會再試`); } }
            t.closing = false; continue;
          }
          // cut === 0：完全不固定止盈，剩下全部交給套保線跟（不設 why，讓它繼續）
        }
      }
    }
    else if (roe <= -T.sl) why = 'fail';
    else if (T.exit === 'fixed') { if (roe >= T.tp) why = 'win'; }
    else if (t.fav >= T.tp) {                            // 鎖利：最高浮盈每多 step%，鎖利線就往上調一格，只升不降
      const lv = Math.max(lockAt(t.fav, T), t.lockLv || 0);
      const k = rk(t, rl), kn = k !== 1 ? `\n-# ${t.lev}x 的幣：你的 +${lv}% 按 ${t.lev}÷${rl} 縮小` : '';   // 通知裡顯示這筆單真正的報酬率
      if (!t.locked) { t.locked = true; touchLT(X); dcX(X, `${t.src === 'tool' ? '🗡 **特級交易**' : '🤖 **實盤**'}｜🔒 **達標鎖利** ${mdEsc(t.sym)}（${t.lev}x）：浮盈 +${pctK(roe, k)}%，鎖利線 **+${pctK(lv, k)}%**${T.step > 0 ? `\n之後浮盈每多 ${pctK(T.step, k)}% 鎖利線就往上調一次，跑回鎖利線就平倉` : `，之後跑回 +${pctK(lv, k)}% 就平倉`}${kn}`); }
      else if (lv > (t.lockLv || T.tp)) { touchLT(X); dcX(X, `${t.src === 'tool' ? '🗡 **特級交易**' : '🤖 **實盤**'}｜🔒 **鎖利上調** ${mdEsc(t.sym)}（${t.lev}x）：浮盈 +${pctK(roe, k)}%，鎖利線調到 **+${pctK(lv, k)}%**${kn}`); }
      t.lockLv = lv;
      if (roe < lv) why = 'lock';
    }
    if (!why && t.cuWhy) why = t.cuWhy;                 // ⏪ 每 3 分鐘回頭檢查：過去幾分鐘內價格碰過機器人平倉價（伺服器斷線、插針沒看到）
    if (!why && now - t.et >= T.hold * HOUR) why = 'timeout';
    if (!why || (t.closeNext && now < t.closeNext)) continue;
    t.closing = true;
    try { await ltClosePos(X, t.positionId, 1, why); }
    catch (e) {
      if (POS_GONE_RE.test(e.message)) {                // 倉位已經不在（通常是交易所的止損先觸發了）：不是出不了場，直接去交易所確認、結案，不發警告
        t.closeNext = now + 15000; t.goneAt = t.goneAt || now;
        const done = await ltGone(X, t).catch(() => false);
        if (!done && now - t.goneAt > 10 * 60000 && (!t.closeMsgAt || now - t.closeMsgAt > 30 * 60000)) { t.closeMsgAt = now; dcX(X, `⚠️ **${mdEsc(t.sym)}**：交易所已經找不到這筆持倉，但平倉紀錄還查不到，系統會繼續確認（不用處理，有問題再到 App 看一下）`); }
      }
      else if (API_NO_RE.test(e.message)) { apiNoAdd(t.sym); if (!t.apiCloseMsg) { t.apiCloseMsg = now; touchLT(X); dcX(X, `🚨 **${mdEsc(t.sym)} 需要手動平倉**：到了出場價，但 Bitunix 不給用 API 平倉，請馬上到 App 平掉這筆${t.dir > 0 ? '多單' : '空單'}（現價 ${fpx(px)}）`); } t.closeNext = now + 10 * 60000; }
      else if (!t.closeMsgAt || now - t.closeMsgAt > 5 * 60000) { t.closeMsgAt = now; dcX(X, `🚨 **${mdEsc(t.sym)} 出不了場**：機器人平倉失敗（${mdEsc(e.message)}），正在一直重試；5 分鐘後還沒出場會再通知，必要時請到 App 手動平倉`); }
    }
    t.closing = false;
  }
}
// 🔎 特級交易對帳：用 Bitunix「歷史持倉」的真實數字（已實現、手續費、資金費）重新核對已平倉的單
//    all＝全部重查（特級投入資金設定之後的）；否則只補「平倉時還查不到歷史」的
async function ltAudit(X, all) {
  if (X.auditing || !hasKey(X)) return null; X.auditing = true;
  const K = X.A.bx, C = X.A.lt, since = C.spBudAt || C.spStartAt || 0, now = Date.now();
  const R = { n: 0, fix: 0, diff: 0, miss: 0, dup: 0, items: [] };
  try {
    const seen = new Map();                            // 同一個倉位被記了兩筆 → 只留一筆
    for (const t of X.A.ltTrades.slice().reverse()) {
      if (t.src !== 'tool' || !t.positionId) continue;
      if (seen.has(t.positionId) && t.status === 'closed') { R.dup++; R.diff -= ltNet(t); R.items.push(`${t.sym} 重複記了一筆（${ltNet(t) >= 0 ? '+' : ''}${ltNet(t).toFixed(2)}U）`); X.A.ltTrades = X.A.ltTrades.filter(x => x !== t); continue; }
      seen.set(t.positionId, t);
    }
    const L = X.A.ltTrades.filter(t => t.src === 'tool' && t.status === 'closed' && (all ? inStat(t, since) : t.noH) && now - (t.exitAt || t.et) < 90 * 86400000);
    for (const t of L) {
      R.n++;
      let h = null;
      try {
        if (t.positionId) { const r = await bxGet('/api/v1/futures/position/get_history_positions', { positionId: t.positionId }, K); h = (r && r.positionList || []).find(x => String(x.positionId) === String(t.positionId)) || null; }
        else {
          const r = await bxGet('/api/v1/futures/position/get_history_positions', { symbol: t.sym, startTime: t.et - 10 * 60000, endTime: t.et + 10 * 60000, limit: 20 }, K);
          h = (r && r.positionList || []).find(x => sideDir(x.side) === t.dir && Math.abs(num(x.ctime) - t.et) < 5 * 60000 && !X.A.ltTrades.some(o => o !== t && o.positionId === String(x.positionId))) || null;
        }
      } catch (e) { R.miss++; await sleep(300); continue; }
      await sleep(150);                                // Bitunix 限制每秒 10 次
      if (!h) { R.miss++; continue; }
      const old = ltNet(t), oldR = t.realized || 0;
      Object.assign(t, { realized: num(h.realizedPNL), fee: num(h.fee), funding: num(h.funding), closePx: num(h.closePrice) || t.closePx, positionId: t.positionId || String(h.positionId) });
      delete t.noH;
      const d = ltNet(t) - old;
      if (Math.abs(d) >= 0.01) {
        if (t.closes && t.closes.length) t.closes[t.closes.length - 1].pnl += (t.realized || 0) - oldR;
        R.fix++; R.diff += d; R.items.push(`${t.sym} ${t.dir > 0 ? '多' : '空'} ${tw(t.et).slice(5, 16)}：${old >= 0 ? '+' : ''}${old.toFixed(2)} → ${ltNet(t) >= 0 ? '+' : ''}${ltNet(t).toFixed(2)}U`);
      }
    }
    if (R.fix || R.dup) touchLT(X);
    C.spAudAt = now; dirty = true;
    log('特級對帳', X.uid, all ? '全部' : '補正', `查 ${R.n} 筆、修正 ${R.fix} 筆、重複 ${R.dup} 筆、差 ${R.diff.toFixed(2)}U、查不到 ${R.miss} 筆`);
    return R;
  } finally { X.auditing = false; }
}
function ltAuditMsg(X, R) {
  const a = bxEquity(X), e = ltSpEq(X).eq, gap = e - a;
  return `🔎 **特級交易對帳完成**：跟 Bitunix 的歷史持倉核對了 ${R.n} 筆${R.fix ? `，修正 **${R.fix} 筆**` : '，數字都對'}${R.dup ? `、刪掉重複的 ${R.dup} 筆` : ''}${R.fix || R.dup ? `，合計 **${R.diff >= 0 ? '+' : '−'}${Math.abs(R.diff).toFixed(2)}U**` : ''}${R.miss ? `（${R.miss} 筆交易所查不到，維持原本的數字）` : ''}`
    + (R.items.length ? '\n' + R.items.slice(0, 15).map(x => '・' + x).join('\n') + (R.items.length > 15 ? `\n・…還有 ${R.items.length - 15} 筆` : '') : '')
    + (a > 0 ? `\n現在：特級交易資金 ${e.toFixed(2)}U、合約帳戶 ${a.toFixed(2)}U${Math.abs(gap) >= 1 ? `，${gap > 0 ? `特級多了 ${gap.toFixed(2)}U（剩下的差額不是特級單造成的：可能是手動單、轉出，或設定投入資金時帳戶本來就沒那麼多）` : `帳戶多了 ${(-gap).toFixed(2)}U（沒動用的錢）`}` : '，兩邊對得上 ✅'}` : '');
}
setInterval(async () => {                              // 每 3 分鐘：補正「平倉時還查不到歷史」的特級單；每個帳號升級後第一次會全部重查一遍
  for (const X of allX()) {
    if (X.sim || !hasKey(X) || X.auditing) continue;
    const C = X.A.lt, first = !C.spAud1 && C.spBudget > 0, pend = X.A.ltTrades.some(t => t.noH && t.status === 'closed');
    if (!first && !pend) continue;
    try { const R = await ltAudit(X, first); if (!R) continue; if (first) { C.spAud1 = Date.now(); dirty = true; dcX(X, ltAuditMsg(X, R)); } else if (R.fix) dcX(X, `🔎 **特級交易補正**：${R.items.join('、')}（平倉當下交易所還查不到，現在換成真實數字）`); }
    catch (e) { log('特級對帳失敗', X.uid, e.message); }
  }
}, 3 * 60000);
// 每 10 秒：跟交易所的持倉對帳
// 機器人要平倉時，倉位已經不在交易所的持倉清單：馬上查這個幣的持倉＋歷史紀錄，確定平掉了就照對帳的方式結案（不用等下一輪對帳）
async function ltGone(X, t) {
  const K = X.A.bx; if (!t.positionId || t.status !== 'open') return false;
  const ps = await bxGet('/api/v1/futures/position/get_pending_positions', { symbol: t.sym }, K).catch(() => null);
  if (!Array.isArray(ps) || ps.some(x => String(x.positionId) === t.positionId)) { t.goneAt = 0; return false; }   // 讀不到、或其實還在：交給一般流程
  t.goneAt = t.goneAt || Date.now();
  let h = null; try { const r = await bxGet('/api/v1/futures/position/get_history_positions', { positionId: t.positionId }, K); h = (r && r.positionList || []).find(x => String(x.positionId) === t.positionId) || null; } catch (e) {}
  if (t.status !== 'open') return false;
  if (!h && Date.now() - t.goneAt < 10 * 60000) return false;   // 歷史還查不到：先等（交易所的歷史紀錄偶爾慢幾分鐘）
  const reason = t.pendReason || (h && num(h.liqQty) > 0 ? 'liq' : 'exchange');
  if (h) Object.assign(t, { realized: num(h.realizedPNL), fee: num(h.fee), funding: num(h.funding), closePx: num(h.closePrice) });
  else Object.assign(t, { realized: (t.realized || 0) + (t.upnl || 0), fee: Math.abs(t.fee || 0) * 2, noH: 1 });   // 🔎 交易所確定沒有這筆持倉、超過 10 分鐘還查不到歷史：先用估計值結案，之後 ltAudit 會用交易所的真實數字補正
  const prevPart = (t.closes || []).reduce((a, c) => a + c.pnl, 0);
  (t.closes = t.closes || []).push({ t: Date.now(), qty: t.qty, pnl: (t.realized || 0) - prevPart, by: reason });
  Object.assign(t, { status: 'closed', exitAt: Date.now(), reason, qty: 0, upnl: 0 }); touchLT(X); dirty = true;
  dcX(X, exitMsg(X, t, reason, ltNet(t))); log('倉位已不在、直接結案', X.uid, t.sym, reason);
  return true;
}
async function ltReconcile(X, pos) {
  const K = X.A.bx, TR = X.A.ltTrades, byId = new Map(pos.map(p => [p.id, p])); let ch = false;
  for (const t of TR) if (!Array.isArray(t.closes)) {   // 🩹 2026-12-10d～12-11a 開的單少了這些欄位（程式註解吃掉了一段）→ 對帳在 t.closes 出錯、平倉後一直記成持倉中：補回預設值
    Object.assign(t, { closes: [], realized: +t.realized || 0, fee: +t.fee || 0, funding: +t.funding || 0, locked: !!t.locked, fav: +t.fav || 0, adv: +t.adv || 0, exSL: t.exSL !== false });
    ch = true; log('補回自動單欄位', X.uid, t.sym);
  }
  // 修正舊版的錯：方向判斷錯誤時，倉位明明還在卻被當成已平倉 → 找回來重新追蹤
  // 交易所偶爾回傳不完整的持倉清單，舊版會把還開著的自動單誤記成「交易所平倉」→ 倉位變成「手動單」、伺服器不再管理。只要倉位還在就接回來
  for (const t of TR) {
    if (t.status !== 'closed' || t.reason !== 'exchange' || Date.now() - t.et > 7 * 24 * HOUR) continue;
    const free = x => !TR.some(o => o.status === 'open' && o.positionId === x.id);
    const p = t.positionId ? pos.find(x => x.id === t.positionId && free(x))
      : pos.find(x => x.sym === t.sym && x.dir === t.dir && free(x) && Math.abs(x.entry / t.entry - 1) < 0.002 && (!(x.ctime > 0) || Math.abs(x.ctime - t.et) < 5 * 60000));
    if (!p) continue;
    Object.assign(t, { status: 'open', reason: '', exitAt: 0, positionId: p.id, entry: p.entry, qty: p.qty, qty0: Math.max(t.qty0 || 0, p.qty), m0: p.margin || t.m0, lev: p.lev || t.lev, closes: (t.closes || []).slice(0, -1), miss: 0 });
    ch = true; log('找回被誤判平倉的自動單', X.uid, t.sym);
    dcX(X, `🔧 **找回自動單** ${mdEsc(t.sym)} ${t.dir > 0 ? '做多' : '做空'}：這筆單之前被誤記成已平倉，其實還開著，伺服器已經重新接管（鎖利、停損、到期照常）`);
  }
  for (const t of ltOpenTrades(X)) {
    let p = t.positionId ? byId.get(t.positionId) : pos.find(x => x.sym === t.sym && x.dir === t.dir && Math.abs((x.ctime || 0) - t.et) < 2 * 60000 && Math.abs(x.qty - (t.qty0 || t.qty)) <= Math.max(1e-9, (t.qty0 || t.qty) * 1e-6) && !X.A.ltTrades.some(o => o !== t && o.status === 'open' && o.positionId === x.id));   // 只認自動下單那一刻開的倉，手動開的不算
    if (p && !t.positionId) { t.positionId = p.id; t.entry = p.entry; t.qty = t.qty0 = p.qty; t.m0 = p.margin || t.m0; ch = true; }
    if (p) t.miss = 0;
    if (p) {
      if (p.qty < t.qty - 1e-12) {                    // 部分平倉（網站或交易所 App）
        const pnl = p.rpnl - (t.realized || 0);
        const exTp = !t.pendReason && t.src === 'srx' && t.exTP;   // 🔮 交易所上的分批止盈單成交（通知由 ltManageX 發）
        t.closes.push({ t: Date.now(), qty: t.qty - p.qty, pnl, by: t.pendReason || (exTp ? 'tp_part' : 'manual') });
        if (!exTp) dcX(X, `✂️ **部分平倉** ${mdEsc(t.sym)}：平掉 ${(t.qty - p.qty).toPrecision(6)}，這次已實現 ${pnl >= 0 ? '+' : '−'}${Math.abs(pnl).toFixed(2)}U`);
        t.pendReason = '';
      }
      Object.assign(t, { qty: p.qty, realized: p.rpnl, fee: p.fee, funding: p.funding, upnl: p.upnl, margin: p.margin || t.margin, liq: p.liq }); ch = true;
      continue;
    }
    if (!t.positionId && Date.now() - t.et < 60000) continue;
    // 倉位不見了：去歷史持倉確認。是我們自己平的、或歷史紀錄查得到這筆，才算平倉；不然要連續 3 次（約 30 秒）都不見才算（交易所偶爾回傳不完整的清單）
    t.miss = (t.miss || 0) + 1;
    let h = null;
    try { const r = await bxGet('/api/v1/futures/position/get_history_positions', t.positionId ? { positionId: t.positionId } : { symbol: t.sym, limit: 5 }, K); h = (r && r.positionList || []).find(x => !t.positionId || String(x.positionId) === t.positionId) || null; } catch (e) {}
    if (!t.pendReason && !(t.positionId && h) && t.miss < 3) { ch = true; continue; }
    const reason = t.pendReason || (h && num(h.liqQty) > 0 ? 'liq' : 'exchange');
    if (h) Object.assign(t, { realized: num(h.realizedPNL), fee: num(h.fee), funding: num(h.funding), closePx: num(h.closePrice) });
    else { Object.assign(t, { realized: (t.realized || 0) + (t.upnl || 0), fee: Math.abs(t.fee || 0) * 2, noH: 1 }); }   // 🔎 交易所還查不到這筆的歷史：先用最後的浮動盈虧＋估計的平倉手續費記帳，之後 ltAudit 會用交易所的真實數字補正
    const prevPart = t.closes.reduce((a, c) => a + c.pnl, 0);
    t.closes.push({ t: Date.now(), qty: t.qty, pnl: (t.realized || 0) - prevPart, by: reason });
    Object.assign(t, { status: 'closed', exitAt: Date.now(), reason, qty: 0, upnl: 0 }); ch = true;
    const net = ltNet(t); dcX(X, exitMsg(X, t, reason, net));
  }
  // 🔍 第二層判斷：沒被管理的倉位，如果其實是伺服器開的，就自動接回管理（每筆倉位每 5 分鐘檢查一次）
  //    ① 跟訊號卡片同幣、同方向，開倉時間跟卡片進場時間差 20 秒內（人看到通知再手動跟單通常要更久，不會被誤接）
  //    ② 交易所的開倉訂單有伺服器下單時加的標記（q 開頭的 clientId），手動在 App 下的單沒有
  const OC = X.LT.orphan || (X.LT.orphan = {});
  for (const p of pos) {
    if (TR.some(t => t.status === 'open' && (t.positionId === p.id || t.sym === p.sym))) continue;
    if (X.LT.busy.has(p.sym) || Date.now() - ((X.LT.opening || {})[p.sym] || 0) < 120000) continue;   // 伺服器正在開這個幣（或 2 分鐘內剛開）：開倉的紀錄等一下就會寫進來，不要重複接管
    if (!(p.ctime > 0) || Date.now() - (OC[p.id] || 0) < 5 * 60000) continue;
    OC[p.id] = Date.now();
    let why = '';
    const card = ST.cards.find(c => c.sym === p.sym && c.dir === p.dir && c.et && (Math.abs(p.ctime - c.et) <= 20000 || (c.btcLate && Math.abs(p.ctime - c.btcLate) <= 30000)));
    if (card && !SP_ONLY) why = `跟訊號卡片同時進場（${tw(card.et)}）`;   // 🔒 特級專用版：只靠時間太容易誤接你手動跟單的倉位，一定要有伺服器下單的標記才接
    if (!why) {
      try {
        const r = await bxGet('/api/v1/futures/trade/get_history_orders', { symbol: p.sym, limit: 20 }, K);
        const L0 = Array.isArray(r) ? r : (r && (r.orderList || r.list)) || [];
        if (L0.find(o => /^q[0-9a-z]{6,}$/.test(String(o.clientId || o.clientOrderId || '')) && sideDir(o.side) === p.dir && Math.abs(msT(num(o.ctime)) - p.ctime) <= 60000
          && Math.abs(num(o.qty || o.tradeQty) - p.qty) <= Math.max(1e-9, p.qty * 1e-6) && !X.A.ltTrades.some(t => t.orderId && String(t.orderId) === String(o.orderId) && t.positionId && t.positionId !== p.id))) why = '開倉訂單有伺服器下單的標記';   // 🔒 數量也要一樣、那張訂單還沒被別筆認走：分倉模式下你手動開的同幣同方向倉位不會被誤接
      } catch (e) {}
    }
    if (!why) continue;
    const C = X.A.lt, px = PX.map[p.sym] || p.entry, roe = p.dir * (px / p.entry - 1) * C.lev * 100;
    const t = {
      id: 'lt-found-' + Date.now(), sym: p.sym, dir: p.dir, card: card ? card.id : '', abN: card ? card.abN : 0, et: p.ctime, lev: p.lev, ...(SP_ONLY ? { src: 'tool' } : {}),   // 特級專用版接回的一定是特級單
      entry: p.entry, qty: p.qty, qty0: p.qty, margin: p.margin, m0: p.margin || C.margin, positionId: p.id, orderId: '', status: 'open', ruleLev: C.lev,
      realized: p.rpnl || 0, fee: p.fee || 0, funding: p.funding || 0, closes: [], locked: false, fav: Math.max(0, roe), adv: Math.min(0, roe), exSL: false, found: Date.now(), prec: 0, minQty: 0
    };
    const pr = await ltPair(p.sym).catch(() => null); if (pr) { t.prec = +pr.basePrecision || 0; t.minQty = +pr.minTradeVolume || 0; }
    TR.unshift(t); ch = true; log('偵測到伺服器開的單，自動接回', X.uid, p.sym, why);
    const T = TT(X), k = rk(t, C.lev);
    dcX(X, `🔧 **偵測到伺服器開的單** ${p.dir > 0 ? '🟢 做多' : '🔴 做空'} **${mdEsc(p.sym)}**（${p.lev}x）\n${why}，但之前沒被記到，已經自動接回管理\n浮盈 **+${pctK(T.tp, k)}%** 開始鎖利、浮虧 **−${pctK(T.sl, k)}%** 停損、持有 ${T.hold} 小時到期`);
    if (!SP_ONLY) setTimeout(() => ltSyncSL(X).catch(e => log('補掛止損失敗', X.uid, e.message)), 500);
  }
  // 單日虧損上限（台北時間每天 00:00 重算）
  const L = X.A.lt, LT = X.LT, day = new Date(Date.now() + TZ).toISOString().slice(0, 10), d0 = Date.parse(day + 'T00:00:00Z') - TZ;
  let dayPnl = 0, spDay = 0;
  for (const t of TR) { let v = 0; for (const c of t.closes || []) if (c.t >= d0) v += c.pnl; if (t.status === 'open') v += t.upnl || 0; if (t.src === 'tool') spDay += v; else dayPnl += v; }
  LT.dayPnl = dayPnl; LT.spDayPnl = spDay;
  if (L.sp && L.spDayLoss > 0 && spDay <= -L.spDayLoss && L.spDayHit !== day) {   // 🗡 特級交易自己的單日虧損上限（今天觸發過就存檔，重開不會再觸發一次）
    L.spDayHit = day; L.spDayAuto = day; L.sp = false; LT.pause = { t: Date.now(), why: '特級交易超過單日虧損上限' }; ch = true;   // spDayAuto：隔天 00:00 自動重新開始（見 spDayResumeTick），不寄信問
    dcX(X, `🛑 **🗡 特級交易今天虧損 ${spDay.toFixed(2)}U，超過上限 ${L.spDayLoss}U，特級交易已暫停**（已開的單照常管理；明天 00:00（台北時間）單日虧損歸零後會自動重新開始）`);
  }
  if (L.on && L.dayLoss > 0 && dayPnl <= -L.dayLoss && L.dayHit !== day) {   // 今天觸發過就存檔，重開不會再觸發一次
    L.dayHit = day; L.on = false; LT.pause = { t: Date.now(), why: '超過單日虧損上限' }; ch = true;
    dcX(X, `🛑 **今天虧損 ${dayPnl.toFixed(2)}U，超過上限 ${L.dayLoss}U，自動交易已暫停**（已開的單照常管理，可以在網站重新開始）`);
  }
  if (ch) touchLT(X);
}

/* ================= 🗡 特級咒具：設定、權限、狀態（策略本身在下面的「FVG／OB 回踩策略」） ================= */
const DEF_TOOL = { pw: null, grants: [], hooks: {}, px: {}, set: { n: 10, h4: true, h1: true, vmin: 0, vmax: 0.5 }, cards: {}, hist: [], wait: {}, scan: { at: 0, coins: 0, err: '', n: 0 } };
ST.tool = { ...DEF_TOOL, ...(ST.tool || {}) }; ST.tool.set = { ...DEF_TOOL.set, ...(ST.tool.set || {}) }; ST.tool.scan = { ...DEF_TOOL.scan };
const FIB_FZ = 0.382, FIB_LO = 0.382, FIB_HI = 1;   // 📐 特級咒具斐波那契：回調到 FIB_FZ 定型；進場區（小週期 FVG 要在這裡面）＝FIB_LO～FIB_HI
if (ST.tool.bt && ST.tool.bt.v !== 5) { ST.tool.bt = null; dirty = true; }   // 舊版策略的回測結果清掉（v3：加了小週期斐波那契框；v4：0.5 定型、實體收破才取消；v5：0.382 定型、進場區 0.382～1）
if (ST.tool.sweep && ST.tool.sweep.v !== 4) { ST.tool.sweep = null; dirty = true; }
if (!ST.tool.v2) {                                     // 🗡 特級咒具 v2（FVG／OB 回踩策略）：舊的三種進場訊號、設定清掉，掃描改成前 10 個幣
  const o = ST.tool.set; ST.tool.set = { ...DEF_TOOL.set, h4: o.h4 !== false, h1: o.h1 !== false };
  delete ST.tool.sigs; delete ST.tool.seen; ST.tool.cards = {}; ST.tool.hist = []; ST.tool.wait = {}; ST.tool.v2 = true; dirty = true;
}
let TOOLV = 1;
const TOOL_P = { h4: { ltf: '15m', lms: 15 * 60000, htf: '4h', hms: 4 * HOUR, name: '4H→15 分', hn: '4H', ln: '15M' }, h1: { ltf: '5m', lms: 5 * 60000, htf: '1h', hms: HOUR, name: '1H→5 分', hn: '1H', ln: '5M' } };
const toolUsers = () => SP_ONLY ? [...new Set([ownerUid(), ...ST.users.map(x => x.uid)])] : [ownerUid(), ...ST.tool.grants.filter(u => ST.users.some(x => x.uid === u))];
const toolOk = (me, owner) => owner || (SP_ONLY && !!me) || !!(me && ST.tool.grants.includes(me.uid));
async function toolKl(sym, iv, limit, ms) {           // 只要已經收盤的 K 棒
  const r = await getJSON(`${BF}/fapi/v1/klines?symbol=${sym}&interval=${iv}&limit=${limit}`);
  return (Array.isArray(r) ? r : []).map(x => ({ t: +x[0], o: +x[1], h: +x[2], l: +x[3], c: +x[4], v: +x[5], qv: +x[7], tb: +x[10] })).filter(b => b.t + ms <= Date.now());
}
/* ======================== 🗡 特級咒具：FVG／OB 回踩策略（照擁有者的三套 TradingView 指標） ========================
   ① 4H／1H 出現 FVG／OB：照 BigBeluga「FVG Order Blocks」（缺口 % ＝數值，要在設定的範圍內）
   ② 價格回到 FVG／OB（用 15 分／5 分 K 看有沒有碰到）→ 卡片出現
   ③ 15 分／5 分出現同方向 CHoCH 或 BOS：照 LuxAlgo「Smart Money Concepts」（Swing 50＋Internal 5）
   ④ 回踩 15 分／5 分 FVG：照「CRT + SMC」指標的 FVG 判斷 → 進場；止損＝4H／1H FVG／OB 範圍的低點（做空＝高點），止盈 1:1
   失效（卡片丟到歷史）：回踩後 4H／1H 收盤收破整個 FVG／OB 範圍；FVG／OB 被指標刪掉；回踩後太久沒進場 */
function toolAtr(B, len) {                            // ta.atr（RMA）
  const out = new Array(B.length).fill(NaN); let rma = NaN, sum = 0;
  for (let i = 0; i < B.length; i++) {
    const b = B[i], tr = i ? Math.max(b.h - b.l, Math.abs(b.h - B[i - 1].c), Math.abs(b.l - B[i - 1].c)) : b.h - b.l;
    if (i < len) { sum += tr; if (i === len - 1) rma = sum / len; } else rma = (rma * (len - 1) + tr) / len;
    out[i] = rma;
  }
  return out;
}
// LuxAlgo Smart Money Concepts：每根 K 棒有沒有看漲／看跌的 CHoCH、BOS（Swing 50 根、Internal 5 根；Internal 的高低點跟 Swing 一樣時不算，照原指標）
function toolLux(B) {
  const n = B.length, bull = new Array(n).fill(''), bear = new Array(n).fill('');
  const mk = len => ({ len, leg: 0, h: NaN, l: NaN, hx: false, lx: false, ph: NaN, pl: NaN, trend: 0 }), S = mk(50), I = mk(5);
  const pivots = (P, i) => {                          // leg()：len 根前的高點比最近 len 根都高＝新的高點（看跌腿），反之新的低點
    let leg = P.leg;
    if (i >= P.len) {
      let mh = -Infinity, ml = Infinity; for (let k = i - P.len + 1; k <= i; k++) { if (B[k].h > mh) mh = B[k].h; if (B[k].l < ml) ml = B[k].l; }
      if (B[i - P.len].h > mh) leg = 0; else if (B[i - P.len].l < ml) leg = 1;
    }
    if (i > 0 && leg !== P.leg) { if (leg === 1) { P.l = B[i - P.len].l; P.lx = false; } else { P.h = B[i - P.len].h; P.hx = false; } }
    P.leg = leg;
  };
  const disp = (P, i, internal) => {                  // displayStructure()：收盤上穿高點／下穿低點（ta.crossover／crossunder）
    const c = B[i].c, cp = i ? B[i - 1].c : NaN, nm = internal ? 'Internal' : 'Swing';
    const okH = !internal || (!isNaN(S.h) && P.h !== S.h), okL = !internal || (!isNaN(S.l) && P.l !== S.l);
    if (!isNaN(P.h) && !isNaN(P.ph) && c > P.h && cp <= P.ph && !P.hx && okH) { if (!bull[i]) bull[i] = `${P.trend === -1 ? 'CHoCH' : 'BOS'}（${nm}）`; P.hx = true; P.trend = 1; }
    if (!isNaN(P.l) && !isNaN(P.pl) && c < P.l && cp >= P.pl && !P.lx && okL) { if (!bear[i]) bear[i] = `${P.trend === 1 ? 'CHoCH' : 'BOS'}（${nm}）`; P.lx = true; P.trend = -1; }
    P.ph = P.h; P.pl = P.l;
  };
  for (let i = 0; i < n; i++) { pivots(S, i); pivots(I, i); disp(I, i, true); disp(S, i, false); }
  return { bull, bear };
}
// 🛡 進場後每個價格的判斷（卡片、回測、即時都用這個）：先看止損／套保線，再看止盈 1:1，最後更新最高浮盈
// 套保：價格每往有利方向走 1%（100x＝+100%、75x＝+75%），止損往有利方向移一格——第 1 格移到進場價（保本），之後每多 1% 再移 1%
// 🎯 停損 × 進場 參數最佳化：同一份歷史資料，每一組（止損位置、進場深度）都跑一次完整策略，比較淨利（R）、PF、最大回撤
const TSW = { run: false, done: 0, total: 0, msg: '' };
const SW_SL = [-0.5, -0.25, 0, 0.25, 0.5, 0.75, 1], SW_ENT = ['close', 0, 0.25, 0.5, 0.75, 1];
async function toolSweep(X, cfg) {
  const S = ST.tool.set, days = [7, 14, 30].includes(+cfg.days) ? +cfg.days : 14, n = Math.max(3, Math.min(30, Math.round(+cfg.n || S.n || 10))), T = TS(X), fee = ((ST.eq && ST.eq.fee) ?? 0.05) / 100;
  const start = Date.now() - days * 24 * HOUR, pairs = ['h4', 'h1'].filter(p => S[p]), syms = await toolUniverse(n), data = [];
  TSW.total = syms.length * pairs.length + SW_SL.length * SW_ENT.length; TSW.done = 0;
  for (const sym of syms) for (const pair of pairs) {   // 先把每個幣的 K 線抓下來（只抓一次）
    TSW.msg = `抓資料：${sym}`;
    try { const P = TOOL_P[pair], o = toolOpt(P, T.hold), from = start - (o.warm + 10) * P.lms;
      const L = await toolKlRange(sym, P.ltf, P.lms, from, Date.now()), H = await toolKlRange(sym, P.htf, P.hms, from - 520 * P.hms, Date.now());
      if (L.length >= o.warm + 50 && H.length >= 210) data.push({ sym, pair, P, o, L, H });
    } catch (e) {}
    TSW.done++;
  }
  const cells = [];
  for (const slK of SW_SL) for (const ent of SW_ENT) {
    TSW.msg = `測試 止損 ${slK >= 0 ? '+' : ''}${slK}×OB・進場 ${ent === 'close' ? '收盤' : `FVG ${Math.round(ent * 100)}%`}`;
    const tr = [];
    for (const D of data) {
      for (const s0 of toolStrat(D.H, D.L, D.P, { ...D.o, slK, ent }).setups) {
        if (!s0.entryAt || s0.touchAt < start || s0.st === 'entry') continue;   // 還沒出場的不算
        const risk = Math.abs(s0.entry - s0.sl); if (!(risk > 0)) continue;
        const r = s0.dir * (s0.xp - s0.entry) / risk - 2 * fee * s0.entry / risk;   // 這一筆賺幾 R（扣一來一回的手續費）
        tr.push({ r, xt: s0.xt, how: s0.how, slPct: risk / s0.entry * 100 });
      }
      await sleep(0);                                  // 讓伺服器的其他工作也能跑
    }
    tr.sort((a, b) => a.xt - b.xt);
    let eq = 0, pk = 0, dd = 0; for (const t of tr) { eq += t.r; pk = Math.max(pk, eq); dd = Math.max(dd, pk - eq); }
    const w = tr.filter(t => t.r > 0), gw = w.reduce((a, t) => a + t.r, 0), gl = -tr.filter(t => t.r <= 0).reduce((a, t) => a + t.r, 0), sp = tr.map(t => t.slPct).sort((a, b) => a - b);
    cells.push({ slK, ent, n: tr.length, win: w.length, rate: tr.length ? +(w.length / tr.length * 100).toFixed(1) : 0, net: +eq.toFixed(2), avg: tr.length ? +(eq / tr.length).toFixed(3) : 0, pf: gl > 0 ? +(gw / gl).toFixed(2) : (gw > 0 ? 99 : 0), mdd: +dd.toFixed(2),
      tp: tr.filter(t => t.how === 'tp').length, sl: tr.filter(t => t.how === 'sl').length, lock: tr.filter(t => t.how === 'lock').length, slMed: sp.length ? +sp[Math.floor(sp.length / 2)].toFixed(2) : 0 });
    TSW.done++;
  }
  const ok = cells.filter(c => c.n >= 5), best = (ok.length ? ok : cells).slice().sort((a, b) => b.net - a.net)[0], cur = cells.find(c => c.slK === 0 && c.ent === 'close');
  ST.tool.sweep = { v: 4, at: Date.now(), days, coins: syms.length, pairs, sets: data.length, fee: fee * 100, grid: { sl: SW_SL, ent: SW_ENT }, cells, best, cur };
  dirty = true; TOOLV++; TSW.msg = '完成';
}

function toolStep(z, p, t) {
  const stop = z.lk && z.dir * (z.lk - z.sl) > 0 ? z.lk : z.sl;
  if (z.dir * (p - stop) <= 0) { Object.assign(z, { st: 'done', how: stop === z.sl ? 'sl' : 'lock', xt: t, xp: z.dir > 0 ? Math.min(p, stop) : Math.max(p, stop), endAt: t }); return true; }
  if (z.dir * (p - z.tp) >= 0) { Object.assign(z, { st: 'done', how: 'tp', xt: t, xp: z.tp, endAt: t }); return true; }
  const k = Math.floor(z.dir * (p / z.entry - 1) * 100 + 1e-9);
  if (k >= 1) { const lv = z.entry * (1 + z.dir * (k - 1) / 100); if (!z.lk || z.dir * (lv - z.lk) > 0) z.lk = lv; }
  return false;
}
// 整套策略跑一遍：H＝4H／1H K 線、L＝15 分／5 分 K 線（都只有已收盤的）。回傳每個「價格有回踩」的 FVG／OB 走到哪一步
// o：vmin／vmax（數值範圍 %）、warm（小週期前面幾根只用來暖機）、maxWait（回踩後最多等多久進場，毫秒）、hold（進場後最多持有多久，毫秒）
function toolStrat(H, L, P, o) {
  const atrH = toolAtr(H, 200), lux = toolLux(L), b1 = [], b2 = [], all = [], L0 = L.length ? L[0].t : 0;
  let trk = [];                                        // 還在追蹤的（等回踩、等結構、等進場、持倉中）
  let bz = [], sz = [], k = -1;
  const end = (z, st, t, why, wc) => { z.st = st; z.endAt = t; z.why = why; z.wc = wc; };
  const live = z => z.st === 'touch0' || z.st === 'touch' || z.st === 'brk';   // 回踩後、還沒進場
  const rm = (arr, z, why, t) => { const x = arr.indexOf(z); if (x >= 0) arr.splice(x, 1); if (live(z)) end(z, 'fail', t, why, 'bb'); else if (z.st === 'wait') z.st = 'gone'; };
  const htf = j => {                                   // 一根 4H／1H 收盤
    const h = H[j], t = h.t + P.hms;
    for (const arr of [b1, b2]) for (const z of arr) {
      if (z.st === 'wait' && h.t + P.hms <= L0 && j > z.j && (z.dir > 0 ? h.l <= z.hi : h.h >= z.lo)) z.st = 'old';   // 小週期資料開始之前就回踩過了：不追蹤
      if (z.st === 'touch0' && t >= z.touchAt) {       // ② 回踩那根 4H／1H 收盤：看實體 K 收在哪裡（做多為例，做空反過來）
        const c = z.dir * h.c, ex = z.dir > 0 ? h.l : -h.h, fL = z.dir > 0 ? z.fvgLo : -z.fvgHi, oL = z.dir > 0 ? z.obLo : -z.obHi;
        if (c < oL) { end(z, 'fail', t, `${P.hn} 實體 K 收破 FVG 和 OB`, 'body'); continue; }   // 情況四：FVG、OB 都被實體突破 → 第二步擋掉
        z.rt = c < fL ? 'ob' : ex < fL ? 'both' : 'fvg'; z.st = 'touch'; z.cfAt = t;   // 情況二：實體突破 FVG、回踩到 OB／情況三：插針碰到 FVG 和 OB 又收上來／情況一：只回踩 FVG
        continue;
      }
      if ((z.st === 'wait' || z.st === 'touch' || z.st === 'brk') && j > z.j && (z.dir > 0 ? h.c < z.lo : h.c > z.hi)) {   // 之後的 4H／1H 實體收破整個 FVG／OB 範圍
        if (z.st === 'wait') z.st = 'gone'; else end(z, 'fail', t, `${P.hn} 實體 K 收破 FVG 和 OB`, 'body');
        continue;
      }
      if ((z.st === 'touch' || z.st === 'brk') && z.rt !== 'ob') {   // 之後的 K 棒回踩得更深：標示跟著更新
        const c = z.dir * h.c, ex = z.dir > 0 ? h.l : -h.h, fL = z.dir > 0 ? z.fvgLo : -z.fvgHi;
        if (c < fL) z.rt = 'ob'; else if (ex < fL) z.rt = 'both';
      }
    }
    if (j >= 2 && !isNaN(atrH[j])) {                   // BigBeluga：新的缺口（數值＝缺口 %）
      const a = H[j - 2], b = H[j - 1], fu = (h.l - a.h) / h.l * 100, fd = (a.l - h.h) / a.l * 100, A = atrH[j];
      if (a.h < h.l && a.h < b.h && a.l < h.l && fu > o.vmin) { const z = { dir: 1, j, t: h.t, val: fu, fvgLo: a.h, fvgHi: h.l, obLo: a.h - A, obHi: a.h, lo: a.h - A, hi: h.l, st: fu <= o.vmax ? 'wait' : 'skip' }; b1.push(z); all.push(z); trk.push(z); }
      if (a.l > h.h && a.l > b.l && a.h > h.h && fd > o.vmin) { const z = { dir: -1, j, t: h.t, val: fd, fvgLo: h.h, fvgHi: a.l, obLo: a.l, obHi: a.l + A, lo: h.h, hi: a.l + A, st: fd <= o.vmax ? 'wait' : 'skip' }; b2.push(z); all.push(z); trk.push(z); }
    }
    for (const [arr, d] of [[b1, 1], [b2, -1]]) {      // BigBeluga：整根 K 棒在方框外＝破掉、被別的方框的上緣蓋到＝刪掉、超過 6 個刪最舊的
      for (const z of [...arr]) if (d > 0 ? h.h < z.obLo : h.l > z.obHi) rm(arr, z, `${P.hn} 整根 K 棒穿過訂單塊，指標把它刪掉了`, t);
      for (const z of [...arr]) if (arr.some(z1 => z1 !== z && z1.obHi < z.obHi && z1.obHi > z.obLo)) rm(arr, z, '跟新的 FVG／OB 重疊，指標把它刪掉了', t);
      if (arr.length >= 6) rm(arr, arr[0], '同方向的 FVG／OB 超過 6 個，最舊的被指標刪掉', t);
    }
    trk = trk.filter(z => z.st === 'wait' || live(z) || z.st === 'entry');
  };
  for (let i = 0; i < L.length; i++) {
    const b = L[i], ct = b.t + P.lms;
    while (k + 1 < H.length && H[k + 1].t + P.hms <= b.t) htf(++k);   // 這根小 K 開始之前已經收盤的大週期
    // 小週期 FVG 清單（照 CRT 指標）：同方向結構突破時清空 → 加入新的 FVG（最多 5 個）→ 收盤穿過就刪掉
    if (lux.bull[i]) bz = []; if (lux.bear[i]) sz = [];
    if (i >= 2) {
      const p1 = L[i - 1], p2 = L[i - 2], d = (p1.c - p1.o) / (p1.o * 100);
      if (b.l > p2.h && p1.c > p2.h && d > 0) { bz.unshift({ top: b.l, bot: p2.h, i }); if (bz.length > 5) bz.pop(); }
      if (b.h < p2.l && p1.c < p2.l && -d > 0) { sz.unshift({ top: p2.l, bot: b.h, i }); if (sz.length > 5) sz.pop(); }
    }
    bz = bz.filter(z => !(b.c < z.bot)); sz = sz.filter(z => !(b.c > z.top));
    const bh = Math.max(b.o, b.c), bl = Math.min(b.o, b.c), hit = Z => Z.find(z => z.i !== i && b.h >= z.bot && b.l <= z.top && !(bl <= z.bot && bh >= z.top));
    const hB = hit(bz), hS = hit(sz);
    for (const z of trk) {
      if (z.st === 'wait' && b.t >= z.t + P.hms && (z.dir > 0 ? b.l <= z.hi : b.h >= z.lo)) {   // ② 價格回到 FVG／OB
        if (i < o.warm) { z.st = 'old'; continue; }
        z.st = 'touch0'; z.touchAt = ct; z.tI = i;       // 碰到了：等這根 4H／1H 收盤確認是哪一種回踩
      }
      if (live(z) && ct - z.touchAt > o.maxWait) { end(z, 'fail', ct, `回踩後超過 ${Math.round(o.maxWait / P.hms)} 根 ${P.hn} 還沒進場`, 'time'); continue; }
      if ((z.st === 'touch' || z.st === 'brk') && b.t >= z.cfAt) {   // ③④ 小時區流程：大週期那根收盤確認之後才開始看
        const up = z.dir > 0 ? lux.bull[i] : lux.bear[i], dn = z.dir > 0 ? lux.bear[i] : lux.bull[i];
        if (dn) { end(z, 'fail', ct, `${P.ln} 出現反方向 ${dn}`, 'opp'); continue; }   // 小時區先出現反方向 CHoCH／BOS → 擋掉
        if (up) { z.st = 'brk'; z.brkAt = ct; z.tag = up; z.bI = i; }   // ③ 同方向 CHoCH／BOS
        if (z.st === 'brk' && z.fA == null) {           // 📐 斐波那契框（第一次結構突破時建立）：1＝回踩大週期框之後到突破為止的最低點（做空＝最高點）、0＝之後的最高點（做空＝最低點）
          let a = z.dir > 0 ? Infinity : -Infinity, ai = z.tI;
          for (let q = z.tI; q <= i; q++) { const v = z.dir > 0 ? L[q].l : L[q].h; if (z.dir * (a - v) > 0) { a = v; ai = q; } }
          let e = a; for (let q = ai; q <= i; q++) { const v = z.dir > 0 ? L[q].h : L[q].l; if (z.dir * (v - e) > 0) e = v; }
          z.fA = a; z.fE = e; z.fz = false; z.fI = i;
        }
        let f = null;
        // 📐 斐波那契＋小週期 FVG（兩個都要滿足，任何一個沒滿足就取消）：從第一次突破的下一根開始看，之後再出現同方向突破也不重畫
        if (z.st === 'brk' && i > z.fI) {
          const lv = r => z.fE + (z.fA - z.fE) * r, dep = p => (z.fE - p) / (z.fE - z.fA);   // dep：回調深度（0＝最高點、1＝最低點）
          if (z.fz && z.dir * (b.c - z.fE) > 0) { end(z, 'fail', ct, `斐波那契定型後，${P.ln} 實體收${z.dir > 0 ? '破框架最高點' : '破框架最低點'} ${fpx(z.fE)}`, 'fib'); continue; }   // 定型後只有實體 K 收破 0（最高點／做空＝最低點）才取消；只有插針穿過不算
          if (!z.fz && z.dir * ((z.dir > 0 ? b.h : b.l) - z.fE) > 0) z.fE = z.dir > 0 ? b.h : b.l;   // 還沒定型：頂部跟著價格跑
          const d = dep(z.dir > 0 ? b.l : b.h);
          if (!z.fz && d >= FIB_FZ) { z.fz = true; z.fzAt = ct; }   // 回調到 0.382（插針也算）→ 斐波那契定型（2026-12-26：0.236→0.5；2026-12-27：0.5→0.382）
          if (d > FIB_HI) { end(z, 'fail', ct, `回調${z.dir > 0 ? '跌破' : '漲破'}斐波那契 1（${fpx(lv(FIB_HI))}）還沒進場`, 'fib'); continue; }
          const zl = Math.min(lv(FIB_LO), lv(FIB_HI)), zh = Math.max(lv(FIB_LO), lv(FIB_HI)), inZ = g => g.bot <= zh && g.top >= zl;
          const Z = z.dir > 0 ? bz : sz, touched = Z.filter(g => g.i !== i && b.h >= g.bot && b.l <= g.top && !(bl <= g.bot && bh >= g.top)), fin = touched.find(inZ);
          if (d >= FIB_LO && fin) f = fin;              // ④ 回調到 0.382～1，碰到區內的小週期 FVG → 進場
          else if (touched.length && !fin) { end(z, 'fail', ct, `碰到的 ${P.ln} FVG 不在斐波那契 0.382～1 裡`, 'fib'); continue; }
          else if (d >= FIB_LO && !Z.some(inZ)) { end(z, 'fail', ct, `回調到斐波那契 0.382～1，但區內沒有 ${P.ln} FVG`, 'fib'); continue; }
        }
        if (z.st === 'brk' && i > z.bI && f) {          // ④ 回踩小週期 FVG → 進場
          const ob = Math.abs(z.obHi - z.obLo), byF = z.rt === 'fvg', edge = byF ? (z.dir > 0 ? z.fvgLo : z.fvgHi) : (z.dir > 0 ? z.lo : z.hi), sl = edge - z.dir * (o.slK || 0) * ob;   // 止損：只回踩到 FVG（失衡區）就進場＝FVG 外緣；回踩到 OB（實體收破 FVG、或插針碰到 OB）＝OB 外緣（最佳化時可以再往外／往內移「OB 高度 × slK」）
          let e = b.c;                                 // 進場價：預設＝碰到小週期 FVG 那根 K 的收盤；最佳化時可以改成掛單在 FVG 的某個深度（0＝邊緣、1＝最深）
          if (o.ent != null && o.ent !== 'close') { const lv = z.dir > 0 ? f.top - o.ent * (f.top - f.bot) : f.bot + o.ent * (f.top - f.bot); e = (z.dir > 0 ? b.l <= lv : b.h >= lv) ? (z.dir > 0 ? Math.min(lv, b.o) : Math.max(lv, b.o)) : null; }
          const rk = e == null ? 0 : z.dir * (e - sl);
          if (rk > 0) { Object.assign(z, { st: 'entry', entryAt: ct, eI: i, entry: e, sl, slBy: byF ? 'fvg' : 'ob', tp: e + z.dir * rk, fvgL: f.bot, fvgH: f.top }); continue; }
        }
      }
      if (z.st === 'entry' && i > z.eI) {               // 進場後：K 棒內走法——收漲當作「開→低→高→收」、收跌當作「開→高→低→收」
        const path = b.c >= b.o ? [b.o, b.l, b.h, b.c] : [b.o, b.h, b.l, b.c];
        for (const p of path) { if (toolStep(z, p, ct)) break; }
        if (z.st === 'entry' && ct - z.entryAt >= o.hold) Object.assign(z, { st: 'done', how: 'hold', xt: ct, xp: b.c, endAt: ct });
      }
    }
  }
  while (k + 1 < H.length && L.length && H[k + 1].t + P.hms <= L[L.length - 1].t + P.lms) htf(++k);
  const last = L[L.length - 1], keep = ['t', 'dir', 'val', 'lo', 'hi', 'fvgLo', 'fvgHi', 'obLo', 'obHi', 'touchAt', 'cfAt', 'rt', 'brkAt', 'tag', 'resets', 'fA', 'fE', 'fz', 'fzAt', 'entryAt', 'entry', 'sl', 'slBy', 'tp', 'lk', 'fvgL', 'fvgH', 'how', 'xt', 'xp', 'st', 'endAt', 'why', 'wc'];
  const pick = z => { const r = {}; for (const x of keep) if (z[x] !== undefined) r[x] = z[x]; if (r.st === 'entry' && last) { r.xp = last.c; r.xt = last.t + P.lms; } return r; };
  return { setups: all.filter(z => z.touchAt).map(pick), wait: [...b1, ...b2].filter(z => z.st === 'wait').map(z => ({ t: z.t, dir: z.dir, val: +z.val.toFixed(3), lo: z.lo, hi: z.hi })) };
}
const toolOpt = (P, holdH) => { const S = ST.tool.set; return { vmin: +S.vmin || 0, vmax: S.vmax > 0 ? +S.vmax : 0.5, warm: 300, maxWait: 40 * P.hms, hold: (holdH || 168) * HOUR }; };
const toolHold = () => { const C = (ST.accts[ownerUid()] || {}).lt || {}; return C.spHold || C.hold || 168; };
const TOOLU = { at: 0, list: [] };
async function toolUniverse(n) {                       // 成交額前 N 個 USDT 永續（每小時更新一次；穩定幣不算）
  if (Date.now() - TOOLU.at > HOUR || !TOOLU.list.length) {
    const r = await getJSON(`${BF}/fapi/v1/ticker/24hr`);
    TOOLU.list = (Array.isArray(r) ? r : []).filter(x => /USDT$/.test(x.symbol) && !x.symbol.includes('_') && !/^(USDC|FDUSD|TUSD|USDP|DAI|BUSD|USDE)USDT$/.test(x.symbol)).sort((a, b) => +b.quoteVolume - +a.quoteVolume).map(x => x.symbol); TOOLU.at = Date.now();
  }
  return TOOLU.list.slice(0, n);
}
function toolNotify(s) {                               // 進場通知（Discord）
  const P = TOOL_P[s.pair];
  const sym = s.sym.replace(/USDT$/, ''), d = s.dir > 0, B = ecoBlockInfo();   // 🗡 卡片（藍色邊框），樣式跟額外進場一樣
  const isF = s.rt === 'fvg', nm = isF ? 'FVG' : 'OB';   // 明確寫回踩的是 FVG 還是 OB（插針碰到 OB 又收回＝OB，止損也放 OB 外緣）
  const rt = ({ fvg: 'FVG（只回踩到 FVG，沒碰到 OB）', ob: 'OB（實體 K 收破 FVG，回踩到 OB）', both: 'OB（插針碰到 OB，又收回 FVG 裡）' })[s.rt] || nm;
  const slBy = s.slBy === 'fvg' || (!s.slBy && isF) ? 'FVG' : 'OB', edge = d ? '下緣' : '上緣', slPct = Math.abs(s.sl / s.entry - 1) * 100;
  const msg = xEmb(`🗡 ${sym}・${P.name} 回踩 ${nm}・${d ? '做多' : '做空'}`, 0x3b82f6,
    [xF('方向', d ? '🟢 做多' : '🔴 做空'), xF('進場', fpx(s.entry)), xF(`SL（${P.hn} ${slBy}${edge}）`, `${fpx(s.sl)}（${slPct.toFixed(2)}%）`), xF('TP（1:1）', fpx(s.tp)), xF('回踩', `${P.hn} ${rt}`), xF('結構', `${P.ln} ${s.tag || 'CHoCH／BOS'}`)],
    `${P.hn} FVG 數值 ${s.val.toFixed(2)}%・每走 1% 套保一次（第 1 次保本）`, s.entryAt || Date.now(),
    B ? `⏸ **特級交易這筆不下單**：美國數據（${ecoNames(B.list)}）前後 4 小時停單，${tw(B.until).slice(-11)} 恢復` : '');
  const seen = new Set();
  for (const uid of toolUsers()) { let h = ''; try { h = dec(ST.tool.hooks[uid] || ''); } catch (e) {} if (!h || seen.has(h)) continue; seen.add(h); dcSend(msg, { webhook: h }); }
}
/* ---------- 🗡 特級咒具回測：同一套策略，用歷史 K 線從頭跑；止損＝4H／1H FVG／OB 低點（做空＝高點）、止盈 1:1；槓桿、每筆保證金、初始資金、手續費、持有天數照「特級交易設定」 ---------- */
const TBT = { run: false, done: 0, total: 0, msg: '' };
async function toolKlRange(sym, iv, ms, from, to) {     // 分段抓一段期間的 K 線（只要已收盤的）
  const out = []; let s0 = from;
  while (s0 < to) {
    const r = await getJSON(`${BF}/fapi/v1/klines?symbol=${sym}&interval=${iv}&startTime=${s0}&limit=1500`);
    if (!Array.isArray(r) || !r.length) break;
    for (const x of r) { const t = +x[0]; if (t + ms <= Date.now() && (!out.length || t > out[out.length - 1].t)) out.push({ t, o: +x[1], h: +x[2], l: +x[3], c: +x[4] }); }
    const last = +r[r.length - 1][0]; if (r.length < 1500 || last + ms >= to) break; s0 = last + ms;
  }
  return out;
}
async function toolBacktest(X, cfg) {
  const S = ST.tool.set, days = [7, 14, 30].includes(+cfg.days) ? +cfg.days : 14, n = Math.max(5, Math.min(50, Math.round(+cfg.n || S.n || 10)));
  const L0 = X.A.lt, T = TS(X), lev = L0.spLev || L0.lev || 100, m = L0.spMargin || L0.margin || 0.3, cap0 = L0.spBudget > 0 ? L0.spBudget : 100, fee = ((ST.eq && ST.eq.fee) ?? 0.05) / 100;
  const start = Date.now() - days * 24 * HOUR, pairs = ['h4', 'h1'].filter(p => S[p]);
  const syms = await toolUniverse(n); TBT.total = syms.length; TBT.done = 0;
  const cand = [], cards = [];
  for (const sym of syms) {
    try {
      TBT.msg = sym;
      for (const pair of pairs) {
        const P = TOOL_P[pair], o = toolOpt(P, T.hold), from = start - (o.warm + 10) * P.lms;
        const L = await toolKlRange(sym, P.ltf, P.lms, from, Date.now()), H = await toolKlRange(sym, P.htf, P.hms, from - 520 * P.hms, Date.now());
        if (L.length < o.warm + 50 || H.length < 210) continue;
        for (const s of toolStrat(H, L, P, o).setups) {
          if (s.touchAt < start) continue;
          cards.push({ sym, pair, ...s });
          if (!s.entryAt) continue;
          const roe = s.dir * (s.xp / s.entry - 1) * lev * 100, pnl = m * roe / 100 - 2 * m * lev * fee;   // 損益（U）＝保證金 × 報酬率 − 開平倉手續費
          cand.push({ sym, pair, dir: s.dir, et: s.entryAt, entry: s.entry, sl: s.sl, tp: s.tp, xt: s.xt, how: s.st === 'entry' ? 'open' : s.how, roe, pnl, net: pnl / m * 100, slRoe: Math.abs(s.sl / s.entry - 1) * lev * 100 });
        }
      }
    } catch (e) { TBT.msg = `${sym}：${e.message}`; }
    TBT.done++;
  }
  cand.sort((a, b) => a.et - b.et);
  const sim = list => {                                // 資金模擬：照時間先後；同一個幣還開著就跳過；可用資金不夠也跳過
    const open = [], trades = [], eq = [[start, cap0]]; let cash = cap0, used = 0, peakEq = cap0, mdd = 0, maxOpen = 0, skipCoin = 0, skipCash = 0;
    const settle = until => {
      open.sort((a, b) => a.xt - b.xt);
      while (open.length && open[0].xt <= until && open[0].how !== 'open') {
        const t = open.shift(); used -= m; cash += t.pnl; eq.push([t.xt, +(cash).toFixed(4)]);
        peakEq = Math.max(peakEq, cash); mdd = Math.max(mdd, peakEq > 0 ? (peakEq - cash) / peakEq * 100 : 0);
      }
    };
    for (const c of list) {
      settle(c.et);
      if (open.some(o => o.sym === c.sym)) { skipCoin++; continue; }
      if (cash - used < m) { skipCash++; continue; }
      open.push(c); used += m; trades.push(c); maxOpen = Math.max(maxOpen, open.length);
    }
    settle(Infinity);
    return { trades, eq, endCap: cash + open.reduce((a, t) => a + t.pnl, 0), realCap: cash, mdd, maxOpen, skipCoin, skipCash };
  };
  const grp = L => { const done = L.filter(t => t.how !== 'open'), win = done.filter(t => t.pnl > 0).length, cnt = h => done.filter(t => t.how === h).length;
    return { n: L.length, done: done.length, win, rate: done.length ? +(win / done.length * 100).toFixed(1) : null, avg: done.length ? +(done.reduce((a, t) => a + t.net, 0) / done.length).toFixed(1) : null, sum: +L.reduce((a, t) => a + t.pnl, 0).toFixed(3), tp: cnt('tp'), sl: cnt('sl'), lock: cnt('lock'), hold: cnt('hold') }; };
  const R = sim(cand), trades = R.trades, sl = cand.map(c => c.slRoe).sort((a, b) => a - b);
  ST.tool.bt = {
    v: 5, at: Date.now(), start, end: Date.now(), days, coins: syms.length, pairs,
    rule: { hold: T.hold, lev, m, cap0, fee: fee * 100, vmin: +S.vmin || 0, vmax: S.vmax > 0 ? +S.vmax : 0.5 },
    all: grp(trades), byPair: { h4: grp(trades.filter(t => t.pair === 'h4')), h1: grp(trades.filter(t => t.pair === 'h1')) }, byDir: { long: grp(trades.filter(t => t.dir > 0)), short: grp(trades.filter(t => t.dir < 0)) },
    endCap: +R.endCap.toFixed(3), realCap: +R.realCap.toFixed(3), mdd: +R.mdd.toFixed(1), maxOpen: R.maxOpen, skipCoin: R.skipCoin, skipCash: R.skipCash, found: cand.length,
    funnel: { cards: cards.length, brk: cards.filter(c => c.brkAt || c.entryAt).length, entry: cards.filter(c => c.entryAt).length,
      body: cards.filter(c => c.wc === 'body' || c.wc === 'close').length, opp: cards.filter(c => c.wc === 'opp').length, bb: cards.filter(c => c.wc === 'bb').length, time: cards.filter(c => c.wc === 'time').length, live: cards.filter(c => ['touch0', 'touch', 'brk'].includes(c.st)).length,
      rt: { fvg: cards.filter(c => c.rt === 'fvg').length, both: cards.filter(c => c.rt === 'both').length, ob: cards.filter(c => c.rt === 'ob').length } },
    sl: sl.length ? { avg: +(sl.reduce((a, v) => a + v, 0) / sl.length).toFixed(1), med: +sl[Math.floor(sl.length / 2)].toFixed(1), max: +sl[sl.length - 1].toFixed(1), min: +sl[0].toFixed(1) } : null,
    eq: R.eq.length > 400 ? R.eq.filter((_, i) => i % Math.ceil(R.eq.length / 400) === 0 || i === R.eq.length - 1) : R.eq,
    trades: trades.slice(-300).reverse().map(t => ({ sym: t.sym, pair: t.pair, dir: t.dir, et: t.et, entry: t.entry, sl: t.sl, tp: t.tp, xt: t.xt, how: t.how, net: +t.net.toFixed(1), pnl: +t.pnl.toFixed(4) }))
  };
  dirty = true; TOOLV++;
}
/* ---------- 🗡 即時掃描：每根 5 分／15 分 K 收盤後跑一次策略，更新卡片；進場時發 Discord、特級交易下單；沒達成的卡片丟到「特級咒具歷史」 ---------- */
const TOOLR = { h4: 0, h1: 0, busy: false };
function toolArchive(c, why) {                         // 卡片結束 → 歷史（最新的在最前面，最多 300 筆）
  const T = ST.tool; delete T.cards[c.id];
  if (why) Object.assign(c, { st: 'fail', why, wc: 'gone', endAt: Date.now() });
  T.hist.unshift(c); T.hist.sort((a, b) => (b.endAt || 0) - (a.endAt || 0)); if (T.hist.length > 300) T.hist.length = 300;
}
setInterval(() => {                                    // 已進場的卡片：每 3 秒用即時價格看有沒有碰到止損／止盈，碰到就馬上移到歷史（不用等下一根 K 棒收盤）
  const T = ST.tool; let ch = false;
  for (const c of Object.values(T.cards)) {
    if (c.st !== 'entry') continue; const px = PX.map[c.sym]; if (!(px > 0)) continue;
    const now = Date.now(), lk0 = c.lk; c.xp = px;
    if (toolStep(c, px, now)) { toolArchive(c); ch = true; } else if (c.lk !== lk0) ch = true;
  }
  if (ch) { dirty = true; TOOLV++; }
}, 3000);
async function toolScan(pair) {
  const T = ST.tool, S = T.set, P = TOOL_P[pair], now = Date.now(), o = toolOpt(P, toolHold()); let n = 0, ch = false;
  const top = await toolUniverse(Math.max(1, Math.min(30, +S.n || 10))), mine = Object.values(T.cards).filter(c => c.pair === pair).map(c => c.sym);
  const syms = [...new Set([...top, ...mine])], inHist = new Set(T.hist.map(c => c.id));
  for (const sym of syms) {
    try {
      const L = await toolKl(sym, P.ltf, 1500, P.lms), H = await toolKl(sym, P.htf, 500, P.hms);
      if (L.length < o.warm + 50 || H.length < 210) continue;
      n++;
      { const a = L[L.length - 1], k = Math.round(24 * HOUR / P.lms), b0 = L[L.length - 1 - k]; T.px[sym] = { c: a.c, chg: b0 ? (a.c / b0.c - 1) * 100 : null, at: now }; }   // 卡片上的現價、24 小時漲跌
      const R = toolStrat(H, L, P, o), isTop = top.includes(sym), seen = new Set();
      if (isTop) T.wait[sym + '|' + pair] = R.wait; else delete T.wait[sym + '|' + pair];
      for (const s of R.setups) {
        const id = `${sym}|${pair}|${s.t}|${s.dir}`, old = T.cards[id]; seen.add(id);
        if (inHist.has(id) || (!old && !isTop)) continue;   // 已經在歷史裡；不在前 N 名的幣只追蹤原本的卡片
        // 這版之前就進場的單：照原本的止損追蹤（跟實盤的單一致），不要被新的止損規則重算
        if (old && old.st === 'entry' && !old.slBy && s.sl !== old.sl) { seen.delete(id); continue; }
        // 📐 斐波那契規則之前就進場的單：照原本的進場繼續追蹤（新規則重算會說沒進場，不要把它丟到歷史）
        if (old && old.entryAt && !s.entryAt) { seen.delete(id); continue; }
        const c = { ...(old || {}), id, sym, pair, ...s }; ch = ch || !old || old.st !== c.st;
        if (old && old.lk && c.st === 'entry' && (!c.lk || c.dir * (old.lk - c.lk) > 0)) c.lk = old.lk;   // 即時價格已經套保過的，不要被 K 棒重算蓋掉
        if (c.st === 'fail' || c.st === 'done') { if (!old && T.cleared && c.endAt < T.cleared) continue; toolArchive(c); inHist.add(id); continue; }   // 清除歷史之前就結束的不再放回去
        T.cards[id] = c;
        if (c.st === 'entry' && (!old || old.st !== 'entry') && now - c.entryAt < 3 * P.lms) {   // 剛進場的才通知、才下單（往回補的舊卡片不下單）
          toolNotify(c);
          for (const XA of allX()) if (XA.A.lt.sp && toolOkUid(XA.uid)) ltFlipOpen(XA, { id, sym, dir: c.dir, abN: 0, src: 'tool', ttype: 'fvg', tpair: pair, last: c.entry, sl: c.sl, tp: c.tp }).catch(e => log('特級交易下單失敗', XA.uid, sym, e.message));
        }
      }
      for (const c of Object.values(T.cards)) {          // 這次沒算到的卡片（資料範圍外）：已進場的照止損／止盈／到期自己追；還沒進場的結束
        if (c.pair !== pair || c.sym !== sym || seen.has(c.id)) continue;
        if (c.st !== 'entry') { toolArchive(c, '超出追蹤的資料範圍'); ch = true; continue; }
        for (const b of L) {
          if (b.t + P.lms <= (c.chk || c.entryAt)) continue;
          const path = b.c >= b.o ? [b.o, b.l, b.h, b.c] : [b.o, b.h, b.l, b.c], ct = b.t + P.lms;
          for (const p of path) { if (toolStep(c, p, ct)) break; }
          if (c.st === 'entry' && ct - c.entryAt >= o.hold) Object.assign(c, { st: 'done', how: 'hold', xt: ct, xp: b.c, endAt: ct });
          if (c.st !== 'entry') break; c.chk = ct; c.xp = b.c; c.xt = ct;
        }
        if (c.st === 'done') { toolArchive(c); ch = true; }
      }
    } catch (e) { T.scan.err = `${sym}：${e.message}`; }
  }
  for (const key of Object.keys(T.wait)) if (key.endsWith('|' + pair) && !top.includes(key.split('|')[0])) delete T.wait[key];
  T.scan = { ...T.scan, at: Date.now(), coins: n, n: top.length };
  dirty = true; TOOLV++;
}
setInterval(async () => {                              // 每根 5 分／15 分 K 收盤後約 20 秒掃一次
  if (TOOLR.busy) return;
  const t = Date.now() - 20000, S = ST.tool.set;
  for (const pair of ['h1', 'h4']) {
    const ms = TOOL_P[pair].lms, slot = Math.floor(t / ms);
    if (!S[pair] || slot <= TOOLR[pair]) continue;
    TOOLR[pair] = slot; TOOLR.busy = true;
    try { ST.tool.scan.err = ''; await toolScan(pair); } catch (e) { ST.tool.scan.err = e.message; } finally { TOOLR.busy = false; }
  }
}, 15000);

/* ======================== 🧩 型態雷達：偵測（機器人 ①）＋驗證（機器人 ③）。只顯示、不下單 ========================
   轉折點：ZigZag（反向走超過 PAT_K 倍 ATR14 才算一個高點／低點，只用已收盤的 K 棒，不偷看未來）。
   每確認一個新的轉折點，就看「最後幾個轉折點」是不是某個型態只差最後一點：是的話發出「可能出現」，附上最後一點預計的價格區。
   驗證分兩關：① 形成：價格走到預計的價格區（先往反方向突破最後一個轉折點、或等太久＝沒形成）
              ② 達標：形成之後，先到目標價＝達標；先到止損價＝失效；太久都沒到＝逾時（照當時的漲跌記下來）
   每一筆都記下形成之後價格最多往對的方向跑了幾 %（mfe）、最多往錯的方向跑了幾 %（mae）、結束時是幾 %。 */
const PAT_K = 2.5;
const PAT_NAME = { xabcd: 'XABCD 形態', cypher: '賽福形態', hs: '頭肩形態', abcd: 'ABCD 形態', tri: '三角形態', drive3: '三驅動形態', ew5: '艾略特脈衝波 (1-5)', ewabc: '艾略特修正浪 (A-B-C)', ewtri: '艾略特三角波 (A-E)', wxy: '艾略特雙重組合浪 (W-X-Y)', wxyxz: '艾略特三重組合浪 (W-X-Y-X-Z)' };
const PAT_LIST = Object.keys(PAT_NAME);
// Wilder ATR，每一根都有值（前 n 根用簡單平均）
function patAtr(B, n = 14) {
  const a = new Array(B.length); let s = 0;
  for (let i = 0; i < B.length; i++) {
    const tr = i ? Math.max(B[i].h - B[i].l, Math.abs(B[i].h - B[i - 1].c), Math.abs(B[i].l - B[i - 1].c)) : B[i].h - B[i].l;
    if (i < n) { s += tr; a[i] = s / (i + 1); } else a[i] = (a[i - 1] * (n - 1) + tr) / n;
  }
  return a;
}
// 轉折點 { i：在第幾根、p：價格、d：+1 高點／-1 低點、ci：在第幾根收盤時確認 }
function patZig(B, k = PAT_K) {
  const A = patAtr(B), P = []; if (B.length < 20) return P;
  let d = 0, ei = 0, ep = 0, li = 0, lp = B[0].l, hi = 0, hp = B[0].h;
  for (let i = 1; i < B.length; i++) {
    const b = B[i], th = k * A[i];
    if (d === 0) {
      // 一開始：先看往哪邊走超過門檻
      if (b.h > hp) { hp = b.h; hi = i; } if (b.l < lp) { lp = b.l; li = i; }
      if (hp - lp >= th) { if (hi > li) { P.push({ i: li, p: lp, d: -1, ci: i }); d = 1; ei = hi; ep = hp; } else { P.push({ i: hi, p: hp, d: 1, ci: i }); d = -1; ei = li; ep = lp; } }
      continue;
    }
    if (d > 0) {
      if (b.h >= ep) { ep = b.h; ei = i; }
      else if (ep - b.l >= th) { P.push({ i: ei, p: ep, d: 1, ci: i }); d = -1; let m = ei + 1; for (let q = ei + 1; q <= i; q++) if (B[q].l < B[m].l) m = q; ei = m; ep = B[m].l; }
    } else {
      if (b.l <= ep) { ep = b.l; ei = i; }
      else if (b.h - ep >= th) { P.push({ i: ei, p: ep, d: -1, ci: i }); d = 1; let m = ei + 1; for (let q = ei + 1; q <= i; q++) if (B[q].h > B[m].h) m = q; ei = m; ep = B[m].h; }
    }
  }
  return P;
}
// patR：c 回撤 a→b 的幾倍；patBy：v 在 ref 的 dir 方向那一邊；patAbc：一段 a-b-c（b 回撤 0.382～0.886、c 超過 a）
const patR = (a, b, c) => Math.abs(c - b) / Math.abs(b - a);
const patIn = (v, lo, hi) => v >= lo && v <= hi;
const patBy = (v, ref, dir) => dir * (v - ref) > 0;
function patAbc(o, a, b, c) { return patIn(patR(o, a, b), 0.382, 0.886) && patBy(c, a, Math.sign(a - o)); }
/* 每個型態：pts＝已形成的轉折點（價格），最後一點 F 還沒出現。回傳 { z：F 預計的價格區 [a,b]、tgf：形成後的目標價（用 F＝價格區近端算）、sl／slx：止損價、have／wait：說明 }
   F 的方向：最後一個轉折點是高點 → F 是低點 → 之後看漲（s＝+1）；反過來看跌（s＝-1） */
const PAT_DEF = {
  xabcd: { n: 4, f(p) {
    const [X, A, B, C] = p, b = patR(X, A, B), c = patR(A, B, C);
    if (!patIn(c, 0.382, 0.886) || b >= 1) return null;
    const T = [['加特利', 0.58, 0.66, 0.75, 0.82], ['蝙蝠', 0.38, 0.52, 0.85, 0.92], ['蝴蝶', 0.75, 0.82, 1.25, 1.42], ['螃蟹', 0.52, 0.66, 1.55, 1.68]].find(t => patIn(b, t[1], t[2]));
    if (!T) return null;
    const z = [A + (X - A) * T[3], A + (X - A) * T[4]], xa = Math.abs(A - X);
    return { z, sub: T[0], tgf: D => D + 0.382 * (A - D), slx: 0.1 * xa, have: 'X、A、B、C 已形成', wait: '等 D 點' };
  } },
  cypher: { n: 4, f(p) {
    const [X, A, B, C] = p, b = patR(X, A, B), e = Math.abs(C - X) / Math.abs(A - X);
    if (!patIn(b, 0.382, 0.618) || !patIn(e, 1.13, 1.414) || !patBy(C, A, Math.sign(A - X))) return null;
    const z = [C + (X - C) * 0.75, C + (X - C) * 0.82];
    return { z, tgf: D => D + 0.382 * (C - D), slx: 0.1 * Math.abs(C - X), have: 'X、A、B、C 已形成', wait: '等 D 點（XC 的 0.786）' };
  } },
  hs: { n: 5, f(p) {
    // s＝+1 頭肩頂（肩、頭是高點）；ln＝頸線外側那一邊（頂：比較低的頸線點）
    const [L0, LS, N1, H, N2] = p, s = Math.sign(LS - L0);
    const nk = s > 0 ? Math.max(N1, N2) : Math.min(N1, N2), ln = s > 0 ? Math.min(N1, N2) : Math.max(N1, N2), h = s * (H - nk);
    if (!(h > 0) || s * (H - LS) < 0.15 * h || s * (LS - nk) < 0.4 * h || Math.abs(N2 - N1) > 0.4 * h || s * (ln - L0) <= 0) return null;
    let a = LS - s * 0.35 * h, b = LS + s * 0.35 * h; if (s * (b - (H - s * 0.1 * h)) > 0) b = H - s * 0.1 * h; if (s * (a - (nk + s * 0.3 * h)) < 0) a = nk + s * 0.3 * h;
    if (s * (b - a) <= 0) return null;
    const neck = (N1 + N2) / 2;
    return { z: [a, b], name: s > 0 ? '頭肩頂' : '頭肩底', tgf: () => neck, sl: H, tgw: '跌破頸線', tgw2: '突破頸線', have: '左肩、頭已形成', wait: `等右肩（頸線 ${fpx(neck)}）` };
  } },
  abcd: { n: 3, f(p) {
    const [A, B, C] = p, c = patR(A, B, C);
    if (!patIn(c, 0.382, 0.886)) return null;
    const z = [C + (B - A) * 1.0, C + (B - A) * 1.272];
    return { z, tgf: D => D + 0.382 * (C - D), slx: 0.1 * Math.abs(B - A), have: 'A、B、C 已形成', wait: '等 D 點（AB＝CD）' };
  } },
  tri: { n: 4, f(p) { return patTri(p, 3, 'A、B、C 已形成', '等 D 點'); } },
  ewtri: { n: 6, f(p) { return patTri(p, 5, '0、A、B、C、D 已形成', '等 E 浪'); } },
  drive3: { n: 5, f(p) {
    const [X, D1, A, D2, B] = p;
    if (!patIn(patR(X, D1, A), 0.5, 0.886) || !patIn(Math.abs(D2 - A) / Math.abs(A - D1), 1.13, 1.618) || !patIn(patR(A, D2, B), 0.5, 0.886) || !patBy(D2, D1, Math.sign(D1 - X))) return null;
    const z = [B + (D2 - B) * 1.272, B + (D2 - B) * 1.618];
    return { z, tgf: D => D + 0.382 * (B - D), slx: 0.1 * Math.abs(D2 - B), have: '第 1、2 驅動已形成', wait: '等第 3 驅動' };
  } },
  ew5: { n: 5, f(p) {
    const [W0, W1, W2, W3, W4] = p, u = Math.sign(W1 - W0), l1 = Math.abs(W1 - W0), l3 = Math.abs(W3 - W2);
    if (!patIn(patR(W0, W1, W2), 0.236, 0.886) || l3 < l1 || !patBy(W3, W1, u) || !patIn(patR(W2, W3, W4), 0.236, 0.618) || !patBy(W4, W1, u)) return null;
    let a = W4 + u * l1 * 0.618, b = W4 + u * l1 * 1.0; if (u * (a - W3) < 0) a = W3;
    if (u * (b - a) <= 0) return null;
    return { z: [a, b], tgf: F => F - 0.382 * (F - W0), slx: 0.1 * l1, have: '1～4 浪已形成', wait: '等第 5 浪' };
  } },
  ewabc: { n: 4, f(p) {
    const [P0, O, A, B] = p, l = Math.abs(A - O);
    if (Math.abs(O - P0) < 1.2 * l || !patIn(patR(O, A, B), 0.382, 0.886)) return null;
    let a = B + (A - O) * 1.0, b = B + (A - O) * 1.618; if (!patBy(a, A, Math.sign(A - O))) a = A;
    return { z: [a, b], tgf: C => C + 0.618 * (O - C), slx: 0.1 * l, have: 'A、B 浪已形成', wait: '等 C 浪' };
  } },
  wxy: { n: 7, f(p) {
    const [O, a, b, W, X, ya, yb] = p, lw = Math.abs(W - O);
    if (!patAbc(O, a, b, W) || !patIn(patR(O, W, X), 0.382, 0.886) || !patIn(patR(X, ya, yb), 0.382, 0.886)) return null;
    const z = patZi([yb + (ya - X) * 1.0, yb + (ya - X) * 1.618], [X + (W - O) * 0.618, X + (W - O) * 1.272]); if (!z) return null;
    return { z, tgf: F => F + 0.618 * (O - F), slx: 0.1 * lw, have: 'W、X 浪已形成，Y 浪走到一半', wait: '等 Y 浪結束' };
  } },
  wxyxz: { n: 11, f(p) {
    const [O, a, b, W, X1, ya, yb, Y, X2, za, zb] = p, lw = Math.abs(W - O);
    if (!patAbc(O, a, b, W) || !patAbc(X1, ya, yb, Y) || !patIn(patR(O, W, X1), 0.382, 0.886) || !patIn(patR(X1, Y, X2), 0.382, 0.886) || !patIn(patR(X2, za, zb), 0.382, 0.886)) return null;
    const z = patZi([zb + (za - X2) * 1.0, zb + (za - X2) * 1.618], [X2 + (W - O) * 0.618, X2 + (W - O) * 1.272]); if (!z) return null;
    return { z, tgf: F => F + 0.618 * (O - F), slx: 0.1 * lw, have: 'W、X、Y、X 浪已形成，Z 浪走到一半', wait: '等 Z 浪結束' };
  } },
};
// 兩個價格區的交集（沒有交集回傳 null）
function patZi(a, b) {
  const lo = Math.max(Math.min(...a), Math.min(...b)), hi = Math.min(Math.max(...a), Math.max(...b));
  return hi > lo ? [lo, hi] : null;
}
// 收斂三角形：每一段都比上一段短；進三角形之前的那段要比第一段長（有趨勢）；最後一點回撤上一段 0.5～0.9（不超過上一個點）
function patTri(p, legs, have, wait) {
  const P0 = p[0], q = p.slice(1), L = []; for (let i = 1; i < q.length; i++) L.push(Math.abs(q[i] - q[i - 1]));
  if (L.length !== legs - 1 || Math.abs(q[0] - P0) < L[0]) return null;
  for (let i = 1; i < L.length; i++) if (!patIn(L[i] / L[i - 1], 0.4, 0.95)) return null;
  const c = q[q.length - 2], d = q[q.length - 1], z = [d + (c - d) * 0.5, d + (c - d) * 0.9];
  return { z, tgf: () => d, sl: c, have, wait, tgw: '突破三角形上緣', tgw2: '跌破三角形下緣' };
}
/* 用目前確認過的轉折點找「只差最後一點」的型態（P 的最後一個＝剛確認的轉折點）。
   s：最後一個是高點 → F 是低點 → 之後看漲；zn＝價格區的近端（先碰到的那一邊）；價格區要在最後一個轉折點的 F 那一邊 */
function patFind(P) {
  const out = [];
  for (const k of PAT_LIST) {
    const D = PAT_DEF[k]; if (P.length < D.n) continue;
    const pts = P.slice(-D.n), r = D.f(pts.map(x => x.p)); if (!r) continue;
    const s = pts[pts.length - 1].d;
    const z = [Math.min(...r.z), Math.max(...r.z)], zn = s > 0 ? z[1] : z[0], zf = s > 0 ? z[0] : z[1];
    if (s * (pts[pts.length - 1].p - zn) <= 0) continue;
    const tg = r.tgf(zn), sl = r.sl != null ? r.sl : zf - s * r.slx;
    if (!(s * (tg - zn) > 0) || !(s * (zn - sl) > 0)) continue;
    out.push({ pat: k, s, sub: r.sub || '', name: r.name || '', tgw: (s > 0 ? r.tgw : r.tgw2) || '', z, zn, zf, tg, sl, have: r.have, wait: r.wait, pts: pts.map(x => ({ i: x.i, p: x.p })) });
  }
  return out;
}
// 例如「看漲 XABCD 形態（加特利）」「頭肩頂」；艾略特脈衝波用浪本身的方向叫（第 5 浪往上＝上漲脈衝波，之後預期回檔）
function patLabel(x) {
  if (x.name) return x.name;
  if (x.pat === 'ew5') return `${x.s < 0 ? '上漲' : '下跌'} ${PAT_NAME.ew5}`;
  return `${x.s > 0 ? '看漲' : '看跌'} ${PAT_NAME[x.pat]}${x.sub ? `（${x.sub}）` : ''}`;
}
/* 驗證：一個價格一個價格往下看（K 棒裡照 開→低→高→收／開→高→低→收 的順序走；即時價格也用這個），更新狀態。結束了回傳 true。
   ext＝最後一點實際走到哪裡（最深的價格） */
function patPx(g, p, ct) {
  const s = g.s;
  if (g.st === 'wait') {
    if (s * (p - g.inv) > 0) return patEnd(g, 'nf', ct, p, '還沒走到價格區，就往反方向突破最後一個轉折點');
    if (s * (g.zn - p) >= 0) { g.st = 'form'; g.formAt = ct; g.formPx = g.zn; g.nb = 0; g.mfe = 0; g.mae = 0; g.ext = g.zn; }
  }
  if (g.st === 'form') {
    const pc = s * (p / g.formPx - 1) * 100; if (pc > g.mfe) g.mfe = pc; if (-pc > g.mae) g.mae = -pc;
    if (s * (g.ext - p) > 0) g.ext = p;
    if (s * (p - g.tg) >= 0) return patEnd(g, 'win', ct, g.tg, '到目標價');
    if (s * (g.sl - p) >= 0) return patEnd(g, 'loss', ct, g.sl, '先到止損價');
  }
  return false;
}
// 一根收完的 K 棒
function patStep(g, b, ct) {
  const path = b.c >= b.o ? [b.o, b.l, b.h, b.c] : [b.o, b.h, b.l, b.c];
  g.nb = (g.nb || 0) + 1;
  for (const p of path) if (patPx(g, p, ct)) return true;
  if (g.st === 'wait' && g.nb >= g.maxW) return patEnd(g, 'nf', ct, b.c, `等了 ${g.maxW} 根 K 棒還沒走到價格區`);
  if (g.st === 'form' && g.nb >= g.maxH) return patEnd(g, 'exp', ct, b.c, `形成後 ${g.maxH} 根 K 棒都沒到目標或止損`);
  return false;
}
function patEnd(g, st, ct, px, why) {
  g.st = st; g.endAt = ct; g.endPx = px; g.why = why;
  if (g.formPx) { g.pct = +(g.s * (px / g.formPx - 1) * 100).toFixed(3); g.mfe = +g.mfe.toFixed(3); g.mae = +g.mae.toFixed(3); }
  return true;
}
/* 從一段 K 棒裡產生訊號（回測和即時都用這個）：每確認一個轉折點就找型態。
   確認轉折點的那根收盤已經在價格區裡（或過頭）：不算「可能出現」 */
function patSignals(B, from = 0) {
  const P = patZig(B), out = [];
  for (let j = 0; j < P.length; j++) {
    const ci = P[j].ci; if (ci < from) continue;
    const seen = P.slice(0, j + 1), leg = Math.max(3, seen[j].i - (seen[j - 1] ? seen[j - 1].i : seen[j].i - 10));
    for (const x of patFind(seen)) {
      if (x.s * (B[ci].c - x.zn) <= 0) continue;
      const maxW = Math.max(10, Math.min(150, Math.round(leg * 2.5)));
      out.push({ ...x, ci, at: B[ci].t, inv: seen[j].p, maxW, maxH: maxW * 3, st: 'wait' });
    }
  }
  return out;
}
/* ---------- 🧩 型態雷達：前 15 大幣 × 5 個週期（5m／15m／30m／60m／240m）。開機先用歷史 K 棒回測一遍（勝率一開始就有數字），之後每根 K 棒收盤就掃；
   Ultron AI 的預測（GitHub 上的 ultron-data、ultron-fast 分支）在訊號出現的時候記一份，統計「Ultron 也預測會走到價格區」時的勝率。
   PAT_TFN＝畫面上的叫法；PAT_V：偵測規則改了就加 1（開機重新回測、舊的統計清掉）；PAT_FB：Ultron 讀不到的時候用 ---------- */
const PAT_TF = { '5m': 5 * 60000, '15m': 15 * 60000, '30m': 30 * 60000, '1h': HOUR, '4h': 4 * HOUR };
const PAT_TFN = { '5m': '5m', '15m': '15m', '30m': '30m', '1h': '60m', '4h': '240m' };
const PAT_V = 1;
const PAT_REPO = 'moocow0216-lab/trace-back';
const PAT_FB = ['BTCUSDT', 'ETHUSDT', 'BNBUSDT', 'XRPUSDT', 'SOLUSDT', 'TRXUSDT', 'DOGEUSDT', 'ADAUSDT', 'HYPEUSDT', 'LINKUSDT', 'BCHUSDT', 'XLMUSDT', 'ZECUSDT', 'LTCUSDT', 'AVAXUSDT'];
const PATR = { busy: false, slot: {}, scanAt: 0, err: '', seed: { run: false, done: 0, total: 0 }, ult: { at: 0, s: {}, syms: [] } };
function patSt() {
  if (!ST.pat || ST.pat.v !== PAT_V) ST.pat = { v: PAT_V, act: [], hist: [], stat: {}, last: {}, seedAt: 0, syms: [] };
  return ST.pat;
}
// Ultron AI 的最新預測（兩個分支合在一起；5 分鐘讀一次）
async function patUltron() {
  if (Date.now() - PATR.ult.at < 5 * 60000) return PATR.ult;
  const one = async br => { try { const r = await fetch(`https://raw.githubusercontent.com/${PAT_REPO}/${br}/ultron.json?t=${Date.now()}`, { signal: AbortSignal.timeout(15000) }); return r.ok ? await r.json() : null; } catch (e) { return null; } };
  const [a, b] = await Promise.all([one('ultron-data'), one('ultron-fast')]), s = {};
  for (const j of [a, b]) if (j && j.s) for (const [k, v] of Object.entries(j.s)) Object.assign(s[k] || (s[k] = {}), v);
  PATR.ult = { at: Date.now(), s, syms: (a && a.syms) || PATR.ult.syms || [] };
  return PATR.ult;
}
// 跟 Ultron AI 同一批幣（市值前 15 大，不含黃金），而且幣安有合約的
async function patSyms() {
  const U = await patUltron().catch(() => PATR.ult);
  let all = []; try { all = await toolUniverse(1000); } catch (e) {}
  const ok = new Set(all);
  return [...new Set([...(U.syms || []).filter(s => s !== 'XAUUSDT'), ...PAT_FB])].filter(s => !ok.size || ok.has(s)).slice(0, 10);   // 前 10 大幣
}
const patRd = v => +(+v).toPrecision(8);
// 引擎找到的型態 → 一筆訊號（轉折點換成時間，K 棒範圍換了也認得出是同一個）
function patMake(sym, tf, B, x) {
  const ms = PAT_TF[tf], at = B[x.ci].t + ms;
  return { id: `${sym}|${tf}|${x.pat}|${B[x.pts[0].i].t}|${B[x.pts[x.pts.length - 1].i].t}`, sym, tf, pat: x.pat, label: patLabel(x), s: x.s,
    z: x.z.map(patRd), zn: patRd(x.zn), tg: patRd(x.tg), sl: patRd(x.sl), have: x.have, wait: x.wait, tgw: x.tgw, inv: patRd(x.inv),
    pts: x.pts.map(q => ({ t: B[q.i].t, p: patRd(q.p) })), at, chk: at, maxW: x.maxW, maxH: x.maxH, st: 'wait', nb: 0 };
}
// 訊號出現的時候，Ultron 對同一個幣、同一個週期的預測（太舊的不算）；reach：Ultron 預測的走勢會不會碰到價格區
function patUlt(g) {
  const U = PATR.ult.s[g.sym], r = U && U[g.tf]; if (!r || !(r.last > 0)) return null;
  if (Math.abs(g.at - r.t) > Math.max(3 * PAT_TF[g.tf], 45 * 60000)) return null;
  return { chg: r.chg, end: r.end, hi: r.hi, lo: r.lo, up: r.up, due: r.due, t: r.t, h: r.h, reach: g.s > 0 ? r.lo <= g.zn : r.hi >= g.zn };
}
// 結束的訊號算進統計（型態 × 週期）；u／un：Ultron 預測會／不會走到價格區時的 [次數, 形成, 達標, 失效]
function patCount(g) {
  const P = patSt(), k = `${g.pat}|${g.tf}`;
  const S = P.stat[k] || (P.stat[k] = { n: 0, form: 0, nf: 0, win: 0, loss: 0, exp: 0, mfe: 0, mae: 0, pct: 0, lv: 0, u: [0, 0, 0, 0], un: [0, 0, 0, 0] });
  S.n++; if (g.live) S.lv++;
  if (g.st === 'nf') S.nf++; else { S.form++; S[g.st]++; S.mfe += g.mfe || 0; S.mae += g.mae || 0; S.pct += g.pct || 0; }
  if (g.ult) { const U = g.ult.reach ? S.u : S.un; U[0]++; if (g.st !== 'nf') U[1]++; if (g.st === 'win') U[2]++; if (g.st === 'loss') U[3]++; }
}
// 歷史回顧要看比較久：有形成的（達標／失效／逾時）留 800 筆，沒形成的只留 200 筆
function patTrim(P) {
  let f = 0, n = 0;
  P.hist = P.hist.filter(g => g.st === 'nf' ? ++n <= 200 : ++f <= 800);
}
// 訊號結束：拿出追蹤清單、算進統計、放到歷史
function patClose(g) {
  const P = patSt(); P.act = P.act.filter(a => a !== g); patCount(g);
  delete g.chk; delete g.inv; P.hist.unshift(g); if (P.hist.length > 1000) patTrim(P);
}
// 用收完的 K 棒把訊號往下推（只看 chk 之後的）。lf：這根 K 棒裡是即時價格先碰到價格區的 → K 棒前半段的高低點發生在形成之前，只拿收盤價判斷
function patWalk(g, B, ms) {
  for (const b of B) {
    const ct = b.t + ms; if (ct <= g.chk) continue;
    if (g.lf && g.formAt > b.t && g.formAt <= ct) { g.lf = 0; g.nb++; if (patPx(g, b.c, ct)) return true; g.chk = ct; continue; }
    if (patStep(g, b, ct)) return true;
    g.chk = ct;
  }
  return false;
}
// 🔔 型態雷達 Discord 通知：24 小時內即時找到、還沒結束的型態，Ultron 預測同方向（放行）而且這個型態在這個週期累積勝率 > 50%（至少 5 筆有結果）→ 每個帳號的 Discord 各傳一次（同一筆只傳一次）
function patWr(g) { const S = patSt().stat[`${g.pat}|${g.tf}`], dn = S ? S.win + S.loss : 0; return dn >= 5 ? { w: S.win / dn * 100, win: S.win, loss: S.loss } : null; }
function patDc(g) {
  if (g.dc || !g.live || (g.st !== 'wait' && g.st !== 'form') || Date.now() - g.at > 24 * HOUR) return;
  const u = g.ult || patUlt(g); if (!u || (u.chg >= 0) !== (g.s > 0)) return;
  const W = patWr(g); if (!W || W.w <= 50) return;
  g.dc = Date.now(); dirty = true;
  const up = g.s > 0, nm = g.sym.replace(/USDT$/, ''), lo = Math.min(...g.z), hi = Math.max(...g.z), px = PX.map[g.sym];
  dcAll(`🧩 **型態雷達｜Ultron 放行** ${up ? '🟢 做多' : '🔴 做空'}\n` +
    `**${mdEsc(nm)} ${PAT_TFN[g.tf]}**　${mdEsc(g.label)}\n` +
    `累積勝率 **${W.w.toFixed(0)}%**（達標 ${W.win}／失效 ${W.loss}）\n` +
    `進場區 **${fpx(lo)}～${fpx(hi)}**${g.st === 'form' ? '（已經走到價格區）' : '（等價格走到這裡）'}${px > 0 ? `　現價 ${fpx(px)}` : ''}\n` +
    `止盈 **${fpx(g.tg)}**　止損 **${fpx(g.sl)}**\n` +
    `Ultron 預測：${u.chg >= 0 ? '▲ +' : '▼ −'}${Math.abs(u.chg).toFixed(2)}%，到 ${fpx(u.end)}\n` +
    `時間 ${tw(Date.now())}（台北）\n-# 只是型態偵測和統計，不是投資建議，系統不會自動下單`, N => N.enabled && N.pat !== false);
}
// 機器人 ①：一個週期掃一輪（15 個幣）；第一次掃一個視窗只看最後一根
async function patScan(tf) {
  const P = patSt(), ms = PAT_TF[tf], syms = await patSyms(); if (syms.length) P.syms = syms;
  await patUltron().catch(() => {});
  for (const sym of P.syms) {
    let B; try { B = await toolKl(sym, tf, 600, ms); } catch (e) { PATR.err = `${sym} ${tf}：${e.message}`; continue; }
    if (B.length < 200) continue;
    const key = sym + '|' + tf, last = P.last[key] || 0, from = last ? B.findIndex(b => b.t > last) : B.length - 1;
    if (from >= 0) for (const x of patSignals(B, from)) {
      const g = patMake(sym, tf, B, x); if (P.act.some(a => a.id === g.id) || P.hist.some(a => a.id === g.id)) continue;
      g.ult = patUlt(g); g.live = 1; P.act.push(g);
    }
    for (const g of P.act.filter(a => a.sym === sym && a.tf === tf)) if (patWalk(g, B, ms)) patClose(g); else patDc(g);
    P.last[key] = B[B.length - 1].t;
  }
  if (P.act.length > 250) { P.act.sort((a, b) => b.at - a.at); P.act.length = 250; }
  PATR.scanAt = Date.now(); dirty = true;
}
// 開機（或規則改版）：用歷史 K 棒回測一遍，勝率一開始就有數字；還沒結束的接著即時追蹤
async function patSeed() {
  const P = patSt(); if (P.seedAt || PATR.seed.run) return;
  PATR.seed.run = true;
  try {
    const syms = await patSyms(); if (syms.length) P.syms = syms;
    const jobs = []; for (const tf of Object.keys(PAT_TF)) for (const sym of P.syms) jobs.push([sym, tf]);
    PATR.seed.total = jobs.length; PATR.seed.done = 0;
    for (const [sym, tf] of jobs) {
      const ms = PAT_TF[tf], n = tf === '4h' ? 1500 : 3000, now = Date.now();
      try {
        const B = await toolKlRange(sym, tf, ms, now - n * ms, now);
        if (B.length >= 300) {
          for (const x of patSignals(B, 100)) {
            const g = patMake(sym, tf, B, x); if (P.act.some(a => a.id === g.id)) continue;
            if (patWalk(g, B, ms)) patClose(g); else P.act.push(g);
          }
          P.last[sym + '|' + tf] = B[B.length - 1].t;
        }
      } catch (e) { log('型態雷達回測失敗', sym, tf, e.message); }
      PATR.seed.done++; await sleep(500);
    }
    P.hist.sort((a, b) => (b.endAt || 0) - (a.endAt || 0)); patTrim(P);
    P.seedAt = Date.now(); dirty = true;
    log('型態雷達回測完成', Object.values(P.stat).reduce((a, s) => a + s.n, 0), '筆，追蹤中', P.act.length);
  } finally { PATR.seed.run = false; }
}
// 開機 2 分鐘後回測（讓交易的部分先跑起來）
setTimeout(() => { patSeed().catch(e => log('型態雷達回測失敗', e.message)); }, 2 * 60000);
// 每根 K 棒收盤後約 25 秒掃一次（回測還沒跑完就先不掃）
setInterval(async () => {
  if (PATR.busy || PATR.seed.run || !patSt().seedAt) return;
  const t = Date.now() - 25000;
  for (const tf of Object.keys(PAT_TF)) {
    const slot = Math.floor(t / PAT_TF[tf]); if (slot <= (PATR.slot[tf] || 0)) continue;
    PATR.slot[tf] = slot; PATR.busy = true;
    try { PATR.err = ''; await patScan(tf); } catch (e) { PATR.err = e.message; log('型態雷達掃描失敗', tf, e.message); } finally { PATR.busy = false; }
  }
}, 15000);
// 每 5 秒用即時價格看：有沒有走到價格區、到目標價、到止損價（不用等 K 棒收盤）
setInterval(() => {
  if (!ST.pat || PATR.seed.run) return; const now = Date.now(); let ch = false;
  for (const g of [...ST.pat.act]) {
    const p = PX.map[g.sym]; if (!(p > 0)) continue; const st0 = g.st;
    if (patPx(g, p, now)) { patClose(g); ch = true; } else if (g.st !== st0) { g.lf = 1; ch = true; }
  }
  if (ch) dirty = true;
}, 5000);
// 給網頁的：追蹤中（已形成的排前面）、最近結束的、統計
function patView(nh) {
  const P = patSt(), S = PATR.seed, on = new Set(P.syms), act = P.act.filter(g => !on.size || on.has(g.sym)).sort((a, b) => (a.st === b.st ? b.at - a.at : a.st === 'form' ? -1 : 1)).slice(0, 150);
  const px = {}; for (const s of P.syms) if (PX.map[s] > 0) px[s] = PX.map[s];
  return { v: PAT_V, syms: P.syms, tfs: PAT_TFN, names: PAT_NAME, act, hist: P.hist.slice(0, Math.max(10, Math.min(1000, +nh || 60))), stat: P.stat,
    seed: { run: S.run, done: S.done, total: S.total, at: P.seedAt }, scanAt: PATR.scanAt, err: PATR.err, px, ultAt: PATR.ult.at, now: Date.now() };
}

/* ======================== 💳 月費（USDT TRC20 自動確認）：方案（1／3／12 個月）、邀請碼、免費名單、到期寬限、退款、自己認領、備份 ========================
   自動確認：每張付款單的金額帶專屬 2 位小數尾數（例如 200.38），伺服器每分鐘查收款地址收到的 USDT，金額一樣的那筆就是那張單。
   金額不對：用尾數或「之前付過款的錢包地址」認出是誰 → 全額退回（由擁有者用收款錢包轉回，系統確認）。 */
const USDT_TRC20 = 'TR7NHqjeKQxGTCi8q8ZY4pL8otSzgjLj6t', TRONGRID = process.env.TRONGRID || 'https://api.trongrid.io', GRACE = 24 * HOUR;
/* ---------- 📜 購買前須知、服務條款（定型化契約）、個人資料告知事項：2026-11-10 正式版 ----------
   條款有版本號：下單時要勾選 5 項確認，並且送出「看到的版本」；版本不同（剛好改版）就請他重新閱讀。每個版本的全文都留在 B.termsHist，誰同意哪一版記在付款單和帳號上。 */
const TERMS_VER = '2026-11-10';
const LEGAL = {
  notice: [
    ['這是什麼服務', 'QEVRAX 是一套交易訊號偵測和自動下單的軟體工具。它用你自己提供的 Bitunix API 金鑰，在你自己的帳戶裡下單。我們不保管你的資金，也不是代客操作。'],
    ['不保證獲利', '加密貨幣合約價格波動很大，用槓桿可能在短時間內虧損，甚至被強制平倉。過去的績效不代表未來，所有交易的盈虧都由你自己承擔。'],
    ['系統可能出錯', '網路、交易所或程式問題，都可能造成訊號延遲、下單失敗或成交價跟預期不同。'],
    ['Bitunix 是境外平台', '它不是經台灣金管會核准的機構。在上面交易發生糾紛時，可能不受台灣金融消費者保護相關法規保障。'],
    ['付款方式', '只收 TRON（TRC20）網路的 USDT。到帳金額必須跟付款單完全一樣（包含小數）；金額不對會全額退回，需要重新付款。付款單在 2 小時內有效。'],
    ['退款', '付款後 7 天內，不需要理由，可以申請全額退款。超過 7 天的退款規則請看服務條款第 7 條。交易虧損不在退款範圍內。'],
    ['到期以後', '方案到期後有 24 小時寬限期。寬限期過了就停止開新單，已經開的單照原本的止損和止盈管理到結束。到期 30 天還沒續費，帳號和 API 金鑰會被刪除。'],
    ['個人資料', '我們會收集 Bitunix UID、Email、電話、付款錢包地址和 API 金鑰，只用在提供服務、收款、退款和通知。詳細內容請看「個人資料告知事項」。'],
    ['條款版本', '你勾選同意的是付款頁上顯示的那一版，系統會記錄版本和時間。如果在你付款前條款剛好更新，只要在付款單 2 小時有效期間內付款，就照你同意的版本；付款單過期後重新產生，就要重新同意新版本。'],
    ['付費期間的改版', '服務會持續更新，付費期間的更新不另外收費。會影響交易的更新至少提前 24 小時通知，你自己的設定和已經開的單不會被更新改掉；如果更新拿掉主要功能，可以按剩下的天數退款或延長期間。']],
  acks: [
    '我了解 QEVRAX 是在我自己帳戶下單的工具，不保管我的資金，也不是代客操作。',
    '我了解本服務不保證獲利，交易虧損由我自己承擔，也可能因為系統或交易所問題造成損失。',
    '我了解 Bitunix 是境外交易平台，在上面交易可能不受台灣相關法規保障。',
    '我了解只能用 TRC20 USDT 付款，到帳金額必須跟付款單完全一樣。',
    '我已閱讀並同意服務條款（版本：{ver}）和個人資料告知事項。'],
  privacy: `依照個人資料保護法第 8 條，QEVRAX（創辦人鄭宏原）告知你：我們只在提供 QEVRAX 服務需要的範圍內，收集和使用以下資料。

・Bitunix UID、登入密碼（加密保存）：登入、辨識帳號。保存到帳號刪除為止（到期 30 天後刪除）。
・Bitunix API 金鑰（加密保存）：依你的設定自動下單、讀取持倉。保存到你刪除金鑰或帳號刪除為止。
・Email、電話：驗證身分、寄收據、到期提醒、服務通知。保存到帳號刪除為止。
・付款錢包地址、交易編號、金額：確認付款、退款、會計紀錄。依法保存 5 年。
・交易紀錄、設定、Discord Webhook 網址：提供服務、顯示紀錄、傳送通知。保存到帳號刪除為止。

1. 使用地區和對象：資料存在我們租用的 Amazon Web Services（AWS）雲端主機，主機位於澳洲雪梨（AWS 亞太－雪梨區域）。為了提供服務，會傳給 Bitunix（下單）、TronGrid（查詢付款）、Discord 和 Email 寄送服務（通知）。除非法律要求，我們不會把資料賣給或提供給其他人。
2. 你的權利：你可以向我們要求查詢、閱覽、取得複本、補充或更正、停止收集或使用、刪除你的資料。請寄信到 moocow0216@gmail.com 聯絡我們。依法必須保存的付款紀錄，在保存期限內沒辦法刪除。
3. 不提供的影響：你可以不提供這些資料，但沒有 UID、API 金鑰和付款資料的話，就無法使用本服務。`
};
const DEF_TERMS = `在付款頁勾選「我已閱讀並同意」，就代表你同意以下條款。付款前可以隨時閱讀全文；另外還有 7 天免費試用，付款後也有 7 天可以無條件退款。

第 1 條　服務提供者
本服務由 QEVRAX 系統創辦人鄭宏原（以下稱「我們」）提供。聯絡方式：Email moocow0216@gmail.com、Instagram @_7hzynn。我們會在 3 個工作天內回覆。

第 2 條　服務內容
1. QEVRAX 提供：加密貨幣合約的訊號偵測、依照你設定的條件自動下單、Discord 和 Email 通知、K 線圖與分析工具。實際功能以網站上的說明為準。
2. 本服務是一套軟體工具，在你自己的 Bitunix 帳戶裡，依照你設定的規則執行。我們不保管你的資金，不代客操作，也不針對你個人提供投資建議。
3. 要不要開啟自動交易、每筆用多少資金、槓桿多大、止損止盈怎麼設，都由你自己決定和設定。

第 3 條　帳號與 API 金鑰
1. 你必須自己申請 Bitunix 帳號，並提供該帳號的 API 金鑰。
2. API 金鑰請只開啟交易權限，不要開啟提幣權限。如果你開了提幣權限，造成的損失由你自己負責。
3. 我們會把 API 金鑰加密保存，只用來執行你設定的交易。你可以隨時在網站上刪除金鑰，刪除後就會停止自動下單。
4. 帳號只限本人使用，不能轉讓、出借或和別人共用。請自己保管好密碼。

第 4 條　費用與付款
1. 價格、方案長度（1 個月、3 個月、12 個月等）和折扣，以付款頁顯示的為準。使用邀請碼的折扣，以產生付款單當下顯示的金額為準。
2. 只接受 TRON（TRC20）網路的 USDT。付款單在 2 小時內有效。
3. 到帳金額必須和付款單完全一樣（包含小數）。從交易所提領的話，請把提領手續費加上去，讓到帳金額剛好相同。
4. 到帳金額不足：全額退回原付款地址，需要重新付款。到帳金額超過：照常開通，多出來的部分退回原付款地址。
5. 付款在區塊鏈上確認後，系統會自動開通。試用期間付款的話，付費期間接在試用結束之後；提早續費的話，接在目前到期日之後。

第 5 條　免費試用
新帳號可以免費試用 7 天，所有功能都能使用。試用結束沒有付費的話，就會停止開新單，已經開的單照原本的止損和止盈管理到結束。

第 6 條　付款後 7 天內退款
1. 付款確認後 7 天內，你可以不說明理由，用 Email 或網站上的退款功能通知我們解約。
2. 我們會在收到通知後 15 天內，把你付的 USDT 全額退回原付款地址。退款的網路手續費由我們負擔。
3. 這 7 天內你帳戶裡產生的交易盈虧，跟退款無關：不會從退款中扣除，也不由我們承擔。
4. 退款完成後，付費服務隨即停止。

第 7 條　超過 7 天的退款
超過 7 天，原則上不退還剩下期間的費用。但有下列情形時，我們會依照剩下的天數按比例退款，或者延長使用期間，由你選擇：
1. 因為我們的原因（例如我們的伺服器或程式故障），服務連續無法使用超過 72 小時。
2. 我們決定停止提供本服務，或因為法規變動而無法繼續提供。
3. 我們因為法律修改或主管機關要求而修改條款（第 13 條第 5 款），你不同意並通知我們解約。
你違反第 11 條而被停止服務的話，不予退款。

第 8 條　到期、寬限與資料刪除
1. 方案到期後有 24 小時寬限期，寬限期內服務照常。
2. 寬限期過後停止開新單，已經開的單照原本的止損和止盈管理到結束。
3. 到期超過 30 天沒有續費，帳號、設定和 API 金鑰會被刪除，無法復原。付款紀錄依法保存。

第 9 條　風險揭露
1. 加密貨幣和合約交易風險很高。使用槓桿可能在短時間內虧光保證金，甚至被強制平倉。
2. 訊號和自動下單的結果不保證獲利。網站上的任何績效、回測或範例，都不代表未來的結果。
3. Bitunix 是境外交易平台，不是經中華民國金融監督管理委員會核准設立的機構。在上面交易發生糾紛時，可能不受台灣相關金融消費者保護法規的保障。
4. 網路中斷、交易所維護或 API 變更、價格劇烈跳動等情況，都可能讓下單延遲、失敗，或成交價和預期不同。

第 10 條　責任範圍
1. 你自己帳戶的交易盈虧，由你自己承擔。
2. 交易所本身的問題（停機、拒絕下單、強制平倉、倒閉等）、網路業者的問題，以及天災等不可抗力造成的損失，我們不負責。
3. 因為我們的故意或重大過失造成你損害的，我們依法負責。其他情形，在法律允許的範圍內，我們的賠償總額以你過去 12 個月實際付給我們的費用為上限。

第 11 條　禁止行為
你不能：轉售或分享帳號；用別人的帳戶或資金使用本服務；攻擊、破解或反向工程本服務；利用本服務洗錢或從事其他違法行為。違反的話，我們可以停止你的服務。

第 12 條　服務版本更新與維護
本服務會持續改版。付費期間內的所有更新都不另外收費，也不影響你的到期日。
1. 一般更新：修正錯誤、調整介面、新增功能等，會直接上線，並在網站的「更新紀錄」公告。
2. 會影響交易的更新：例如訊號條件、下單方式、止損止盈的計算方式、預設參數有變動時，至少提前 24 小時在網站公告並通知你。你可以在更新前先暫停自動交易。
3. 你自己的設定不會被改：更新不會在沒通知你的情況下更動你自己設定的金額、槓桿、止損止盈等參數。
4. 已經開的單：更新當下已經開的單，照原本的止損和止盈管理到結束，不會因為更新而被改掉。
5. 不保證舊版本和績效：我們不保證會保留舊版本，也不保證更新後的訊號或績效跟更新前一樣。
6. 主要功能被拿掉或大幅縮減：如果更新拿掉或大幅縮減你付費時已有的主要功能（自動下單、訊號偵測、通知），導致服務無法照原本的方式使用，你可以選擇依剩下的天數按比例退款，或延長使用期間。
7. 維護停機：更新需要暫停服務時，盡量安排在台灣時間凌晨 4 點到 6 點，並提前公告；連續停機超過第 7 條第 1 款的時數，依第 7 條處理。

第 13 條　條款版本與修改
1. 版本紀錄：每一版條款都有版本日期，付款頁和網站都會顯示目前的版本。所有舊版本都會保留，你可以隨時在網站上查看。
2. 你同意的版本：你勾選同意時，系統會記錄你同意的版本、當時的條款全文和時間。
3. 購買過程中條款更新了：你已經勾選同意並產生付款單，只要在付款單有效期間（2 小時）內付款，就適用你勾選時的版本；付款單過期或取消後重新產生時，要重新閱讀並同意最新版本；條款有新版本時，付款頁會提示你。
4. 已經付費的人：修改會在生效前至少 7 天在網站公告並寄 Email 通知。對你不利的修改，在你目前已付費的期間內不適用；續費時才適用新版本，並要重新同意。
5. 法律要求的修改：因為法律修改或主管機關要求而必須改的部分，依法律規定的時間生效，我們會盡快通知你。你不同意的話，可以通知我們解約，依第 7 條第 3 款按比例退款。
6. 對你有利的修改：例如延長退款期間、降低價格，公告後立即生效。

第 14 條　爭議處理與準據法
1. 有任何問題，請先聯絡我們，我們會在 3 個工作天內回覆。
2. 你也可以向消費者保護官申訴（全國消費者服務專線 1950）。
3. 本條款以中華民國法律為準據法。發生訴訟時，以臺灣臺北地方法院為第一審管轄法院；但這不影響消費者保護法第 47 條、民事訴訟法小額程序等法律賦予你的管轄權利。`;
/* ---------- 📜 特級專用版（免費、邀請碼制）的服務條款和個人資料告知事項：2026-11-16 版（沒有付款、試用、退款）---------- */
const FREE_VER = '2026-11-16';
const FREE_TERMS = `送出註冊申請時勾選「我已閱讀並同意」，就代表你同意以下條款。QEVRAX 免費使用，不收任何月費。

第 1 條　服務提供者
${DEF_TERMS.split('\n').find(l => l.startsWith('本服務由 QEVRAX')) || '本服務由 QEVRAX 系統創辦人鄭宏原（以下稱「我們」）提供。'}

第 2 條　服務內容
1. QEVRAX 提供：特級交易（依系統訊號在你的 Bitunix 帳戶自動下單）、Discord 和 Email 通知、K 線圖與分析工具。實際功能以網站上的說明為準。
2. 本服務是一套軟體工具，在你自己的 Bitunix 帳戶裡，依照你設定的規則執行。我們不保管你的資金，不代客操作，也不針對你個人提供投資建議。
3. 要不要開啟特級交易、投入多少資金，都由你自己決定和設定。

第 3 條　帳號與 API 金鑰
1. 你必須自己申請 Bitunix 帳號，並提供該帳號的 API 金鑰。
2. API 金鑰請只開啟交易權限，不要開啟提幣權限。如果你開了提幣權限，造成的損失由你自己負責。
3. 我們會把 API 金鑰加密保存，只用來執行你設定的交易。你可以隨時在網站上刪除金鑰，刪除後就會停止自動下單。
4. 帳號只限本人使用，不能轉讓、出借或和別人共用。請自己保管好密碼，不要用在其他網站用過的密碼。

第 4 條　免費使用的資格
1. 你的 Bitunix 帳號必須是用我們（擁有者或管理員）提供的邀請碼或邀請連結註冊的。
2. 註冊時要選擇邀請你的人，並填寫該 Bitunix 帳號的 UID。一個人只能用一個 UID 申請。
3. 已經有 Bitunix 帳號、但不是用我們的邀請碼註冊的，要用邀請連結重新註冊一個新帳號，才能申請。

第 5 條　審核
1. 送出申請後會馬上建立帳號。邀請你的人會到 Bitunix 代理商後台確認你的 UID，一律由擁有者或管理員人工審核，不會自動通過。
2. 審核通過前，你可以登入、設定 API 和通知，但不能開始自動交易。
3. 審核結果會用 Email 通知你（有設定 Discord 的話也會通知）。審核結果以我們的判斷為準。
4. 沒通過或填錯 UID，可以用同一個信箱重新申請，舊的申請會自動作廢。

第 6 條　活躍條件與資格撤銷
1. 免費使用的條件是：近 30 天自動交易的名目交易量（保證金 × 槓桿）達到 {min} USDT 以上。門檻如果調整，會在網站公告。
2. 審核通過後的前 30 天不檢查。之後如果未達門檻，系統每 7 天會用 Email 和 Discord 提醒你；長期未達門檻，我們可以撤銷你的使用資格。
3. 有下列情形，我們可以直接撤銷你的使用資格：用別人的 UID、或不是用我們邀請碼註冊的 UID 申請；冒用他人帳戶；違反第 11 條。
4. 資格撤銷後，系統不會再開新單，已經開的單照原本的止損和止盈管理到結束。

第 7 條　費用與我們的收益
1. 本服務不向你收取任何費用，也沒有付費方案。
2. 你在 Bitunix 交易時，Bitunix 會依它的規定收取交易手續費。自動交易會產生手續費，請自行評估。
3. 我們的收益來自 Bitunix 依你的交易手續費，撥給邀請人的推薦返佣。這是 Bitunix 從它收的手續費中撥出的，不會讓你多付任何費用。

第 8 條　停止使用與服務終止
1. 你可以隨時停止特級交易、刪除 API 金鑰，或寄信要求刪除帳號。
2. 我們決定停止提供本服務時，會至少提前 30 天在網站公告並寄 Email 通知。
3. 服務停止前已經開的單，照原本的止損和止盈管理到結束，你也可以自己到 Bitunix 平倉。

第 9 條　風險揭露
1. 加密貨幣和合約交易風險很高。使用槓桿可能在短時間內虧光保證金，甚至被強制平倉。
2. 訊號和自動下單的結果不保證獲利。網站上的任何績效、回測或範例，都不代表未來的結果。
3. Bitunix 是境外交易平台，不是經中華民國金融監督管理委員會核准設立的機構。在上面交易發生糾紛時，可能不受台灣相關金融消費者保護法規的保障。
4. 網路中斷、交易所維護或 API 變更、價格劇烈跳動等情況，都可能讓下單延遲、失敗，或成交價和預期不同。

第 10 條　責任範圍
1. 你自己帳戶的交易盈虧，由你自己承擔。
2. 交易所本身的問題（停機、拒絕下單、強制平倉、倒閉等）、網路業者的問題，以及天災等不可抗力造成的損失，我們不負責。
3. 因為我們的故意或重大過失造成你損害的，我們依法負責。本服務是免費提供，其他情形在法律允許的範圍內，我們不負賠償責任。

第 11 條　禁止行為
你不能：轉售、出借或和別人共用帳號；用別人的帳戶、UID 或資金使用本服務；用不是你本人的 UID 申請；攻擊、破解或反向工程本服務；利用本服務洗錢或從事其他違法行為。違反的話，我們可以撤銷你的使用資格。

第 12 條　服務版本更新與維護
本服務會持續改版，所有更新都不收費。
1. 一般更新：修正錯誤、調整介面、新增功能等，會直接上線，並在網站的「更新紀錄」公告。
2. 會影響交易的更新：例如訊號條件、下單方式、止損止盈的計算方式有變動時，至少提前 24 小時在網站公告並通知你。你可以在更新前先暫停特級交易。
3. 你自己的設定不會被改：更新不會在沒通知你的情況下更動你自己設定的投入資金等參數。
4. 已經開的單：更新當下已經開的單，照原本的止損和止盈管理到結束。
5. 不保證舊版本和績效：我們不保證會保留舊版本，也不保證更新後的訊號或績效跟更新前一樣。
6. 維護停機：更新需要暫停服務時，盡量安排在台灣時間凌晨 4 點到 6 點，並提前公告。

第 13 條　條款版本與修改
1. 每一版條款都有版本日期，註冊頁會顯示目前的版本。你勾選同意時，系統會記錄你同意的版本和時間。
2. 條款修改會在生效前至少 7 天在網站公告並寄 Email 通知；對你有利的修改，公告後立即生效。你不同意新版本的話，可以停止使用並要求刪除帳號。
3. 因為法律修改或主管機關要求而必須改的部分，依法律規定的時間生效，我們會盡快通知你。

第 14 條　個人資料
我們依照「個人資料告知事項」收集和使用你的資料，註冊頁可以展開閱讀全文。

第 15 條　爭議處理與準據法
1. 有任何問題，請先聯絡邀請你的人或我們，我們會在 3 個工作天內回覆。
2. 你也可以向消費者保護官申訴（全國消費者服務專線 1950）。
3. 本條款以中華民國法律為準據法。發生訴訟時，以臺灣臺北地方法院為第一審管轄法院；但這不影響消費者保護法第 47 條、民事訴訟法小額程序等法律賦予你的管轄權利。`;
const FREE_PRIVACY = LEGAL.privacy.split('\n').filter(l => !/付款錢包地址/.test(l)).join('\n')
  .replace('保存到帳號刪除為止（到期 30 天後刪除）', '保存到帳號刪除為止')
  .replace('TronGrid（查詢付款）、', '')
  .replace('沒有 UID、API 金鑰和付款資料的話', '沒有 UID 和 API 金鑰的話')
  .replace('・交易紀錄、設定、Discord Webhook 網址', '・邀請人、審核紀錄、近 30 天交易量：審核免費使用資格、確認活躍條件。保存到帳號刪除為止。\n・交易紀錄、設定、Discord Webhook 網址');
const DEF_BILL = { on: false, onAt: 0, price: 200, days: 30, addr: '', plans: [{ m: 1, pct: 0 }, { m: 3, pct: 10 }, { m: 12, pct: 20 }], terms: DEF_TERMS, codes: [], free: [], delDays: 30, graceDays: 3, orderHours: 2,
  orders: [], unmatched: [], refunds: [], payers: {}, seen: {}, seenOut: {}, scan: { at: 0, err: '', n: 0 } };
ST.bill = { ...DEF_BILL, ...(ST.bill || {}) };
{ const B0 = ST.bill; if (!Array.isArray(B0.termsHist)) B0.termsHist = [];   // 📜 條款版本：第一次換上正式版時，舊的簡短條款留在歷史
  if (!B0.termsVer) { if (B0.terms && B0.terms !== DEF_TERMS) B0.termsHist.push({ ver: '舊版', at: B0.onAt || 0, text: B0.terms }); B0.terms = DEF_TERMS; B0.termsVer = TERMS_VER; }
  if (!B0.termsHist.some(h => h.ver === B0.termsVer)) B0.termsHist.push({ ver: B0.termsVer, at: Date.now(), text: B0.terms }); }
function legalOut(B) { return { termsVer: B.termsVer, notice: LEGAL.notice, acks: LEGAL.acks.map(x => x.replace('{ver}', B.termsVer)), privacy: LEGAL.privacy, hist: (B.termsHist || []).map(h => ({ ver: h.ver, at: h.at })) }; }
function legalCheck(B, b) { if (b.agree !== true) return '請先閱讀並勾選同意服務條款'; if (+b.acks !== LEGAL.acks.length) return '請逐項勾選付款前的確認事項'; if (String(b.termsVer || '') !== B.termsVer) return 'TERMS_CHANGED'; return ''; }
for (const k of ['refunds', 'plans', 'codes', 'free', 'orders', 'unmatched']) if (!Array.isArray(ST.bill[k])) ST.bill[k] = DEF_BILL[k];
for (const k of ['payers', 'seen', 'seenOut']) if (!ST.bill[k] || typeof ST.bill[k] !== 'object') ST.bill[k] = {};
for (const o of ST.bill.orders) if (!o.addr) o.addr = ST.bill.addr;   // 舊的付款單補上收款地址
const BUYC = new Map();   // 獨立繳費頁的信箱驗證碼（記在記憶體，10 分鐘）
const BL = () => ST.bill, DAYMS = 24 * HOUR, tgHead = () => process.env.TRONGRID_KEY ? { 'TRON-PRO-API-KEY': process.env.TRONGRID_KEY } : {};
const billFree = uid => uid === ownerUid() || BL().free.includes(uid);
function billState(usr) {                              // free／trial／paid／grace（到期 24 小時內，照常使用）／locked
  if (!usr) return { st: 'free' }; const B = BL(), now = Date.now();
  if (!B.on || billFree(usr.uid)) return { st: 'free' };
  if (usr.trialEnd && usr.trialEnd > now && !(usr.paidUntil > now)) return { st: 'trial', until: usr.trialEnd };
  if (usr.paidUntil > now) return { st: 'paid', until: usr.paidUntil };
  if (usr.paidUntil && usr.paidUntil + GRACE > now) return { st: 'grace', until: usr.paidUntil, graceEnd: usr.paidUntil + GRACE };
  return { st: 'locked', until: usr.paidUntil || 0 };
}
const billLocked = uid => { const usr = ST.users.find(x => x.uid === String(uid).replace(/~sim$/, '')); return !!usr && billState(usr).st === 'locked'; };
/* ---------- 🎟 邀請碼制（免費）：用我們的 Bitunix 邀請碼註冊的人免費用；擁有者／管理員審核，或貼上代理商後台的 UID 名單自動通過 ---------- */
ST.ref = { on: false, minVol: 2000, list: [], listAt: 0, refs: [], ...(ST.ref || {}) };
if (!Array.isArray(ST.ref.list)) ST.ref.list = []; if (!Array.isArray(ST.ref.refs)) ST.ref.refs = [];
if (SP_ONLY && !ST.ref.on) {                           // 🗡 特級專用版：一律免費註冊（邀請碼制永遠開著）；第一次開啟時現有帳號都算已通過
  ST.ref.on = true; for (const x of ST.users) if (!x.ref) x.ref = { st: 'ok', at: Date.now(), by: '開啟前的帳號', doneAt: Date.now() }; dirty = true;
}
const REF_TERMS = `【免費使用（邀請碼制）補充條款】
一、資格：使用者以本服務提供之 Bitunix 邀請碼或邀請連結註冊之 Bitunix 帳戶，經本服務審核確認後，得免費使用本服務；本服務不向使用者收取月費。
二、審核：本服務依 Bitunix 代理商後台之邀請紀錄進行審核，審核結果以本服務之判斷為準。審核通過前，使用者得登入及設定，但不得使用自動交易功能。
三、活躍條件：免費使用期間，使用者近 30 日之自動交易名目交易量（保證金 × 槓桿）應達本服務公告之門檻（目前為 {min} USDT）。未達門檻者，本服務得通知後撤銷其使用資格。
四、撤銷：使用者以非本人或非經本服務邀請之 UID 申請、冒用他人帳戶、或有濫用、違反服務條款之行為者，本服務得撤銷其使用資格並停止開立新倉；已開立之倉位照常管理至平倉。
五、收益揭露：本服務之收益來自 Bitunix 依使用者交易手續費提供予邀請人之推薦返佣。使用者之交易手續費依 Bitunix 之規定計收，本服務不另外向使用者收費；自動交易會產生交易手續費，使用者應自行評估。
六、其餘事項（風險揭露、免責、個人資料等）依本服務條款辦理；本補充條款與服務條款有牴觸時，就免費使用之部分以本補充條款為準。`;
const REF = () => ST.ref, REF_ST = { pending: '審核中', ok: '已通過', no: '未通過', revoked: '已撤銷' };
const refExempt = usr => !usr || usr.uid === ownerUid() || usr.role === 'admin' || BL().free.includes(usr.uid);
const refLocked = uid => { const R = REF(); if (!R.on) return false; const usr = ST.users.find(x => x.uid === String(uid).replace(/~sim$/, '')); return !refExempt(usr) && !(usr.ref && usr.ref.st === 'ok'); };
const refLockMsg = uid => { const usr = ST.users.find(x => x.uid === String(uid).replace(/~sim$/, '')), st = usr && usr.ref ? usr.ref.st : 'pending'; return st === 'pending' ? '邀請碼審核中，通過後才能開始自動交易' : st === 'no' ? `邀請碼審核沒有通過${usr.ref.note ? '：' + usr.ref.note : ''}` : `使用資格已撤銷${usr && usr.ref && usr.ref.note ? '：' + usr.ref.note : ''}`; };
function refVol(uid) {                                 // 近 30 天自動交易的名目交易量（進場價 × 數量），實盤才算
  const A = ST.accts[uid]; if (!A) return 0; const t0 = Date.now() - 30 * DAYMS;
  return (A.ltTrades || []).filter(t => (t.et || 0) >= t0).reduce((a, t) => a + Math.abs((+t.entry || 0) * (+t.qty0 || +t.qty || 0)), 0);
}
function refSync() {                                  // 🎟 邀請人清單＝擁有者＋所有管理員（自動加進來，名字和邀請碼可以改）；手動加的保留
  const R = REF(), own = ownerUid(), staff = ST.users.filter(x => x.uid && (x.uid === own || x.role === 'admin')).map(x => x.uid); let ch = false;
  for (const uid of staff) if (!R.refs.some(r => r.uid === uid)) { R.refs.push({ id: 'u' + uid, name: uid === own ? '7hzynn' : `管理員 ${uid.slice(-4)}`, uid, code: '', link: '', auto: true }); ch = true; }
  const n0 = R.refs.length; R.refs = R.refs.filter(r => !r.auto || staff.includes(r.uid)); if (R.refs.length !== n0) ch = true;
  if (!R.seed1) { const o = R.refs.find(r => r.uid === own); if (o) { R.seed1 = true; ch = true;   // 擁有者的個人檔案預設值（只填一次，之後在後台改）
    if (!o.ig) o.ig = 'https://www.instagram.com/_7hzynn'; if (!o.code) o.code = 'CSVDZZ'; if (!o.link) o.link = 'https://www.bitunix.top/zh-tw/referral/invitee?t_act=-1&inviteCode=CSVDZZ&page_source=deeplink'; if (!o.bio) o.bio = '量化交易・特級交易每天自動跑 🦈'; } }
  if (ch) dirty = true; return R.refs;
}
/* 🪪 管理員個人檔案（註冊頁第一步讓用戶選）：IG 連結、自我介紹、大頭貼（瀏覽器先縮成小 JPEG，data URL）、Bitunix 邀請碼和邀請連結 */
const urlOk = s => !s || /^https:\/\/[^\s<>"']{3,}$/.test(s);
function refProfErr(b) {
  const ig = String(b.ig || '').trim(), link = String(b.link || '').trim(), av = String(b.avatar || '');
  if (!urlOk(ig)) return 'IG 連結要是 https:// 開頭的網址'; if (!urlOk(link)) return '邀請連結要是 https:// 開頭的網址';
  if (av && !/^data:image\/(jpeg|png|webp);base64,[A-Za-z0-9+/=]+$/.test(av)) return '大頭貼格式不對'; if (av.length > 400000) return '大頭貼太大了';
  return '';
}
const refProf = b => ({ code: String(b.code || '').trim().slice(0, 40), link: String(b.link || '').trim().slice(0, 300), ig: String(b.ig || '').trim().slice(0, 300), bio: String(b.bio || '').trim().slice(0, 150), avatar: String(b.avatar || '') });
const refUnnamed = r => !!(r && r.auto && r.uid !== ownerUid() && r.name === `管理員 ${String(r.uid).slice(-4)}`);   // 管理員還沒取名字（預設名）
const refShown = r => !refUnnamed(r);
const refVia = usr => { const r = usr && usr.ref && REF().refs.find(x => x.id === usr.ref.via); return r || null; };
function refNotifyNew(usr, olds, tag) {               // 🔔 有人申請：通知擁有者，也通知他選的那個邀請人（管理員）；tag＝催審核的提醒
  const via = refVia(usr), st = usr.ref.st, L = REF().list, inL = L.includes(usr.uid);
  const msg = `${tag || ''}🎟 **${via ? via.name + ' 的用戶' : '新用戶'}需要審核**：UID ${usr.uid}・${maskMail(usr.bind.email)}・${usr.bind.phone || ''}${olds && olds.length ? `（重新申請，舊的 UID ${olds.join('、')} 已作廢）` : ''}
👉 **邀請人：${via ? via.name : '⚠️ 沒有選'}**${via ? `，請 ${via.name} 到自己的 Bitunix 代理商後台查這個 UID` : '，請到代理商後台查這個 UID'}${L.length ? `（代理商名單：${inL ? '✅ 有' : '❌ 沒有'}）` : ''}${st === 'ok' ? '' : `\n查完到網站「☰ 選單 → 🎟 審核註冊」按通過或拒絕：${SITE}`}`;
  dcX(ctx(ownerUid()), msg);
  if (via && via.uid && via.uid !== ownerUid() && ST.users.some(x => x.uid === via.uid)) dcX(ctx(via.uid), msg);
}
function refSet(usr, st, by, note) {                   // 通過／拒絕／撤銷，通知本人
  usr.ref = { ...(usr.ref || {}), st, by, note: String(note || '').slice(0, 200), doneAt: Date.now() }; dirty = true;
  const t = st === 'ok' ? '✅ 邀請碼審核通過，可以開始自動交易了。到「☰ 選單 → 設定」設定 Bitunix API 和特級交易，再按「開始特級交易」。' : st === 'no' ? `❌ 邀請碼審核沒有通過${usr.ref.note ? '：' + usr.ref.note : ''}。請確認你是用我們的邀請碼註冊 Bitunix，有問題請聯絡邀請你的人。` : `⚠️ 你的使用資格已撤銷${usr.ref.note ? '：' + usr.ref.note : ''}。自動交易不會再開新單（已開的單照常管理）。`;
  billMail(usr, st === 'ok' ? '審核通過' : st === 'no' ? '審核沒有通過' : '使用資格已撤銷', t);
  if (ST.accts[usr.uid]) dcX(ctx(usr.uid), t);
  if (st !== 'ok') for (const k of [usr.uid, usr.uid + '~sim']) if (ST.accts[k]) { const X = ctx(k); if (X.A.lt.sp || X.A.lt.on) { X.A.lt.sp = false; X.A.lt.on = false; X.LT.pause = { t: Date.now(), why: st === 'no' ? '邀請碼審核沒有通過' : '使用資格已撤銷' }; touchLT(X); } }
  log('邀請碼審核', usr.uid, st, by, note || '');
  const via = refVia(usr);                             // 通知邀請人：他的用戶審核結果
  if (via && via.uid && via.uid !== by && ST.users.some(x => x.uid === via.uid)) dcX(ctx(via.uid), `🎟 ${via.name} 的用戶 UID ${usr.uid}：${st === 'ok' ? '✅ 已通過' : st === 'no' ? '❌ 未通過' : '⛔ 已撤銷'}（${by}）${usr.ref.note ? '・' + usr.ref.note : ''}`);
}
setInterval(() => {                                    // ⏰ 催審核：待審核超過 6 小時提醒邀請人和擁有者；超過 24 小時提醒所有管理員
  const R = REF(); if (!R.on) return; const now = Date.now(); refSync();
  for (const u of ST.users) {
    if (refExempt(u) || !u.ref || u.ref.st !== 'pending') continue; const age = now - (u.ref.at || u.created || now);
    if (age > 24 * HOUR && !u.ref.rem24) { u.ref.rem24 = now; dirty = true; refNotifyNew(u, null, `⏰ **已經等 ${Math.floor(age / HOUR)} 小時還沒審核**\n`); for (const a of ST.users) if (a.role === 'admin' && a.uid !== ownerUid() && (!refVia(u) || refVia(u).uid !== a.uid)) dcX(ctx(a.uid), `⏰ 有申請等了 ${Math.floor(age / HOUR)} 小時還沒審核：UID ${u.uid}${refVia(u) ? `（${refVia(u).name} 的用戶）` : ''}，請到網站「☰ 選單 → 🎟 審核註冊」處理：${SITE}`); }
    else if (age > 6 * HOUR && !u.ref.rem6) { u.ref.rem6 = now; dirty = true; refNotifyNew(u, null, `⏰ **已經等 ${Math.floor(age / HOUR)} 小時還沒審核**\n`); }
    else continue;
    log('催審核', u.uid, `${Math.floor(age / HOUR)} 小時`);
  }
}, 10 * 60000);
setInterval(() => {                                    // 每小時：活躍門檻（近 30 天名目交易量）不夠的，每 7 天提醒一次；後台標紅，要不要撤銷由擁有者／管理員決定
  const R = REF(); if (!R.on || !(R.minVol > 0)) return; const now = Date.now();
  for (const u of ST.users) {
    if (refExempt(u) || !u.ref || u.ref.st !== 'ok' || now - (u.ref.doneAt || u.ref.at || u.created || now) < 30 * DAYMS) continue;
    const v = refVol(u.uid), low = v < R.minVol; if (u.ref.low !== low) { u.ref.low = low; dirty = true; }
    if (low && now - (u.ref.warnAt || 0) > 7 * DAYMS) { u.ref.warnAt = now; dirty = true; const t = `⚠️ 你近 30 天的自動交易量是 ${v.toFixed(0)} USDT，低於免費使用的門檻 ${R.minVol} USDT。請確認特級交易有開著；長期沒達到門檻，使用資格可能會被撤銷。`; billMail(u, '交易量提醒', t); if (ST.accts[u.uid]) dcX(ctx(u.uid), t); }
  }
}, HOUR);
function billPrice(code, months) {                     // 價格＝月費 × 月數 ×（1 − 方案折扣）×（1 − 邀請碼折扣）
  const B = BL(), pl = B.plans.find(p => p.m === (+months || 1)) || { m: 1, pct: 0 };
  const c = code ? B.codes.find(x => x.code.toUpperCase() === String(code).trim().toUpperCase() && x.on !== false) : null, cp = c ? Math.max(0, Math.min(100, +c.pct || 0)) : 0;
  return { base: B.price, m: pl.m, planPct: pl.pct || 0, pct: cp, code: c ? c.code : '', price: Math.round(B.price * pl.m * (100 - (pl.pct || 0)) * (100 - cp)) / 1e4 };
}
function billOrder(uid, code, months) {                // 開付款單：整數部分＋2 位小數尾數，同時有效的單盡量不重複尾數；尾數用完就換整數（201.xx…），金額一定不重複
  const B = BL(), q = billPrice(code, months), now = Date.now();
  for (const o of B.orders) if (o.uid === uid && o.status === 'pending') o.status = 'cancel';
  const live = B.orders.filter(o => o.status === 'pending' || (o.status === 'expired' && now - o.at < 48 * HOUR)), used = new Set(live.map(o => o.micro)), cents = new Set(live.map(o => Math.round(o.micro / 1e4) % 100));
  let micro = 0;
  for (let off = 0; off < 50 && !micro; off++) {
    const base = Math.round((Math.ceil(q.price * 100 - 1e-6) / 100 + off) * 1e6), free = [];   // 價格可能有小數（邀請碼折扣）：從價格往上加尾數，付款金額一定不會比價格低
    for (let k = 1; k <= 99; k++) if (!used.has(base + k * 1e4) && (off > 0 || !cents.has(k))) free.push(k);
    if (free.length) micro = base + free[Math.floor(Math.random() * free.length)] * 1e4;
  }
  const o = { id: crypto.randomBytes(6).toString('hex'), uid, addr: B.addr, m: q.m, base: q.base, planPct: q.planPct, pct: q.pct, code: q.code, price: q.price, micro, amount: (micro / 1e6).toFixed(2), at: now, exp: now + B.orderHours * HOUR, status: 'pending', days: B.days * q.m };
  B.orders.unshift(o); if (B.orders.length > 3000) B.orders.length = 3000; dirty = true; return o;
}
function billMail(usr, subj, text) { if (mailOn() && usr && usr.bind && usr.bind.email) sendMail(usr.bind.email, 'QEVRAX：' + subj, text + `\n\n${SITE}`).catch(e => log('寄信失敗', usr.uid, e.message)); }
function billApply(o, tx, how, from) {                 // 收到錢：延長天數（從目前到期日、試用到期日或今天，取最晚的往後加）；試用中付費＝轉成付費；直接購買＝建立帳號
  const B = BL(), usr0 = ST.users.find(x => x.uid === o.uid), now = Date.now();
  o.status = 'paid'; o.paidAt = now; o.tx = tx || o.tx || ''; o.how = how; o.from = from || o.from || ''; dirty = true;
  if (o.from) B.payers[o.from] = o.uid;                // 記住付款錢包地址＝這個人
  if (o.code) { const c = B.codes.find(x => x.code === o.code); if (c) c.n = (c.n || 0) + 1; }
  let usr2 = usr0;
  if (!usr2 && o.newAcct) {                            // 🆕 直接購買的新用戶：付款成功才建立帳號（密碼是他下單時自己設的）
    const n = o.newAcct; usr2 = { uid: o.uid, role: 'viewer', salt: n.salt, hash: n.hash, created: now, bind: { email: n.email, phone: n.phone, google: false, at: now }, buyId: o.id, termsAt: o.agreeAt || now, termsVer: o.termsVer || '' };
    if (!ST.tool.grants.includes(o.uid)) ST.tool.grants.push(o.uid); ST.users.push(usr2);
    for (const r of ST.trials) if (r.uid === o.uid && r.status === 'pending') { r.status = 'converted'; r.convertedAt = now; r.note = '直接購買'; }
    log('購買建立帳號', o.uid); dcX(ctx(ownerUid()), `🆕 **新用戶直接購買**：${o.uid}（${maskMail(n.email)}），帳號已自動建立`);
    billMail(usr2, '帳號已建立', `付款成功，帳號已經建立！\n\nUID：${o.uid}\n密碼：你購買時設定的那組\n登入網址：${SITE}\n\n登入後請到「☰ 選單 → 設定」設定 Bitunix API，才能開始自動交易。`);
  }
  if (!usr2) return;
  const usr = usr2;
  const wasLocked = !!usr.billLock, from0 = Math.max(now, usr.paidUntil || 0, usr.trialEnd || 0); usr.paidUntil = from0 + (o.days || 30) * DAYMS; usr.billLock = false; usr.billRem = '';
  if (usr.trialId) { const r = ST.trials.find(x => x.id === usr.trialId); if (r && ['active', 'closing'].includes(r.status)) { r.status = 'converted'; r.convertedAt = now; } delete usr.trialId; usr.trialEnd = 0; if (usr.role !== 'admin') usr.sim = false; if (ST.accts[usr.uid + '~sim']) { const SX = ctx(usr.uid + '~sim'); SX.A.lt.on = false; SX.A.lt.sp = false; } }   // 轉付費：換成實盤（模擬盤的自動交易關掉）
  log('收到月費', o.uid, o.amount, how);
  const msg = `已收到 ${o.amount} USDT（${o.m || 1} 個月方案），方案延長到 ${tw(usr.paidUntil)}（台北）。${wasLocked ? '到期時自動交易被關掉了，請到「☰ 選單 → 設定」重新打開。' : ''}`;
  if (ST.accts[o.uid]) dcX(ctx(o.uid), `💳 **${msg}** 謝謝！`);
  billMail(usr, '付款收據', `付款收據\n\nUID：${usr.uid}\n方案：${o.m || 1} 個月\n金額：${o.amount} USDT（TRON TRC20）${o.code ? `\n邀請碼：${o.code}（−${o.pct}%）` : ''}\n付款時間：${tw(now)}（台北）\n交易編號：${o.tx || '手動確認'}\n有效期限：${tw(usr.paidUntil)}（台北）${wasLocked ? '\n\n提醒：到期時自動交易被關掉了，請登入後到「☰ 選單 → 設定」重新打開。' : ''}\n\n付款後 7 天內可以無條件申請全額退款（網站「💳 方案與繳費」的付款紀錄，或回覆這封信）。\n謝謝你的支持！`);
  dcX(ctx(ownerUid()), `💳 **收到月費**：${o.uid} 付了 ${o.amount} USDT（${o.m || 1} 個月${o.code ? `，邀請碼 ${mdEsc(o.code)} −${o.pct}%` : ''}），到期 ${tw(usr.paidUntil)}${how === 'manual' ? '（手動確認）' : how === 'claim' ? '（用戶自己認領）' : ''}`);
}
const TRON_RE = /^T[1-9A-HJ-NP-Za-km-z]{33}$/;      // TRON 地址格式
const RF_KIND = { wallet: '錢包', cex: '交易所' };     // 退款地址是哪一種：自己的錢包、交易所充值地址
const rfVia = b => { const k = String(b.refundKind || '').trim(), v = String(b.refundVia || '').trim().slice(0, 30); return RF_KIND[k] && v ? { refundKind: k, refundVia: v } : null; };
const rfLabel = (k, v) => RF_KIND[k] && v ? (k === 'cex' ? `${v} 交易所充值地址` : `${v} 錢包`) : '';
const rTo = r => r.to || r.from;                       // ↩️ 退款要轉到哪：用戶指定的地址（例如他的交易所充值地址），沒指定就退回原付款錢包
const rToTxt = r => { const L = rfLabel(r.toKind, r.toVia); return r.to && r.to !== r.from ? `${r.to}（${L || '用戶指定的退款地址'}${r.from ? `，原付款錢包 ${r.from}` : ''}）` : `${r.from}（原付款錢包${L ? '・' + L : ''}）`; };
function billRefund(r) {                               // ↩️ 待退款（伺服器不碰私鑰：擁有者用收款錢包轉回去，系統自動確認）
  const B = BL(); if (B.refunds.some(x => x.tx === r.tx)) return;
  if (!r.to && r.orderId) { const o = B.orders.find(x => x.id === r.orderId); if (o && o.refundTo) { if (o.refundTo !== r.from) r.to = o.refundTo; if (o.refundKind) { r.toKind = o.refundKind; r.toVia = o.refundVia; } } }   // 付款時填的退款地址（錢包／交易所、哪一家）
  B.refunds.unshift({ id: crypto.randomBytes(6).toString('hex'), status: 'todo', addr: r.addr || B.addr, ...r }); if (B.refunds.length > 500) B.refunds.length = 500; dirty = true;
  dcX(ctx(ownerUid()), `↩️ **需要退款**：${r.amount} USDT → ${rToTxt(r)}${r.uid ? `（${r.uid}）` : ''}\n原因：${mdEsc(r.why || '')}\n請用收款錢包轉到上面這個地址（金額一樣），系統會自動確認。${r.to ? '' : '\n⚠️ 轉之前先到 Tronscan 看這個地址：交易筆數很多、資產很大的是交易所的出金錢包，退過去不會進用戶帳戶，請先請用戶在網站填他自己的退款地址。'}`);
  const usr = r.uid && ST.users.find(x => x.uid === r.uid); if (usr) billMail(usr, '退款通知', `會退回 ${r.amount} USDT 到 ${rTo(r)}。${r.to ? '' : '\n⚠️ 這是你當初付款的錢包地址。如果你是從交易所（例如 Bitunix、幣安）直接提領付款的，這個地址是交易所的，退回去不會進你的帳戶：請在退款完成前，到網站「☰ 選單 → 方案與繳費」填你自己的 USDT（TRC20）充值地址。'}${r.why ? `\n原因：${r.why}` : ''}${r.kind === 'cancel' ? '\n退款完成後，這筆付款的使用期間會取消。' : /多轉/.test(r.why || '') ? '\n你的方案已經開通，不用重新付款。' : '\n請重新產生付款單，並確認「實際到帳金額」跟付款單完全一樣。'}\n退款完成後會再通知你。`);
}
function billCancel(o, by, amount, to) {                  // ↩️ 解約退款（服務條款第 6、7 條）：付了的錢退回付款錢包；退款真的轉出去後，這筆的天數才取消
  const B = BL(); if (!o || o.status !== 'paid') return '這筆付款不能退款（不是已付款的狀態）';
  if (o.cancelAt) return '這筆已經申請退款了'; if (!o.from && !to && !o.refundTo) return '這筆是手動確認的付款，系統不知道付款錢包地址，請填用戶的退款地址';
  const amt = Math.min(+o.amount, amount > 0 ? +amount : +o.amount); if (!(amt > 0)) return '退款金額不對';
  o.cancelAt = Date.now(); o.cancelBy = by; dirty = true;
  billRefund({ tx: 'cancel-' + o.id, from: o.from || '', ...(to && to !== o.from ? { to } : {}), amount: amt.toFixed(2), uid: o.uid, orderId: o.id, addr: o.addr || B.addr, at: Date.now(), kind: 'cancel',
    why: by === 'user' ? `付款後 7 天內申請解約（服務條款第 6 條）：全額退回 ${o.amount}` : `擁有者辦理退款：退回 ${amt.toFixed(2)}（付款 ${o.amount}）` });
  const own = ST.users.find(x => x.uid === ownerUid()); if (by === 'user' && own) billMail(own, '有人申請退款', `UID ${o.uid} 申請付款後 7 天內解約退款。\n金額：${o.amount} USDT\n退回地址：${to && to !== o.from ? `${to}（用戶指定，原付款錢包 ${o.from}）` : o.from}\n\n請用收款錢包轉過去（金額要一樣），系統會自動確認，並取消他這筆付費的期間。`);
  return '';
}
function billRefundDone(r, outTx, how) {
  r.status = 'done'; r.outTx = outTx || ''; r.doneAt = Date.now(); r.how = how; dirty = true;
  if (r.kind === 'cancel') {                           // 解約退款完成：這筆付款取消，扣掉它的天數（扣完已經到期就直接停止，不再給寬限）
    const B = BL(), o = B.orders.find(x => x.id === r.orderId), usr = ST.users.find(x => x.uid === r.uid), now = Date.now();
    if (o) { o.status = 'refunded'; o.refundedAt = now; }
    if (o && usr && usr.paidUntil) { usr.paidUntil -= (o.days || 30) * DAYMS; if (usr.paidUntil <= now) usr.paidUntil = now - GRACE - 1000; }
    if (usr) billMail(usr, '退款完成', `退款已完成：${r.amount} USDT 已經退回到 ${rTo(r)}。${outTx ? `\nhttps://tronscan.org/#/transaction/${outTx}` : ''}\n這筆付款的使用期間已經取消${usr.paidUntil > now ? `，你的方案目前到 ${tw(usr.paidUntil)}（台北）` : '，付費服務已停止'}。`);
  }
  if (r.uid && ST.accts[r.uid]) dcX(ctx(r.uid), `↩️ **退款完成**：${r.amount} USDT 已經退回到 ${rTo(r)}${outTx ? `\nhttps://tronscan.org/#/transaction/${outTx}` : ''}`);
  dcX(ctx(ownerUid()), `↩️ 退款完成：${r.amount} USDT → ${rTo(r)}${how === 'manual' ? '（手動標記）' : '（區塊鏈已確認）'}`);
}
async function tgList(addr, dir, since) {               // TronGrid：某地址收到（to）或轉出（from）的 USDT，自動翻頁（最多 10 頁＝2000 筆）
  const out = []; let fp = '';
  for (let p = 0; p < 10; p++) {
    const r = await fetch(`${TRONGRID}/v1/accounts/${addr}/transactions/trc20?only_${dir}=true&only_confirmed=true&limit=200&contract_address=${USDT_TRC20}&min_timestamp=${since}${fp ? `&fingerprint=${encodeURIComponent(fp)}` : ''}`, { headers: tgHead(), signal: AbortSignal.timeout(15000) });
    const j = await r.json(); if (!Array.isArray(j.data)) throw new Error(j.error || j.message || 'TronGrid 回傳格式不對');
    out.push(...j.data); fp = j.meta && j.meta.fingerprint; if (!fp || j.data.length < 200) break; await sleep(300);
  }
  return out;
}
const billUsed = tx => { const B = BL(); return B.orders.some(o => o.tx === tx) || B.refunds.some(r => r.tx === tx); };
function billPay(o, t, how, addr) {                    // 開通；多轉 1 USDT 以上的話，把「多出來的部分」列進待退款（不到 1U 的不退，退款手續費比金額還貴）
  const v = +t.value; billApply(o, t.transaction_id, how, t.from);
  const extra = Math.floor((v - o.micro) / 1e4) / 100;
  if (extra >= 1) {
    billRefund({ tx: t.transaction_id, from: t.from, amount: extra.toFixed(2), uid: o.uid, orderId: o.id, addr: addr || o.addr, at: +t.block_timestamp || Date.now(), why: `多轉了：付款單 ${o.amount}，實際收到 ${(v / 1e6).toFixed(2)}，退回多出來的 ${extra.toFixed(2)}` });
    if (ST.accts[o.uid]) dcX(ctx(o.uid), `↩️ 你多轉了 **${extra.toFixed(2)} USDT**（付款單 ${o.amount}，實際收到 ${(v / 1e6).toFixed(2)}）。方案已經開通，多出來的部分會退回到 ${t.from}，退款完成會再通知你。`);
  }
}
function billIncoming(t, addr) {                       // 處理一筆轉入：金額對 → 開通；認得是誰但金額不對 → 全額退回；認不出來 → 對不上的轉帳
  const B = BL(), v = +t.value, ts = +t.block_timestamp || Date.now(), amt = (v / 1e6).toFixed(2);
  const win = x => (x.status === 'pending' || x.status === 'expired') && (x.addr || B.addr) === addr && ts >= x.at - 60000 && ts - x.at < 48 * HOUR;
  const o = B.orders.filter(x => win(x) && x.micro === v).sort((a, b2) => b2.at - a.at)[0];
  if (o) return billApply(o, t.transaction_id, 'auto', t.from);
  // 沒有加尾數、剛好轉「方案原價」（例如 200 整）：只有一張單是這個價格（或付款錢包認得是誰）就直接算
  const oPrice = x => Math.round((x.price != null ? x.price : Math.round((x.base || B.price) * (x.m || 1) * (100 - (x.planPct || 0)) * (100 - (x.pct || 0))) / 1e4) * 1e6);
  const pm = B.orders.filter(x => win(x) && oPrice(x) === v), who = B.payers[t.from], pick = pm.length === 1 ? pm[0] : who ? pm.find(x => x.uid === who) : null;
  if (pick) return billApply(pick, t.transaction_id, 'auto', t.from);
  if (v < 1e6) return;                                 // 不到 1 USDT（灰塵攻擊）不理它
  const okAmt = (x, cap) => v >= Math.floor(x.micro / 1e6) * 1e6 && v <= x.micro * cap;   // 尾數只是用來認人：付「方案價格」（例如 200 整）以上都算數，多的退回
  const ct = Math.round(v / 1e4) % 100, near = B.orders.filter(x => win(x) && Math.round(x.micro / 1e4) % 100 === ct && v >= x.micro * 0.5 && v <= x.micro * 5);
  let uid = near.length === 1 ? near[0].uid : '', ord = near.length === 1 ? near[0] : null;
  if (!uid && B.payers[t.from]) { uid = B.payers[t.from]; ord = B.orders.find(x => win(x) && x.uid === uid) || null; }   // 之前用這個錢包付過款的人
  if (!uid) { const cand = B.orders.filter(x => win(x) && okAmt(x, 1.5)); if (cand.length === 1) { ord = cand[0]; uid = ord.uid; } }   // 只有一張單的價格對得上（例如只轉 200 整、同時間只有一個人在付）
  if (!uid) { const one = B.orders.filter(x => win(x) && v >= x.micro * 0.5 && v < x.micro); if (one.length === 1) { ord = one[0]; uid = ord.uid; } }   // 付不夠、尾數也被交易所手續費改掉了：這段時間只有一張單對得上，就是他（全額退回）
  if (ord && okAmt(ord, 5)) return billPay(ord, t, 'auto', addr);
  if (uid && !ord) {                                   // 認得是誰、沒開付款單：剛好是某個方案的原價就直接算，不然退回
    const pl = B.plans.find(p => Math.round(billPrice('', p.m).price * 1e6) === v);
    if (pl) { const o2 = { id: crypto.randomBytes(6).toString('hex'), uid, addr, m: pl.m, base: B.price, planPct: pl.pct, pct: 0, code: '', micro: v, amount: amt, at: ts, exp: ts, status: 'pending', days: B.days * pl.m }; B.orders.unshift(o2); return billApply(o2, t.transaction_id, 'auto', t.from); }
  }
  if (uid) {
    billRefund({ tx: t.transaction_id, from: t.from, amount: amt, uid, orderId: ord ? ord.id : '', addr, at: ts, why: ord ? `金額不對：付款單 ${ord.amount}，實際收到 ${amt}` : `沒有對應的付款單（收到 ${amt}）` });
    if (ST.accts[uid]) dcX(ctx(uid), `↩️ **付款金額不對**：${ord ? `付款單是 **${ord.amount} USDT**，` : ''}實際收到 **${amt} USDT**（從交易所提領可能被扣了手續費）。這筆會**全額退回**到 ${t.from}，退款完成會再通知你。\n請到「💳 方案與繳費」重新付款，「實際到帳金額」要跟付款單完全一樣。`);
    return;
  }
  B.unmatched.unshift({ tx: t.transaction_id, from: t.from, amount: amt, addr, at: ts }); if (B.unmatched.length > 200) B.unmatched.length = 200;
  dcX(ctx(ownerUid()), `💳 **收到一筆對不上的 USDT**：${amt}，從 ${t.from}。請到「💳 方案與繳費 → 繳費後台」指定給誰或退款`);
}
async function billScan(force) {                       // 每分鐘：查每個還有付款單、待退款的收款地址
  const B = BL(), now = Date.now();
  for (const o of B.orders) if (o.status === 'pending' && o.exp < now) o.status = 'expired';
  const live = B.orders.filter(o => o.status === 'pending' || (o.status === 'expired' && now - o.at < 48 * HOUR)), todo = B.refunds.filter(r => r.status === 'todo');
  const addrs = new Set([...live.map(o => o.addr || B.addr), ...todo.map(r => r.addr || B.addr)].filter(Boolean)); if (force && B.addr) addrs.add(B.addr);
  if (!addrs.size) return;
  try {
    let n = 0;
    for (const addr of addrs) {
      const mine = live.filter(o => (o.addr || B.addr) === addr), since = Math.min(...mine.map(o => o.at), now - 6 * HOUR) - 10 * 60000;
      for (const t of await tgList(addr, 'to', since)) {
        if (!t.transaction_id || B.seen[t.transaction_id] || t.to !== addr || (t.token_info && t.token_info.address !== USDT_TRC20)) continue;
        B.seen[t.transaction_id] = now; n++; if (!billUsed(t.transaction_id)) billIncoming(t, addr);
      }
      const rt = todo.filter(r => (r.addr || B.addr) === addr);
      if (rt.length) for (const t of await tgList(addr, 'from', Math.min(...rt.map(r => r.at)) - 10 * 60000)) {   // ↩️ 退款有沒有轉出去
        if (!t.transaction_id || B.seenOut[t.transaction_id] || t.from !== addr) continue;
        const rf = rt.find(r => r.status === 'todo' && rTo(r) === t.to && Math.round(+r.amount * 1e6) === +t.value);   // 用戶指定了退款地址就對那個地址
        if (rf) { B.seenOut[t.transaction_id] = now; billRefundDone(rf, t.transaction_id, 'auto'); }
      }
    }
    for (const [k, t] of Object.entries(B.seen)) if (now - t > 10 * DAYMS) delete B.seen[k];
    for (const [k, t] of Object.entries(B.seenOut)) if (now - t > 30 * DAYMS) delete B.seenOut[k];
    B.scan = { at: now, err: '', n }; dirty = true;
  } catch (e) { B.scan = { ...B.scan, at: now, err: e.message }; }
}
async function billClaim(usr, tx) {                    // 🙋 用戶自己認領：貼交易編號 → 到收款地址的轉入紀錄裡找（最近 30 天）
  const B = BL(), addrs = [...new Set([B.addr, ...B.orders.filter(o => o.uid === usr.uid).map(o => o.addr)].filter(Boolean))];
  if (billUsed(tx)) return { error: '這筆交易已經處理過了（已開通或已安排退款）' };
  for (const addr of addrs) {
    const t = (await tgList(addr, 'to', Date.now() - 30 * DAYMS)).find(x => x.transaction_id === tx);
    if (!t) continue;
    B.unmatched = B.unmatched.filter(x => x.tx !== tx); B.seen[tx] = Date.now();
    const ord = B.orders.filter(o => o.uid === usr.uid && (o.status === 'pending' || o.status === 'expired') && (o.addr || B.addr) === addr).sort((a, b2) => b2.at - a.at)[0];
    const v = +t.value; if (ord && v >= Math.floor(ord.micro / 1e6) * 1e6 && v <= ord.micro * 5) { billPay(ord, t, 'claim', addr); return { ok: true, msg: `✅ 找到了！${(v / 1e6).toFixed(2)} USDT，已經幫你開通${v - ord.micro >= 1e6 ? '，多轉的部分會退回給你' : ''}` }; }
    B.payers[t.from] = usr.uid; billIncoming(t, addr);   // 金額不對：照規則全額退回（已經知道是你）
    return { ok: true, msg: `找到這筆 ${(+t.value / 1e6).toFixed(2)} USDT，但跟付款單金額不同，會全額退回到 ${t.from}，請重新付款` };
  }
  return { error: '在收款地址最近 30 天的紀錄裡找不到這筆交易。請確認交易編號、網路是 TRON（TRC20）、幣種是 USDT，而且已經完成（大約 1 分鐘）' };
}
setInterval(() => billScan(false).catch(() => {}), 60000);
setInterval(async () => {                              // 每分鐘：到期提醒（Discord＋Email）→ 到期 24 小時寬限 → 停止開新單（已開的單照常管理）→ 太久沒續費刪帳號
  const B = BL(), now = Date.now(); if (!B.on) return;
  for (const usr of ST.users.slice()) {
    try {
      const st = billState(usr); if (st.st === 'free' || st.st === 'trial') continue;
      const X = ST.accts[usr.uid] ? ctx(usr.uid) : null, say = (tag, dc, subj, mail) => { if (usr.billRem === tag + usr.paidUntil) return; usr.billRem = tag + usr.paidUntil; dirty = true; if (X) dcX(X, dc); billMail(usr, subj, mail); };
      if (st.st === 'paid') {
        const left = usr.paidUntil - now;
        if (left < DAYMS) say('1', `⏰ **方案明天到期**（${tw(usr.paidUntil)}）。到「☰ 選單 → 💳 方案與繳費」續費，交易不會中斷：${SITE}pay.html`, '方案明天到期', `你的方案會在 ${tw(usr.paidUntil)}（台北）到期，請到這裡續費：${SITE}pay.html`);
        else if (left < 3 * DAYMS) say('3', `⏰ **方案 3 天後到期**（${tw(usr.paidUntil)}）。到「☰ 選單 → 💳 方案與繳費」續費。`, '方案 3 天後到期', `你的方案會在 ${tw(usr.paidUntil)}（台北）到期，請到網站「💳 方案與繳費」續費。`);
        continue;
      }
      if (st.st === 'grace') { say('g', `⚠️ **方案已到期**，還有 24 小時寬限（到 ${tw(st.graceEnd)}），之後會停止開新單。請盡快續費。`, '方案已到期（24 小時寬限）', `你的方案已經到期，${tw(st.graceEnd)}（台北）之後會停止開新單。請到網站「💳 方案與繳費」續費。`); continue; }
      if (!usr.billLock) {                             // 寬限結束：停止開新單；已開的單照原本的止損、止盈管理到結束（不強制平倉）
        usr.billLock = true; dirty = true; log('月費到期，停止開新單', usr.uid);
        if (X) { X.A.lt.on = false; X.A.lt.sp = false; X.LT.pause = { t: now, why: '方案到期' }; touchLT(X); }
        say('x', `⛔ **方案到期，已停止開新單**。已經開著的單會照原本的止損、止盈管理到結束。設定和紀錄保留 ${B.delDays || '∞'} 天，續費後就恢復。`, '方案到期，已停止開新單', `你的方案已到期，系統已停止開新單（已開的單照常管理到結束）。設定和紀錄會保留 ${B.delDays || '不限'} 天，續費後馬上恢復。`);
        dcX(ctx(ownerUid()), `⛔ **月費到期**：${usr.uid} 已停止開新單`);
      }
      const openN = X ? ltOpenTrades(X).length : 0;
      if (B.delDays > 0 && usr.role !== 'admin' && !openN && now > (usr.paidUntil || B.onAt) + B.delDays * DAYMS) {   // 到期太久、而且沒有持倉：刪帳號（付款紀錄保留）
        (B.gone = B.gone || []).unshift({ uid: usr.uid, email: usr.bind && usr.bind.email || '', at: now, paidUntil: usr.paidUntil || 0 });
        trialRemove(usr.uid); log('月費到期太久，刪除帳號', usr.uid);
      }
    } catch (e) { log('月費到期處理失敗', usr.uid, e.message); }
  }
}, 60000);
// 💾 每天備份一次 state.json（保留 30 天；裡面的金鑰本來就是加密的）
const BAK_DIR = path.join(DATA_DIR, 'backup'); let BAK_DAY = '';
const bakRun = () => {
  const d = new Date(Date.now() + TZ).toISOString().slice(0, 10); if (d === BAK_DAY || !fs.existsSync(FILE)) return;
  try { fs.mkdirSync(BAK_DIR, { recursive: true, mode: 0o700 }); fs.copyFileSync(FILE, path.join(BAK_DIR, `state-${d}.json`)); fs.chmodSync(path.join(BAK_DIR, `state-${d}.json`), 0o600); BAK_DAY = d;
    const L = fs.readdirSync(BAK_DIR).filter(f => /^state-\d{4}-\d{2}-\d{2}\.json$/.test(f)).sort(); for (const f of L.slice(0, Math.max(0, L.length - 30))) fs.unlinkSync(path.join(BAK_DIR, f)); log('每日備份', d);
  } catch (e) { log('備份失敗', e.message); }
};
setTimeout(bakRun, 60000); setInterval(bakRun, 10 * 60000);   // 開機 1 分鐘後先備份一次，之後每 10 分鐘檢查是不是新的一天
/* ======================== 🧪 7 天試用：自己申請 → 擁有者或管理員開通才能登入 → 7 天到期自動停止交易、平倉、刪帳號（申請紀錄永遠保留） ======================== */
const TRIAL_DAYS = 7;
if (!Array.isArray(ST.trials)) ST.trials = [];
const trialOut = r => ({ id: r.id, uid: r.uid, email: r.email, phone: r.phone, at: r.at, status: r.status, approvedAt: r.approvedAt || 0, approvedBy: r.approvedBy || '', expireAt: r.expireAt || 0, endedAt: r.endedAt || 0, note: r.note || '', sum: r.sum || null, ext: r.ext || 0 });
function trialDups(r) {                                // 比對：UID、信箱、電話跟「之前每一筆試用申請」和「現有帳號」有沒有重複
  const out = [];
  for (const o of ST.trials) { if (o === r) continue; const f = []; if (o.uid === r.uid) f.push('UID'); if (o.email === r.email) f.push('信箱'); if (o.phone === r.phone) f.push('電話'); if (f.length) out.push({ src: 'trial', f, uid: o.uid, status: o.status, at: o.at }); }
  for (const u of ST.users) { if (u.trialId === r.id) continue; const f = []; if (u.uid === r.uid) f.push('UID'); if (u.bind && u.bind.email === r.email) f.push('信箱'); if (u.bind && u.bind.phone === r.phone) f.push('電話'); if (f.length) out.push({ src: 'user', f, uid: u.uid, status: u.trialId ? 'trial-user' : 'user', at: u.created || 0 }); }
  return out;
}
const trialSim = usr => !!(usr && usr.trialId && usr.trialEnd > Date.now() && !(usr.paidUntil > Date.now()));   // 🧪 試用中＝只能用模擬盤（付費後才能用實盤）
function trialActivate(r, by) {                       // 🧪 開通試用：建立帳號（一般用戶全部功能＋特級進場），7 天
  if (ST.users.some(x => x.uid === r.uid)) return `UID ${r.uid} 已經有帳號了`;
  const c = ST.users.find(x => x.bind && (x.bind.email === r.email || x.bind.phone === r.phone));
  if (c) return `${c.bind.email === r.email ? '信箱' : '電話'}已經綁定在 ${c.uid}，同一個信箱、電話只能綁一個帳號`;
  const now = Date.now();
  ST.users.push({ uid: r.uid, role: 'viewer', salt: r.salt, hash: r.hash, created: now, bind: { email: r.email, phone: r.phone, google: false, at: now }, trialId: r.id, trialEnd: now + TRIAL_DAYS * 24 * HOUR });
  if (!ST.tool.grants.includes(r.uid)) ST.tool.grants.push(r.uid);
  const usr = ST.users.find(x => x.uid === r.uid); usr.sim = true;   // 試用只能用模擬盤：先放 1000U 模擬資金，登入就能直接試
  ctx(r.uid); const SX = ctx(r.uid + '~sim'); if (!(SX.A.bx.bal > 0)) SX.A.bx.bal = 1000;
  Object.assign(r, { status: 'active', approvedAt: now, approvedBy: by, expireAt: now + TRIAL_DAYS * 24 * HOUR }); dirty = true; log('開通試用', r.uid, 'by', by);
  return '';
}
async function trialCloseAll(X) {                      // 跟「一鍵平倉（自動單）」一樣：只平系統開的單
  let pos = X.BX.pos; try { pos = bxMapPos(await bxGet('/api/v1/futures/position/get_pending_positions', {}, X.A.bx)); } catch (e) {}
  const open = ltOpenTrades(X), ids = new Set(open.map(t => t.positionId).filter(Boolean));
  const mine = pos.filter(p => ids.has(p.id) || open.some(t => !t.positionId && t.sym === p.sym && t.dir === p.dir && Math.abs((p.ctime || 0) - t.et) < 2 * 60000 && Math.abs(p.qty - (t.qty0 || t.qty)) <= Math.max(1e-9, (t.qty0 || t.qty) * 1e-6)));
  for (const t of open) { t.pendReason = 'all'; t.pendAt = Date.now(); }
  let ok = 0; for (const p of mine) { try { await fullClose(X, p, true); ok++; } catch (e) {} await sleep(300); }
  setTimeout(() => bxPollOne(X), 1500); return ok;
}
function trialRemove(uid) {                            // 刪帳號：登入、API 金鑰、交易紀錄、Discord、模擬盤、特級權限、額外進場全部刪掉
  ST.users = ST.users.filter(x => x.uid !== uid); ST.sessions = ST.sessions.filter(x => x.uid !== uid);
  for (const k of [uid, uid + '~sim']) { delete ST.accts[k]; RT.delete(k); }
  ST.tool.grants = ST.tool.grants.filter(x => x !== uid); delete ST.tool.hooks[uid]; if (ST.xent && ST.xent.cfg) delete ST.xent.cfg[uid]; dirty = true;
  try { csDelUser(uid); } catch (e) {}                 // 💬 他的問題與反饋、截圖一起刪
}
setInterval(async () => {                              // 每分鐘：到期的試用帳號 → 停止交易＋一鍵平倉 → 平完（或 15 分鐘後）刪帳號
  const now = Date.now();
  for (const r of ST.trials) {
    try {
      if (r.status === 'active' && r.expireAt <= now) {
        r.status = 'closing'; r.closeAt = now; dirty = true;
        if (ST.users.some(x => x.uid === r.uid) && ST.accts[r.uid]) {
          const X = ctx(r.uid); X.A.lt.on = false; X.A.lt.sp = false; X.LT.pause = { t: now, why: '試用期結束' }; touchLT(X);
          if (ST.accts[r.uid + '~sim']) { const SX = ctx(r.uid + '~sim'); SX.A.lt.on = false; SX.A.lt.sp = false; SX.LT.pause = { t: now, why: '試用期結束' }; touchLT(SX); }
          dcX(X, '⏰ **7 天試用期結束**：自動交易、特級交易已停止，系統開的單正在平倉，之後帳號（含 API 金鑰）會刪除。謝謝試用！');
          if (hasKey(X)) trialCloseAll(X).then(n => log('試用到期平倉', r.uid, n)).catch(e => log('試用到期平倉失敗', r.uid, e.message));
        }
        log('試用到期', r.uid); dcX(ctx(ownerUid()), `🧪 **試用到期**：${r.uid}，已停止交易並平倉，平完會刪除帳號`);
      }
      if (r.status === 'closing') {
        const has = ST.accts[r.uid], X = has ? ctx(r.uid) : null, open = X ? ltOpenTrades(X).length : 0;
        if (!open || now - r.closeAt > 15 * 60000) {
          if (X) { const T = X.A.ltTrades.filter(t => t.status === 'closed'); r.sum = { n: T.length, net: +T.reduce((a, t) => a + ltNet(t), 0).toFixed(4), api: hasKey(X), left: open }; }
          trialRemove(r.uid); r.status = 'ended'; r.endedAt = now; dirty = true; log('試用帳號已刪除', r.uid);
        }
      }
    } catch (e) { log('試用到期處理失敗', r.uid, e.message); }
  }
}, 60000);
/* ======================== 🔔 額外進場（重寫）：照擁有者的 TradingView 指標「QEVRAX CRT」（莊家淨額 + CRT/SMC + 清算熱力圖）的 CRT 進場——只發 Discord 通知，不下單 ========================
   用指標的預設值：嚴格模式（第一根顏色要相反）、CRT 確認後 2 根大週期內、Swing 50／Internal 5 結構武裝、FVG 保留 5 個、收針確認、最小風險 0.3 ATR、
   止損＝CRT 區間外、三段止盈（TP1＝區間 50%、TP2＝區間另一端、TP3＝TP2 距離的兩倍；價位不在獲利那一邊就改用 1R／2R）。莊家進場之後再加。 */
// CHoCH／BOS（照指標的 f_leg／f_structure）：每根 K 棒有沒有看漲、看跌結構突破
function xStruct(B, len) {
  const n = B.length, bull = new Array(n).fill(false), bear = new Array(n).fill(false), tagB = new Array(n).fill(''), tagS = new Array(n).fill('');
  let leg = 0, prevLeg = 0, swH = NaN, swL = NaN, hX = false, lX = false, bias = 0, pH = NaN, pL = NaN;
  for (let i = 0; i < n; i++) {
    if (i >= len) {                                    // high[len] 跟最近 len 根（不含它）比
      let mh = -Infinity, ml = Infinity; for (let k = i - len + 1; k <= i; k++) { if (B[k].h > mh) mh = B[k].h; if (B[k].l < ml) ml = B[k].l; }
      if (B[i - len].h > mh) leg = 0; else if (B[i - len].l < ml) leg = 1;
    }
    if (i > 0 && leg !== prevLeg) { if (leg === 1) { swL = B[i - len].l; lX = false; } else { swH = B[i - len].h; hX = false; } }
    prevLeg = leg;
    const c = B[i].c, cp = i ? B[i - 1].c : NaN;
    const up = !isNaN(swH) && !isNaN(pH) && c > swH && cp <= pH, dn = !isNaN(swL) && !isNaN(pL) && c < swL && cp >= pL;   // ta.crossover／crossunder
    if (up && !hX) { bull[i] = true; hX = true; tagB[i] = bias === -1 ? 'CHoCH' : 'BOS'; bias = 1; }
    if (dn && !lX) { bear[i] = true; lX = true; tagS[i] = bias === 1 ? 'CHoCH' : 'BOS'; bias = -1; }
    pH = swH; pL = swL;
  }
  return { bull, bear, tagB, tagS };
}
// 三段止盈（指標的 f_pickTp）：價位在獲利那一邊、而且比前一段遠才用，不然改用盈虧比倍數
function xTps(dir, e, top, bot) {
  const sl = dir > 0 ? bot : top, risk = dir > 0 ? e - bot : top - e;
  if (!(risk > 0)) return null;
  const pick = (lvl, rr, prev) => dir * (lvl - e) > 0 && (prev == null || dir * (lvl - prev) > 0) ? lvl : e + dir * risk * rr;
  const tp1 = pick((top + bot) / 2, 1, null), tp2 = pick(dir > 0 ? top : bot, 2, tp1), tp3 = e + (tp2 - e) * 2;
  return { sl, tp1, tp2, tp3 };
}
// 🕯 CRT 進場：大週期掃前一根高低點再收回（前一根顏色相反）→ 確認後第 1～2 根大週期內，小週期 CHoCH／BOS 武裝 → 回踩 FVG 收針（收回 FVG 外）→ 進場
function xCrt(L, H, P, sb, ib, atr) {
  const st = []; let dir = 0, ci = -1, top = NaN, bot = NaN;
  for (let j = 0; j < H.length; j++) {
    if (j >= 1) {
      const a = H[j - 1], b = H[j];
      if (b.l < a.l && b.c > a.l && b.c > b.o && a.c < a.o) { dir = 1; ci = j; top = Math.max(a.h, b.h); bot = a.l; }
      if (b.h > a.h && b.c < a.h && b.c < b.o && a.c > a.o) { dir = -1; ci = j; top = a.h; bot = Math.min(a.l, b.l); }
    }
    st.push({ dir, ci, top, bot });
  }
  const out = []; let bias = 0, la = false, sa = false, bz = [], sz = [], k = -1;
  for (let i = 0; i < L.length; i++) {
    const b = L[i], ct = b.t + P.lms;
    while (k + 1 < H.length && H[k + 1].t + P.hms <= ct) k++;   // 這根小 K 收盤時，已經收盤的最後一根大週期（等同 lookahead_off）
    const S = k >= 0 ? st[k] : null, since = S && S.ci >= 0 ? k - S.ci : NaN, cdir = S && S.dir && since >= 1 && since <= 2 ? S.dir : 0;
    const anyB = sb.bull[i] || ib.bull[i], anyS = sb.bear[i] || ib.bear[i];
    if (anyB) { bias = 1; la = true; sa = false; }
    if (anyS) { bias = -1; sa = true; la = false; }
    if (anyB) bz = []; if (anyS) sz = [];
    if (i >= 2) {
      const p1 = L[i - 1], p2 = L[i - 2], d = (p1.c - p1.o) / (p1.o * 100);
      if (b.l > p2.h && p1.c > p2.h && d > 0) { bz.unshift({ top: b.l, bot: p2.h, i }); if (bz.length > 5) bz.pop(); }
      if (b.h < p2.l && p1.c < p2.l && -d > 0) { sz.unshift({ top: p2.l, bot: b.h, i }); if (sz.length > 5) sz.pop(); }
    }
    bz = bz.filter(z => !(b.c < z.bot)); sz = sz.filter(z => !(b.c > z.top));
    const bh = Math.max(b.o, b.c), bl = Math.min(b.o, b.c), hit = Z => Z.find(z => z.i !== i && b.h >= z.bot && b.l <= z.top && !(bl <= z.bot && bh >= z.top));
    const lz = hit(bz), szn = hit(sz), A = atr[i];
    const goL = la && bias === 1 && lz && b.c >= lz.top && cdir === 1 && b.c - S.bot >= 0.3 * A;
    const goS = sa && bias === -1 && szn && b.c <= szn.bot && cdir === -1 && S.top - b.c >= 0.3 * A;
    if (goL) { const t = xTps(1, b.c, S.top, S.bot); if (t) out.push({ i, dir: 1, ...t, top: S.top, bot: S.bot, fvg: [lz.bot, lz.top] }); la = false; }
    if (goS) { const t = xTps(-1, b.c, S.top, S.bot); if (t) out.push({ i, dir: -1, ...t, top: S.top, bot: S.bot, fvg: [szn.bot, szn.top] }); sa = false; }
  }
  return out;
}
// 每筆訊號之後的走勢（照指標的打勾規則）：沒到 TP1 就碰止損＝SL ✗；TP1 先到＝勝，之後回到止損就結束；到 TP3 結束
function xTrack(s, L) {
  for (const b of L) {
    if (s.done) break;
    if (b.t <= (s.chk || s.bt)) continue;
    s.chk = b.t;
    const slHit = s.dir > 0 ? b.l <= s.sl : b.h >= s.sl, fav = s.dir > 0 ? b.h : b.l;
    if (slHit && !s.hit) { s.lost = true; s.done = true; s.endAt = b.t; continue; }
    for (const [n, p] of [[1, s.tp1], [2, s.tp2], [3, s.tp3]]) if (s.hit < n && s.dir * (fav - p) >= 0) s.hit = n;
    if (s.hit >= 3) { s.done = true; s.endAt = b.t; }
    else if (slHit) { s.done = true; s.endAt = b.t; }
  }
}

const XP = { h4: { ...TOOL_P.h4, tf: 'M15', htfN: 'H4' }, h1: { ...TOOL_P.h1, tf: 'M5', htfN: 'H1' } };
const XN = { crt: { ic: '🕯', nm: 'CRT', d: 'CRT 掃流動性＋SMC 回踩 FVG' } };
const DEF_XENT = { cfg: {}, sigs: [], seen: {}, scan: { at: 0, n: 0, err: '' } };
ST.xent = { ...DEF_XENT, ...(ST.xent || {}) };
if (ST.xent.v !== 2) {                                 // 重寫後：舊的訊號（暗流／折返／伏擊）全部清掉；CRT 是現在唯一的訊號，每個人都開著
  ST.xent.sigs = []; ST.xent.seen = {}; ST.xent.v = 2;
  for (const c of Object.values(ST.xent.cfg)) { c.crt = true; delete c.zh; delete c.hunt; }
  dirty = true;
}
const xCfg = uid => ST.xent.cfg[uid] || (ST.xent.cfg[uid] = { syms: [], crt: true, h4: true, h1: true, syms8: [], o8: true, symsAv: [], av: true, av15: true, av5: true, hook: '' });
const XR = { h4: 0, h1: 0, o8: 0, r1: 0, r4: 0, busy: false };
async function xScan(pair) {                           // 每根 15 分／5 分 K 收盤後：掃所有人關注的幣（CRT、AVWAP 共用 K 線），順便更新之前訊號走到哪
  const P = XP[pair], X = ST.xent, now = Date.now(), wC = new Set(), wA = new Set(), avK = pair === 'h4' ? 'av15' : 'av5';
  for (const [uid, c] of Object.entries(X.cfg)) {
    if (!ST.users.some(u => u.uid === uid)) continue;
    if (c[pair] && c.crt) for (const s of c.syms || []) wC.add(s);
    if (c.av && c[avK] !== false) for (const s of c.symsAv || []) wA.add(s);
  }
  for (const s of X.sigs) if (s.pair === pair && !s.done) (s.type === 'av' ? wA : wC).add(s.sym);
  const syms = [...new Set([...wC, ...wA])].slice(0, 100); let n = 0;
  for (const sym of syms) {
    try {
      n++;
      if (wC.has(sym)) {
        const L = await xKl(sym, P.ltf, P.lms, 600); if (L.length < 120) throw new Error('K 線不夠');
        for (const s of X.sigs) if (s.type === 'crt' && s.sym === sym && s.pair === pair && !s.done) { xTrack(s, L); if (!s.done && L[0].t > s.bt) { s.done = true; s.old = true; } dirty = true; }
        const H = await xKl(sym, P.htf, P.hms, 60);
        if (H.length >= 4) {
          const sb = xStruct(L, 50), ib = xStruct(L, 5), atr = toolAtr(L, 14);
          for (const x of xCrt(L, H, P, sb, ib, atr)) {
            if (x.i < L.length - 2) continue;            // 只要剛收盤的（最多晚一根）
            const b = L[x.i], id = `${sym}|${pair}|crt|${b.t}|${x.dir}`; if (X.seen[id]) continue;
            X.seen[id] = now;
            const s = { id, sym, pair, type: 'crt', dir: x.dir, bt: b.t, t: b.t + P.lms, px: b.c, sl: x.sl, tp1: x.tp1, tp2: x.tp2, tp3: x.tp3, top: x.top, bot: x.bot, fvg: x.fvg, hit: 0, lost: false, done: false };
            xTrack(s, L.slice(x.i + 1)); s.tr = await xTrend(sym);
            X.sigs.unshift(s); if (X.sigs.length > 400) X.sigs.length = 400; xNotify(s); dirty = true;
          }
        }
      }
      if (wA.has(sym)) {                                // 📐 6 組一起跑，自動最佳化挑一組（跟圖表一樣）
        const LB = await xKl(sym, P.ltf, P.lms, X.avBars || 5000); if (LB.length < 300) throw new Error('AVWAP K 線不夠');
        const R = avRun(LB), byK = new Map(R.plans.map(x => [`${x.eng}|${x.t}`, x])), last = LB.length - 1;
        X.avPick = X.avPick || {}; X.avPick[`${sym}|${pair}`] = { eng: R.sel, stats: R.stats, at: now, n: LB.length };
        for (const s of X.sigs) if (s.type === 'av' && s.sym === sym && s.pair === pair && !s.done) {   // 之前的單：照最新的 K 線更新結果
          const x = byK.get(`${s.eng || 0}|${s.bt}`); if (x && x.dir === s.dir) Object.assign(s, { hit: x.hit, st: x.st, be: !!x.be, flip: !!x.flip, done: x.st !== 0 }); else if (LB[0].t > s.bt) { s.done = true; s.old = true; }
          dirty = true;
        }
        for (const x of R.plans) {
          if (x.i < last - 1) continue;                  // 只要剛收盤的（最多晚一根）
          const id = `${sym}|${pair}|av${x.eng}|${x.t}|${x.dir}`; if (X.seen[id]) continue;
          X.seen[id] = now;
          const tr = await xTrend(sym), s = { tr, id, sym, pair, type: 'av', eng: x.eng, auto: x.eng === R.sel, dir: x.dir, bt: x.t, t: x.t + P.lms, px: x.px, sl: x.sl, tp1: x.tp1, tp2: x.tp2, tp3: x.tp3, mag: x.mag, q: x.q, er: x.er, hit: x.hit, st: x.st, done: x.st !== 0 };
          X.sigs.unshift(s); if (X.sigs.length > 600) X.sigs.length = 600; xNotify(s); dirty = true;
        }
      }
    } catch (e) { X.scan.err = `${sym}：${e.message}`; }
  }
  for (const [k, t] of Object.entries(X.seen)) if (now - t > 4 * 24 * HOUR) delete X.seen[k];
  X.scan = { ...X.scan, at: now, n }; dirty = true;
}
const XHK = { crt: 'hook', o8: 'hook8', av: 'hookAv', rb: 'hookRb' }, XNM = { crt: 'CRT 進場', o8: '8AM 開盤訂單流', av: 'AVWAP 回踩', rb: 'Ribbon Trend' };
function xNotify(s) {                                  // 通知有關注這個幣（CRT 還要看週期）的人，送到他自己設定的頻道
  const o8 = s.type === 'o8', av = s.type === 'av', rb = s.type === 'rb', msg = o8 ? o8Msg(s) : av ? avMsg(s) : rb ? rbMsg(s) : xMsg(s), seen = new Set();
  for (const [uid, c] of Object.entries(ST.xent.cfg)) {
    const ok = rb ? c.rb && c[s.pair] !== false && (c.symsRb || []).includes(s.sym) && rbOk(uid) : o8 ? c.o8 && (c.syms8 || []).includes(s.sym) : av ? c.av && c[s.pair === 'h4' ? 'av15' : 'av5'] !== false && (c.symsAv || []).includes(s.sym) && avFor(c, s) : c[s.pair] && c.crt && (c.syms || []).includes(s.sym);
    const hk = c[XHK[s.type] || 'hook'];                 // 每套有自己的 Webhook（可以是不同的 DC 機器人）
    if (!ok || !hk || (!ST.users.some(u => u.uid === uid) && uid !== ownerUid())) continue;
    let h = ''; try { h = dec(hk); } catch (e) {} if (!h || seen.has(h)) continue; seen.add(h); dcSend(msg, { webhook: h, ownName: true });   // 用 Webhook 自己的名字和頭貼（不同的機器人）
  }
}
setInterval(async () => {
  if (XR.busy) return; const t = Date.now() - 25000;
  for (const pair of ['h1', 'h4']) {
    const slot = Math.floor(t / XP[pair].lms); if (slot <= XR[pair]) continue;
    XR[pair] = slot; XR.busy = true;
    try { ST.xent.scan.err = ''; await xScan(pair); } catch (e) { ST.xent.scan.err = e.message; } finally { XR.busy = false; }
  }
  const s8 = Math.floor(t / O8.tf);                    // 🕗 8AM：每根 15 分 K 收盤後
  if (s8 > XR.o8) { XR.o8 = s8; XR.busy = true; try { await o8Scan(); } catch (e) { ST.xent.scan.err = e.message; } finally { XR.busy = false; } }
  for (const pr of ['r1', 'r4']) {                     // 🎗 Ribbon Trend：每根 H1／H4 收盤後
    const slot = Math.floor(t / RBP[pr].ms); if (slot <= XR[pr]) continue;
    XR[pr] = slot; XR.busy = true;
    try { await rbScan(pr); } catch (e) { ST.xent.scanRb = { ...(ST.xent.scanRb || {}), err: e.message }; } finally { XR.busy = false; }
  }
}, 15000);
/* ======================== 📐 額外進場③：錨定 VWAP 回踩（照「Anchored VWAP Pullback & Target Zones [PhenLabs]」，MPL 2.0）——只發 Discord 通知，不下單 ========================
   跟圖表一模一樣：6 組參數（Balanced、Conservative、Aggressive、Shallow、Deep Value、Volume Climax）同時跑，共用錨點（換錨看 Balanced 的次數），
   每組各自記勝負；「自動最佳化」照指標的挑法（≥3 筆裡勝率最高 → 前三組只要有 1 筆也能比 → 都沒有就挑有交易的），圖表只畫被挑中那組的訊號，機器人也只通知那組。
   K 線用 Bitunix（跟圖表同一家）、跟圖表一樣多的根數（免費版 5000），因為自動挑哪一組是看整段歷史的勝率 */
const AVPS = [   // band、outer、minEr、minQual、slScale、minRisk、minAct
  { nm: 'Balanced', zh: '平衡', band: 1.00, outer: 2.00, minEr: 26, minQual: 52, slScale: 1.00, minRisk: 0.35, minAct: 0 },
  { nm: 'Conservative', zh: '保守', band: 0.80, outer: 1.75, minEr: 35, minQual: 60, slScale: 1.15, minRisk: 0.35, minAct: 0 },
  { nm: 'Aggressive', zh: '積極', band: 1.25, outer: 2.30, minEr: 18, minQual: 44, slScale: 0.85, minRisk: 0.30, minAct: 0 },
  { nm: 'Shallow Pullback', zh: '淺回檔', band: 0.65, outer: 1.60, minEr: 30, minQual: 55, slScale: 0.90, minRisk: 0.30, minAct: 0 },
  { nm: 'Deep Value Reclaim', zh: '深回檔', band: 1.45, outer: 2.50, minEr: 22, minQual: 48, slScale: 1.25, minRisk: 0.40, minAct: 0 },
  { nm: 'Volume Climax', zh: '爆量', band: 1.00, outer: 2.00, minEr: 24, minQual: 58, slScale: 0.95, minRisk: 0.32, minAct: 1.25 }];
const AVC = { swing: 10, maxPb: 2, minImp: 1.4, slBuf: 0.2 };
function avPick(E) {                                   // 指標的 Auto-Optimize 挑法
  let wr0 = -1, net0 = -1e9, best = 0; const wr = e => e.win / e.tot * 100;
  for (let k = 0; k < 6; k++) { const e = E[k]; if (e.tot >= 3 && (wr(e) > wr0 || (wr(e) === wr0 && e.net > net0))) { wr0 = wr(e); net0 = e.net; best = k; } }
  for (let k = 0; k < 3; k++) { const e = E[k]; if (e.tot > 0 && (wr(e) > wr0 || (wr(e) === wr0 && e.net > net0))) { wr0 = wr(e); net0 = e.net; best = k; } }
  if (wr0 < 0) for (let k = 0; k < 6; k++) { const e = E[k]; if (e.tot > 0 && (wr(e) > wr0 || (wr(e) === wr0 && e.net > net0))) { wr0 = wr(e); net0 = e.net; best = k; } }
  return best;
}
function avRun(B) {                                    // 回傳 { plans: 每筆（含 eng）, sel: 最後一根被挑中的組, stats }
  const n = B.length, A = toolAtr(B, 14), cl = (v, a, b) => Math.min(Math.max(v, a), b), out = [], sw = AVC.swing;
  const piv = (i, hi) => {                              // ta.pivothigh／pivotlow(10, 10)
    const c = i - sw; if (c - sw < 0) return NaN; const v = hi ? B[c].h : B[c].l;
    for (let k = c - sw; k <= c + sw; k++) { if (k === c) continue; const x = hi ? B[k].h : B[k].l; if (hi ? (k < c ? x >= v : x > v) : (k < c ? x <= v : x < v)) return NaN; }
    return v; };
  const bu = { on: false, px: NaN, wp: 0, wp2: 0, w: 0, vw: NaN, sd: 0, ext: NaN, arm: false, bar: -1 }, be = { ...bu };
  const E = AVPS.map((P, k) => ({ k, P, bIn: false, bPb: NaN, bUsed: 0, sIn: false, sPb: NaN, sUsed: 0, plan: null, tot: 0, win: 0, loss: 0, net: 0 }));
  let vsum = 0;
  for (let i = 0; i < n; i++) {
    const b = B[i], atr = A[i] > 0 ? A[i] : Math.max(b.h - b.l, 1e-12), span = Math.max(b.h - b.l, 1e-12);
    vsum += b.v || 0; if (i >= 20) vsum -= B[i - 20].v || 0; const vs = i >= 19 ? vsum / 20 : NaN;
    const real = b.v > 0 && vs > 0, rel = real ? b.v / vs : span / atr, actN = cl(rel / 2, 0, 1), wt = real ? Math.max(b.v, 1e-6) : Math.max(rel, 0.1);
    let er = 0; if (i >= 10) { let path = 0; for (let k = i - 9; k <= i; k++) path += Math.abs(B[k].c - B[k - 1].c); er = path > 0 ? cl(Math.abs(b.c - B[i - 10].c) / path * 100, 0, 100) : 0; }
    const erN = cl(er / 55, 0, 1), hlc = (b.h + b.l + b.c) / 3;
    const qB = Math.round(cl((0.4 * cl((b.c - b.l) / span, 0, 1) + 0.35 * erN + 0.25 * actN) * 100 * (b.c > b.o ? 1 : 0.85), 0, 100) * 10) / 10;
    const qS = Math.round(cl((0.4 * cl((b.h - b.c) / span, 0, 1) + 0.35 * erN + 0.25 * actN) * 100 * (b.c < b.o ? 1 : 0.85), 0, 100) * 10) / 10;
    const mv5 = (b.c - (i >= 5 ? B[i - 5].c : b.c)) / atr, bearCrash = mv5 < -3.6 && b.c < b.o, bullCrash = mv5 > 3.6 && b.c > b.o;
    const pH = i ? B[i - 1].h : b.h, pL = i ? B[i - 1].l : b.l;
    // A. 每組進行中的單：止損（TP1 後是保本）→ TP1／TP2／TP3 → 60 根到期；同時記勝負（照指標算法）
    for (const e of E) {
      const p = e.plan; if (!p || p.st !== 0 || i <= p.i) continue;
      const d = p.dir, reach = x => d > 0 ? b.h >= x : b.l <= x;
      if (d > 0 ? b.l <= p.asl : b.h >= p.asl) {
        if (p.hit) { p.st = 2; p.be = true; e.tot++; e.win++; e.net += p.hit >= 2 ? (1 + p.r2) * 0.5 : 0.5; } else { p.st = -1; e.tot++; e.loss++; e.net -= 1; }
        p.end = b.t;
      } else {
        if (p.hit < 1 && reach(p.tp1)) { p.hit = 1; p.asl = p.px; }
        if (p.hit < 2 && reach(p.tp2)) p.hit = 2;
        if (p.hit < 3 && reach(p.tp3)) { p.hit = 3; p.st = 1; p.end = b.t; e.tot++; e.win++; e.net += p.r3; }
        else if (i - p.i >= 60) { p.st = p.hit ? 2 : 3; p.end = b.t; e.tot++; if (p.hit) { e.win++; e.net += 1; } else { const r = d * (b.c - p.px) / Math.max(p.risk, 1e-12); if (r >= 0) e.win++; else e.loss++; e.net += r; } }
      }
    }
    // B. 更新錨定 VWAP（共用）
    for (const [S, up] of [[bu, true], [be, false]]) {
      if (!S.on) continue;
      S.wp += wt * hlc; S.wp2 += wt * hlc * hlc; S.w += wt; S.vw = S.wp / Math.max(S.w, 1e-9); S.sd = Math.max(Math.sqrt(Math.max(0, S.wp2 / Math.max(S.w, 1e-9) - S.vw * S.vw)), atr * 0.25);
      if (up) { if (isNaN(S.ext) || b.h >= S.ext) S.ext = b.h; if (!S.arm && S.ext - S.px >= AVC.minImp * atr) S.arm = true; if (b.c < S.px || b.c < S.vw - 2.6 * S.sd) { S.on = false; S.arm = false; for (const e of E) e.bIn = false; } }
      else { if (isNaN(S.ext) || b.l <= S.ext) S.ext = b.l; if (!S.arm && S.px - S.ext >= AVC.minImp * atr) S.arm = true; if (b.c > S.px || b.c > S.vw + 2.6 * S.sd) { S.on = false; S.arm = false; for (const e of E) e.sIn = false; } }
    }
    // C. 新的擺動點當錨（看 Balanced 用了幾次）
    const pb = i - sw, pl = piv(i, false), ph = piv(i, true);
    const seed = (S, p, hi) => {
      let wp = 0, wp2 = 0, w = 0, ext = hi ? b.l : b.h;
      for (let k = pb; k <= i; k++) { const x = B[k], sp = Math.max(x.h - x.l, 1e-12), wk = real ? Math.max(x.v || 0, 1e-6) : Math.max(sp / atr, 0.1), pk = (x.h + x.l + x.c) / 3;
        wp += wk * pk; wp2 += wk * pk * pk; w += wk; if (hi ? x.l <= ext : x.h >= ext) ext = hi ? x.l : x.h; }
      Object.assign(S, { on: true, bar: pb, px: p, wp, wp2, w, vw: wp / Math.max(w, 1e-9), ext });
      S.sd = Math.max(Math.sqrt(Math.max(0, wp2 / Math.max(w, 1e-9) - S.vw * S.vw)), atr * 0.25); S.arm = hi ? p - ext >= AVC.minImp * atr : ext - p >= AVC.minImp * atr;
    };
    if (!isNaN(pl) && pb >= 0 && (!bu.on || pl < bu.px || E[0].bUsed >= AVC.maxPb || (bu.arm && pl > bu.px && b.h - pl >= AVC.minImp * atr)) && b.c > pl) { seed(bu, pl, false); for (const e of E) { e.bIn = false; e.bPb = NaN; e.bUsed = 0; } }
    if (!isNaN(ph) && pb >= 0 && (!be.on || ph > be.px || E[0].sUsed >= AVC.maxPb || (be.arm && ph < be.px && ph - b.l >= AVC.minImp * atr)) && b.c < ph) { seed(be, ph, true); for (const e of E) { e.sIn = false; e.sPb = NaN; e.sUsed = 0; } }
    // D. 每組：回檔進價值帶 → 收回 → 過濾 → 進場
    for (const e of E) {
      const P = e.P, openDir = e.plan && e.plan.st === 0 ? e.plan.dir : -99; let take = 0, q = 0;
      if (bu.on && bu.arm && e.bUsed < AVC.maxPb && !isNaN(bu.vw)) {
        const up = bu.vw + P.band * bu.sd, def = bu.vw - P.outer * bu.sd;
        if (b.l <= up && b.c >= def && b.c > bu.px && b.h < bu.ext) { if (!e.bIn) { e.bIn = true; e.bPb = b.l; } else if (b.l < (isNaN(e.bPb) ? b.l : e.bPb)) e.bPb = b.l; }
        else if (b.c < def) e.bIn = false;
        if (e.bIn && b.c > bu.vw && b.c > b.o && b.c >= pH - 0.2 * atr && openDir !== 1) {
          const leg = Math.max(bu.ext - bu.px, atr * 0.5), dep = (bu.ext - (isNaN(e.bPb) ? b.l : e.bPb)) / leg;
          if (er >= P.minEr && qB >= P.minQual && rel >= P.minAct && dep >= 0.12 && dep <= 0.85 && !bearCrash) { take = 1; q = qB; } else e.bIn = false;
        }
      }
      if (!take && be.on && be.arm && e.sUsed < AVC.maxPb && !isNaN(be.vw)) {
        const lo = be.vw - P.band * be.sd, def = be.vw + P.outer * be.sd;
        if (b.h >= lo && b.c <= def && b.c < be.px && b.l > be.ext) { if (!e.sIn) { e.sIn = true; e.sPb = b.h; } else if (b.h > (isNaN(e.sPb) ? b.h : e.sPb)) e.sPb = b.h; }
        else if (b.c > def) e.sIn = false;
        if (e.sIn && b.c < be.vw && b.c < b.o && b.c <= pL + 0.2 * atr && openDir !== -1) {
          const leg = Math.max(be.px - be.ext, atr * 0.5), dep = ((isNaN(e.sPb) ? b.h : e.sPb) - be.ext) / leg;
          if (er >= P.minEr && qS >= P.minQual && rel >= P.minAct && dep >= 0.12 && dep <= 0.85 && !bullCrash) { take = -1; q = qS; } else e.sIn = false;
        }
      }
      if (!take) continue;
      const o = e.plan;
      if (o && o.st === 0) { o.st = o.hit ? 2 : 3; o.end = b.t; o.flip = true; e.tot++; if (o.hit) { e.win++; e.net += 1; } else { const r = o.dir * (b.c - o.px) / Math.max(o.risk, 1e-12); if (r >= 0) e.win++; else e.loss++; e.net += r; } }
      const d = take, S = d > 0 ? bu : be, px = b.c, buf = AVC.slBuf * P.slScale * atr;
      const raw = d > 0 ? Math.min(isNaN(e.bPb) ? b.l : e.bPb, S.vw - P.band * S.sd) - buf : Math.max(isNaN(e.sPb) ? b.h : e.sPb, S.vw + P.band * S.sd) + buf;
      const risk = cl(Math.abs(px - raw), atr * P.minRisk, atr * 3);
      let tp2 = px + d * 2 * risk, tp3 = px + d * 3 * risk, r2 = 2, r3 = 3, mag = 0; const dR = d * (S.ext - px) / risk;
      if (!isNaN(S.ext)) { if (dR >= 1.3 && dR <= 2.4) { tp2 = S.ext; r2 = Math.round(dR * 10) / 10; mag = 2; } else if (dR > 2.4 && dR <= 4.5) { tp3 = S.ext; r3 = Math.round(dR * 10) / 10; mag = 3; } }
      e.plan = { eng: e.k, i, t: b.t, dir: d, px, risk, sl: px - d * risk, asl: px - d * risk, tp1: px + d * risk, tp2, tp3, r2, r3, mag, q: Math.round(q), er: Math.round(er), hit: 0, st: 0 };
      out.push(e.plan);
      if (d > 0) { e.bIn = false; e.bUsed++; } else { e.sIn = false; e.sUsed++; }
    }
  }
  const sel = avPick(E);
  return { plans: out, sel, stats: E.map(e => ({ tot: e.tot, win: e.win, loss: e.loss, net: Math.round(e.net * 100) / 100 })) };
}
// 額外進場的 K 線：改用 Bitunix（跟擁有者的 TradingView 圖表同一家），每次最多 200 根、用 endTime 往回翻；第一次補齊，之後每次只抓最新的接上
const XKC = {};
async function xKlPage(sym, iv, endTime) {
  const r = await fetch(`${BXAPI}/api/v1/futures/market/kline?symbol=${sym}&interval=${iv}&limit=200${endTime ? `&endTime=${endTime}` : ''}`, { signal: AbortSignal.timeout(10000) }).then(x => x.json());
  if (!r || r.code !== 0 || !Array.isArray(r.data)) throw new Error(`Bitunix K 線讀取失敗（${(r && (r.msg || r.code)) || '沒有回應'}）`);
  return r.data.map(x => ({ t: +x.time, o: +x.open, h: +x.high, l: +x.low, c: +x.close, v: +x.baseVol || 0, qv: +x.quoteVol || 0 })).filter(b => b.t > 0 && b.h > 0).sort((a, b) => a.t - b.t);
}
const XKP = new Map();                                 // 同一個幣＋週期正在抓：後來的排隊等前一個抓完（直接用快取），不會兩邊同時往回翻頁
async function xKl(sym, iv, ms, want) {
  const key = `${sym}|${iv}`, p = (XKP.get(key) || Promise.resolve()).catch(() => {}).then(() => xKl0(sym, iv, ms, want));
  XKP.set(key, p);
  try { return await p; } finally { if (XKP.get(key) === p) XKP.delete(key); }
}
async function xKl0(sym, iv, ms, want) {               // 回傳已收盤的最後 want 根（舊 → 新）
  const key = `${sym}|${iv}`, now = Date.now(); let C = XKC[key];
  const full = async n => {                            // 從最新往回翻頁，湊滿 n 根
    const maxP = Math.min(150, Math.ceil((n + 1) / 150) + 3);   // 🛡 最多翻幾頁（每頁 200 根，留重疊的餘裕）：交易所回傳怪資料也不會無限迴圈
    let all = [], end = 0, pages = 0, ex = false;
    while (all.length < n + 1) {
      if (++pages > maxP) { ex = true; break; }
      const r = await xKlPage(sym, iv, end); if (!r.length) { ex = true; break; }
      const oldest = all.length ? all[0].t : Infinity, older = r.filter(b => b.t < oldest);
      if (!older.length) { ex = true; break; }         // 🛡 這頁沒有比手上更舊的 K 線（交易所沒理 endTime、或已經到最早）：停，不再重抓同一頁
      all = older.concat(all); end = older[0].t;
      if (r.length < 200) { ex = true; break; }        // 不滿一頁＝已經到最早的歷史
      await new Promise(f => setTimeout(f, 120));      // Bitunix 限制每秒 10 次
    }
    return XKC[key] = { n, at: now, bars: all, ex: ex || all.length < n + 1 };   // ex＝抓不到更多了（12 小時後才會再整個重抓，不會每次都重翻）
  };
  if (!C || now - C.at > 12 * HOUR || (C.bars.length < want - 2 && !C.ex)) C = await full(want);
  else {
    const r = await xKlPage(sym, iv, 0), last = C.bars.length ? C.bars[C.bars.length - 1].t : 0;
    if (r.length && last && r[0].t > last + ms) C = await full(Math.max(want, C.bars.length));   // 中間斷掉：重新補齊
    else if (r.length) { C.bars = C.bars.filter(b => b.t < r[0].t).concat(r); if (C.bars.length > 25000) C.bars = C.bars.slice(-25000); }
  }
  return C.bars.filter(b => b.t + ms <= now).slice(-want);
}
// 🚦 趨勢紅綠燈：5 格＝M5、M15、H1、H4、D1，每格用已收盤 K 線的 EMA20 和 EMA50 比：EMA20 在上＝多（綠）、在下＝空（紅）
//    3 格以上跟訊號同方向＝順勢，3 格以上反方向＝逆勢（K 線用 Bitunix，1 分鐘內同一個幣共用結果）
const XTF = [['M5', '5m', 5 * 60000], ['M15', '15m', 15 * 60000], ['H1', '1h', HOUR], ['H4', '4h', 4 * HOUR], ['D1', '1d', 24 * HOUR]];
const XTC = {};
async function xTrend(sym) {
  const now = Date.now(); if (XTC[sym] && now - XTC[sym].at < 60000) return XTC[sym].v;
  const c = [];
  for (const [, iv, ms] of XTF) {
    try { const B = await xKl(sym, iv, ms, 200); c.push(B.length < 60 ? 0 : o8Ema(B, 20) > o8Ema(B, 50) ? 1 : -1); } catch (e) { c.push(0); }
  }
  const v = { c, up: c.filter(x => x > 0).length, dn: c.filter(x => x < 0).length, at: now };
  XTC[sym] = { at: now, v }; return v;
}
const xWith = s => !s.tr ? 0 : (s.tr.up >= 3 ? 1 : s.tr.dn >= 3 ? -1 : 0) === s.dir ? 1 : (s.tr.up >= 3 || s.tr.dn >= 3) ? -1 : 0;   // 1＝順勢、-1＝逆勢、0＝看不出來
function xTrLine(s) {                                  // DC 訊息最後一行
  if (!s.tr) return '';
  const w = xWith(s), cells = s.tr.c.map(x => x > 0 ? '🟩' : x < 0 ? '🟥' : '⬜').join('');
  return `\n🚦 ${cells}（M5→D1）${s.tr.up} 多 ${s.tr.dn} 空・${w > 0 ? '**順勢**' : w < 0 ? '**⚠️ 逆勢**' : '趨勢不明'}`;
}
// 💬 額外進場的 Discord 卡片（embed）：左邊色條＝方向（多綠、空紅、不掛單灰），價位排成格子，最下面一行是趨勢紅綠燈
const XEC = { up: 0x22c55e, dn: 0xef4444, mute: 0x6b7280 };
function xTrField(s) {                                 // 趨勢：順勢／逆勢放最前面，方向那邊的數字先寫；五個週期用箭頭
  if (!s.tr || !s.tr.c) return null;
  const T = s.tr, w = xWith(s), mine = s.dir > 0 ? `${T.up} 多 ${T.dn} 空` : `${T.dn} 空 ${T.up} 多`;
  const arrows = ['M5', 'M15', 'H1', 'H4', 'D1'].map((n, i) => `${n}${T.c[i] > 0 ? '▲' : T.c[i] < 0 ? '▼' : '·'}`).join('  ');
  return { name: '趨勢', value: `${w > 0 ? '🧭 **順勢**' : w < 0 ? '⚠️ **逆勢**' : '趨勢不明'}（${mine}）　\`${arrows}\``, inline: false };
}
const xF = (name, value, inline = true) => ({ name, value: String(value), inline });
const xEmb = (title, color, fields, footer, t, desc) => ({ embeds: [{ title, color, ...(desc ? { description: desc } : {}), fields: fields.filter(Boolean), footer: { text: footer }, timestamp: new Date(t).toISOString() }] });
function xMsg(s) {                                     // 🕯 CRT
  const P = XP[s.pair], sym = s.sym.replace(/USDT$/, ''), d = s.dir > 0;
  return xEmb(`🔔 ${sym}・${P.tf} CRT・${d ? '做多' : '做空'}`, d ? XEC.up : XEC.dn,
    [xF('方向', d ? '🟢 做多' : '🔴 做空'), xF('進場', fpx(s.px)), xF('SL', fpx(s.sl)), xF('TP1', fpx(s.tp1)), xF('TP2', fpx(s.tp2)), xF('TP3', fpx(s.tp3)), xTrField(s)],
    `${P.htfN} CRT → ${P.tf}・K 線收盤進場`, s.t);
}
function avMsg(s) {                                    // 📐 AVWAP
  const P = XP[s.pair], E = AVPS[s.eng || 0], sym = s.sym.replace(/USDT$/, ''), d = s.dir > 0;
  return xEmb(`📐 ${sym}・${P.tf} AVWAP 回踩・${d ? '做多' : '做空'}`, d ? XEC.up : XEC.dn,
    [xF('方向', d ? '🟢 做多' : '🔴 做空'), xF('進場', fpx(s.px)), xF('SL', fpx(s.sl)), xF('TP1', fpx(s.tp1)), xF('TP2', fpx(s.tp2)), xF('TP3', fpx(s.tp3)), xTrField(s)],
    `品質 ${s.q}%・${E.nm}${s.auto ? '・自動挑中' : ''}・到 TP1 後 SL 移到進場價`, s.t);
}
function o8Msg(s) {                                    // 🕗 8AM：Big 掛單／Weak 不掛單
  const sym = s.sym.replace(/USDT$/, ''), dl = s.dir < 0 ? '−Δ' : '+Δ', v = `${s.imb > 0 ? '+' : ''}${s.imb.toFixed(1)}%`, foot = `區間量佔 ${s.share.toFixed(1)}%・台北 08:00 開盤`;
  if (!s.qual) return xEmb(`🕗 ${sym}・8AM 開盤・Weak Δ ${v}`, XEC.mute, [xF('開盤價', fpx(s.px)), xF('區間量佔', `${s.share.toFixed(1)}%`), xTrField(s)], foot, s.t, '⏸ **不掛單**（Δ 不夠大，今天跳過）');
  const d = s.dir > 0;
  return xEmb(`🕗 ${sym}・8AM 開盤・Big ${dl} ${v}`, d ? XEC.up : XEC.dn,
    [xF('掛單', d ? '🟢 多單' : '🔴 空單'), xF('掛單價', `${fpx(s.px)}`), xF('區間量佔', `${s.share.toFixed(1)}%`), xF('TP', `${fpx(s.tp)}`), xF('SL', fpx(s.sl)), xF('​', '​'), xTrField(s)],
    `TP＝目前波段${d ? '高' : '低'}點（成交時會更新）・SL＝開盤價外加 0.1 ATR`, s.t);
}
const avMode = c => c.avMode === undefined || c.avMode === 'auto' ? 'auto' : Math.max(0, Math.min(5, +c.avMode || 0));
const avFor = (c, s) => { const m = avMode(c); return m === 'auto' ? !!s.auto : s.eng === m; };   // 這個人要不要收這筆（看他選自動還是某一組）
/* ======================== 🎗 額外進場④：Ribbon Trend（照擁有者給的腳本「Trend Target Ribbon（仿作版）」的預設值）——只發 Discord 通知，不下單 ========================
   只看 H4、H1（K 線用 Bitunix）：ALMA(34, 0.85, 6) 的斜率（跟 5 根前比、用 ATR14 當單位）> 0.08，而且收盤站上 ALMA + 0.65 × 標準差(20) → 翻多；反過來 → 翻空
   翻轉那根收盤進場；SL＝12 根內的波段低點（空＝高點），風險夾在 0.75～3 ATR；T1～T4＝1R～4R
   之後每根：同一根同時碰到 SL 和目標算 SL（保守）；碰到 SL 或到 T4 就結束；反方向翻轉＝被新訊號取代
   實測中：擁有者設密碼鎖住，只有擁有者和輸入過密碼的人看得到、收得到通知 */
const RBC = { almaLen: 34, almaOffset: 0.85, almaSigma: 6, slopeLen: 5, devLen: 20, confirmMult: 0.65, minSlope: 0.08, atrLen: 14, stopLookback: 12, minStopAtr: 0.75, maxStopAtr: 3.0 };
const RBP = { r4: { iv: '4h', ms: 4 * HOUR, tf: 'H4' }, r1: { iv: '1h', ms: HOUR, tf: 'H1' } };
function rbRun(B, C = RBC) {                           // 回傳每一次翻轉的交易計畫（hit＝達成幾個目標；st：0 進行中、-1 停損、1 到 T4、2 被反向翻轉取代）
  const n = B.length, len = C.almaLen, m = C.almaOffset * (len - 1), sg = len / C.almaSigma, W = []; let norm = 0;
  for (let k = 0; k < len; k++) { const w = Math.exp(-((k - m) ** 2) / (2 * sg * sg)); W.push(w); norm += w; }   // ta.alma：k＝0 是最舊那根
  const atr = toolAtr(B, C.atrLen), AH = [], out = []; let trend = 0, plan = null;
  for (let i = 0; i < n; i++) {
    const b = B[i]; let a = NaN, dev = NaN, lo = NaN, hi = NaN;
    if (i >= len - 1) { let s = 0; for (let k = 0; k < len; k++) s += W[k] * B[i - len + 1 + k].c; a = s / norm; }
    if (i >= C.devLen - 1) { let s = 0, q = 0; for (let k = i - C.devLen + 1; k <= i; k++) s += B[k].c; const mu = s / C.devLen; for (let k = i - C.devLen + 1; k <= i; k++) q += (B[k].c - mu) ** 2; dev = Math.sqrt(q / C.devLen); }
    if (i >= C.stopLookback - 1) { lo = Infinity; hi = -Infinity; for (let k = i - C.stopLookback + 1; k <= i; k++) { lo = Math.min(lo, B[k].l); hi = Math.max(hi, B[k].h); } }
    const A = atr[i];
    if (!(a === a) || !(dev === dev) || !(A === A) || A <= 0) continue;
    AH.push(a); const slope = AH.length > C.slopeLen ? (a - AH[AH.length - 1 - C.slopeLen]) / A : NaN;
    const band = dev * C.confirmMult; let flip = 0;
    if (slope === slope) {
      if (trend !== 1 && slope > C.minSlope && b.c > a + band) { trend = 1; flip = 1; }
      else if (trend !== -1 && slope < -C.minSlope && b.c < a - band) { trend = -1; flip = -1; }
    }
    if (flip) {
      if (plan && plan.st === 0) { plan.st = 2; plan.flip = true; plan.endAt = b.t; }
      let risk = flip > 0 ? b.c - lo : hi - b.c; const minR = A * C.minStopAtr, maxR = A * C.maxStopAtr;
      if (!(risk === risk) || risk < minR) risk = minR;
      if (risk > maxR) risk = maxR;
      plan = { i, t: b.t, dir: flip, px: b.c, risk, sl: b.c - flip * risk, tp1: b.c + flip * risk, tp2: b.c + flip * risk * 2, tp3: b.c + flip * risk * 3, tp4: b.c + flip * risk * 4, hit: 0, st: 0 };
      out.push(plan); continue;                          // 翻轉那根不檢查
    }
    if (!plan || plan.st !== 0) continue;
    const d = plan.dir;
    if (d > 0 ? b.l <= plan.sl : b.h >= plan.sl) { plan.st = -1; plan.endAt = b.t; continue; }   // 同一根碰到 SL 和目標：算 SL
    const reach = d > 0 ? b.h : b.l;
    for (const [k, p] of [[1, plan.tp1], [2, plan.tp2], [3, plan.tp3], [4, plan.tp4]]) if (plan.hit < k && d * (reach - p) >= 0) plan.hit = k;
    if (plan.hit >= 4) { plan.st = 1; plan.endAt = b.t; }
  }
  return out;
}
const rbLockOf = () => ST.xent.rbLock || null;
const rbOk = uid => { if (uid === ownerUid()) return true; const L = rbLockOf(); if (!L) return false; if (L.open) return true; const c = ST.xent.cfg[uid]; return !!(L.hash && c && c.rbV === L.v); };   // 實測鎖：擁有者、全部開放、或輸入過現在這組密碼的人
async function rbScan(pr) {                            // 每根 H4／H1 收盤後：掃有權限的人關注的幣，順便更新之前訊號走到哪
  const P = RBP[pr], X = ST.xent, now = Date.now(), want = new Set(); let n = 0, err = '';
  for (const [uid, c] of Object.entries(X.cfg)) { if (!ST.users.some(u => u.uid === uid) && uid !== ownerUid()) continue; if (rbOk(uid) && c.rb && c[pr] !== false) for (const s of c.symsRb || []) want.add(s); }
  for (const s of X.sigs) if (s.type === 'rb' && s.pair === pr && !s.done) want.add(s.sym);
  for (const sym of [...want].slice(0, 100)) {
    try {
      n++;
      const B = await xKl(sym, P.iv, P.ms, 1000); if (B.length < 120) throw new Error('K 線不夠');
      const R = rbRun(B), byT = new Map(R.map(x => [`${x.t}|${x.dir}`, x])), last = B.length - 1;
      for (const s of X.sigs) if (s.type === 'rb' && s.sym === sym && s.pair === pr && !s.done) {
        const x = byT.get(`${s.bt}|${s.dir}`); if (x) Object.assign(s, { hit: x.hit, st: x.st, flip: !!x.flip, done: x.st !== 0 }); else if (B[0].t > s.bt) { s.done = true; s.old = true; }
        dirty = true;
      }
      for (const x of R) {
        if (x.i < last - 1) continue;                    // 只要剛收盤的（最多晚一根）
        const id = `${sym}|${pr}|rb|${x.t}|${x.dir}`; if (X.seen[id]) continue;
        X.seen[id] = now;
        const tr = await xTrend(sym), s = { tr, id, sym, pair: pr, type: 'rb', dir: x.dir, bt: x.t, t: x.t + P.ms, px: x.px, sl: x.sl, tp1: x.tp1, tp2: x.tp2, tp3: x.tp3, tp4: x.tp4, hit: x.hit, st: x.st, done: x.st !== 0 };
        X.sigs.unshift(s); if (X.sigs.length > 600) X.sigs.length = 600; xNotify(s); dirty = true;
      }
    } catch (e) { err = `${sym}：${e.message}`; }
  }
  X.scanRb = { ...(X.scanRb || {}), [pr]: now, at: now, n, err }; dirty = true;
}
function rbMsg(s) {                                    // 🎗 Ribbon Trend
  const P = RBP[s.pair], sym = s.sym.replace(/USDT$/, ''), d = s.dir > 0;
  return xEmb(`🎗 ${sym}・${P.tf} Ribbon Trend・${d ? '翻多' : '翻空'}`, d ? XEC.up : XEC.dn,
    [xF('方向', d ? '🟢 做多' : '🔴 做空'), xF('進場', fpx(s.px)), xF('SL（−1R）', fpx(s.sl)), xF('T1（1R）', fpx(s.tp1)), xF('T2（2R）', fpx(s.tp2)), xF('T3（3R）', fpx(s.tp3)), xF('T4（4R）', fpx(s.tp4)), xTrField(s)],
    `${P.tf} 趨勢翻轉・K 線收盤進場・1R＝${fpx(Math.abs(s.px - s.sl))}`, s.t);
}
/* ======================== 🕗 額外進場②：8AM 開盤訂單流（照擁有者的 TradingView 指標「QEVRAX 8AM OF」的預設值）——只發 Discord 通知，不下單 ========================
   台北 08:00（＝UTC 00:00）開盤價；方向：開盤價在日線 EMA20（只用已收盤的日 K）下方只找空、上方只找多
   每根 15 分 K 收盤判斷：價格離開盤價 ≥ 0.25 × 日線 ATR14 → 波段形成，量「開盤價 ± 0.05 ATR」區間的淨 Δ（1 分 K：收紅＝買量、收黑＝賣量）
   Big Δ：同方向淨 Δ ≥ 20%、區間量 ≥ 波段總量 10% → 在開盤價掛限價單；SL＝開盤價外加 0.1 ATR；TP＝波段極值（成交時的低點／高點）
   Weak Δ：不掛單。同一根 K 同時碰到停利和停損，保守算停損 */
const O8 = { tf: 15 * 60000, ema: 20, atr: 14, minLeg: 0.25, zone: 0.05, minImb: 20, minShare: 10, stop: 0.10 };
function o8Ema(B, len) {                               // ta.ema（前 len 根用 SMA 起算）
  const a = 2 / (len + 1); let e = NaN, sum = 0;
  B.forEach((b, i) => { if (i < len) { sum += b.c; if (i === len - 1) e = sum / len; } else e = a * b.c + (1 - a) * e; });
  return e;
}
// 跑一天：D1＝已收盤的日 K（到昨天），M＝今天的 1 分 K；用 15 分 K 當圖表週期（只算已收盤的）
function o8Run(D1, M, day, now) {
  if (D1.length < O8.ema + 5) return null;
  const atr = toolAtr(D1, O8.atr).at(-1), ema = o8Ema(D1, O8.ema); if (!(atr > 0) || !(ema > 0)) return null;
  const G = new Map(); for (const b of M) { if (b.t < day || b.t >= day + 86400000) continue; const k = Math.floor((b.t - day) / O8.tf); if (!G.has(k)) G.set(k, []); G.get(k).push(b); }
  const bars = [...G.entries()].sort((a, b) => a[0] - b[0]).map(([k, g]) => ({ t: day + k * O8.tf, o: g[0].o, h: Math.max(...g.map(x => x.h)), l: Math.min(...g.map(x => x.l)), c: g[g.length - 1].c, sub: g })).filter(b => b.t + O8.tf <= now);
  if (!bars.length || bars[0].t !== day) return null;
  const open = bars[0].o, dir = open < ema ? -1 : 1, zHi = open + O8.zone * atr, zLo = open - O8.zone * atr;
  const r = { open, atr, ema, dir, phase: 1, imb: null, share: null, qual: false, formedAt: 0, tp0: null, sl: open - dir * O8.stop * atr, tgt: null, fillAt: 0, out: 0, outAt: 0, at: bars[bars.length - 1].t + O8.tf };
  let lo = bars[0].l, hi = bars[0].h, zD = 0, zV = 0, legV = 0;
  for (const b of bars) {
    let justFormed = false, justFilled = false, outcome = 0;
    if (r.phase === 1 || r.phase === 2) {
      if (r.phase === 1) for (const s of b.sub) { const d = s.c > s.o ? s.v : s.c < s.o ? -s.v : 0, p = (s.h + s.l) / 2; legV += s.v; if (p >= zLo && p <= zHi) { zD += d; zV += s.v; } }
      lo = Math.min(lo, b.l); hi = Math.max(hi, b.h);
    }
    if (r.phase === 1) {
      const ml = O8.minLeg * atr;
      if ((dir === -1 && open - lo >= ml) || (dir === 1 && hi - open >= ml)) {
        r.imb = zV > 0 ? zD / zV * 100 : 0; r.share = legV > 0 ? zV / legV * 100 : 0;
        r.qual = (dir === -1 ? r.imb <= -O8.minImb : r.imb >= O8.minImb) && r.share >= O8.minShare;
        r.phase = 2; r.formedAt = b.t + O8.tf; r.tp0 = dir === -1 ? lo : hi; justFormed = true;
      }
    }
    if (r.phase === 2 && !justFormed && (dir === -1 ? b.h >= open : b.l <= open)) {
      r.tgt = dir === -1 ? lo : hi; r.phase = 3; r.fillAt = b.t + O8.tf; justFilled = true;
      if (dir === -1 ? b.h >= r.sl : b.l <= r.sl) outcome = -1;
    }
    if (r.phase === 3 && !justFilled) { if (dir === -1 ? b.h >= r.sl : b.l <= r.sl) outcome = -1; else if (dir === -1 ? b.l <= r.tgt : b.h >= r.tgt) outcome = 1; }
    if (outcome) { r.phase = 4; r.out = outcome; r.outAt = b.t + O8.tf; }
  }
  r.lo = lo; r.hi = hi;
  return r;
}
const O8D = {};                                        // 日 K 快取：每個幣一天抓一次
async function o8Scan() {
  const X = ST.xent, now = Date.now(), day = Math.floor(now / 86400000) * 86400000, want = new Set();
  for (const s of X.sigs) if (s.type === 'o8' && !s.done && s.day < day) { s.done = true; s.exp = true; dirty = true; }   // 換日：沒成交／沒結算的收掉
  for (const [uid, c] of Object.entries(X.cfg)) { if (!c.o8 || !ST.users.some(u => u.uid === uid)) continue; for (const s of c.syms8 || []) want.add(s); }
  let n = 0;
  for (const sym of [...want].slice(0, 60)) {
    const id = `${sym}|o8|${day}`, old = X.sigs.find(s => s.id === id);
    if (old && old.done) continue;
    try {
      if (!O8D[sym] || O8D[sym].day !== day) O8D[sym] = { day, D1: await xKl(sym, '1d', 86400000, 400) };
      const M = (await xKl(sym, '1m', 60000, Math.ceil((now - day) / 60000) + 5)).filter(b => b.t >= day), r = o8Run(O8D[sym].D1, M, day, now); n++;
      if (!r || r.phase < 2) continue;
      const s = old || { id, sym, type: 'o8', day, t: r.formedAt, dir: r.dir, px: r.open, imb: r.imb, share: r.share, qual: r.qual, tp: r.tp0, sl: r.sl, phase: 2, done: !r.qual };
      if (r.qual) Object.assign(s, { phase: r.phase, tgt: r.tgt, fillAt: r.fillAt, out: r.out, outAt: r.outAt, done: r.phase === 4 });
      if (!old) { s.tr = await xTrend(sym); X.sigs.unshift(s); if (X.sigs.length > 300) X.sigs.length = 300; if (now - r.formedAt < 45 * 60000) xNotify(s); }
      dirty = true;
    } catch (e) { X.scan.err = `${sym}：${e.message}`; }
  }
  X.scan8 = { at: now, n }; dirty = true;
}

/* ========================= 🔮 仙人指路（K8 模型）========================= */
// 大週期反色吞噬定方向 → 切小週期找 K8（開盤跳過前 K1~K6 實體極值＋收盤同向＋在 P_ref 外側）→ 收盤進場、K8 影線防守
// 出場沿用：K8 影線當止損價（pSl）＋套保跟蹤＋到 1:1 先平 tpCut%；槓桿一律最大、調低保證金把最多虧損壓到設定值
function srxInit() {
  const S = ST.srx || (ST.srx = {});
  if (S.pass === undefined) S.pass = null;               // {salt,hash} 擁有者設的解鎖密碼
  if (!S.unlock) S.unlock = {};                          // { uid: 1 } 已解鎖的用戶
  if (!Array.isArray(S.excl)) S.excl = ['BTC', 'ETH', 'BNB', 'SOL', 'XRP', 'DOGE', 'ADA', 'TRX', 'TON', 'AVAX'];   // 排除市值前 10（base，擁有者可改）
  if (!S.st) S.st = {};                                  // 每個幣每個 config 的 setup 狀態
  if (!Array.isArray(S.sigs)) S.sigs = [];               // 最近訊號
  if (!S.scan) S.scan = { A: { at: 0, n: 0 }, B: { at: 0, n: 0 }, err: '' };
  if (typeof S.uniN !== 'number') S.uniN = 60;           // 掃描幣數上限（照成交量由大到小取，已排除前 10）
  if (typeof S.minQv !== 'number') S.minQv = 3e6;        // 最低 24h 成交額（U）
  if (!S.uni150) { if (S.uniN < 150) S.uniN = 150; S.uni150 = 1; dirty = true; }   // 擁有者要求：掃描幣數上限調到 150（只調一次，之後照設定）
  return S;
}
const srxUnlocked = uid => { uid = String(uid || '').replace(/~sim$/, ''); return uid === ownerUid() || !!(ST.srx && ST.srx.unlock && ST.srx.unlock[uid]); };
// 📈 跟 BTC 的走勢相似度：24 根 1 小時 K 的報酬率相關係數 ×100（−100～100，越高越跟著 BTC 走）
function btcSim(bars, btc) {
  const rb = new Map(); for (let i = 1; i < btc.length; i++) if (btc[i - 1].c > 0) rb.set(btc[i].t, btc[i].c / btc[i - 1].c - 1);
  const x = [], y = []; for (let i = 1; i < bars.length; i++) { const b = rb.get(bars[i].t); if (b != null && bars[i - 1].c > 0) { x.push(bars[i].c / bars[i - 1].c - 1); y.push(b); } }
  const n = Math.min(24, x.length); if (n < 12) return null;
  const X = x.slice(-n), Y = y.slice(-n), mx = X.reduce((a, v) => a + v, 0) / n, my = Y.reduce((a, v) => a + v, 0) / n;
  let sxy = 0, sxx = 0, syy = 0; for (let i = 0; i < n; i++) { const a = X[i] - mx, b = Y[i] - my; sxy += a * b; sxx += a * a; syy += b * b; }
  return sxx > 0 && syy > 0 ? Math.round(sxy / Math.sqrt(sxx * syy) * 100) : null;
}
/* 💓 外部心跳（2026-12-15）：GitHub 的排程檢查常常好幾個小時才跑一次，靠不住 → 改成伺服器每分鐘主動「打卡」到 healthchecks.io，
   超過幾分鐘沒打卡（整台主機掛掉、程式卡死、斷網）healthchecks.io 就發 Discord／Email。網址放在 data/healthcheck-url.txt 或環境變數 HC_URL，沒設就不打卡 */
const HC_FILE = path.join(DATA_DIR, 'healthcheck-url.txt');
setInterval(() => {
  let u = process.env.HC_URL || ''; if (!u) try { u = fs.readFileSync(HC_FILE, 'utf8').trim(); } catch (e) {}
  if (!/^https:\/\/hc-ping\.com\/[\w-]+(\/[\w-]+)?$/.test(u)) return;
  const age = SP_ONLY ? 0 : Date.now() - (SCAN.okAt || BOOT);   // 跟 /api/health 同一套：掃描卡住 10 分鐘也算異常
  fetch(u + (age < 10 * 60000 ? '' : '/fail'), { method: 'POST', body: `up ${Math.round((Date.now() - BOOT) / 60000)}m scanAge ${Math.round(age / 1000)}s`, signal: AbortSignal.timeout(10000) }).catch(() => {});
}, 60000);
const SRX_BTCMAX = 30;                                  // 🔮 BTC 相似度 30% 以上不開仙人指路單（2026-12-15 擁有者設定）
async function srxBtcNow(sym) {                          // 開單前：這個幣現在（最近 24 小時）跟 BTC 的相似度；30 分鐘內算過的直接用
  const c = SRXC.get(sym); if (c && c.v != null && Date.now() - c.at < 30 * 60000) return c.v;
  const [a, b] = await Promise.all([kl1h(sym), kl1h('BTCUSDT')]), v = btcSim(a, b);
  SRXC.set(sym, { v, at: Date.now() }); return v;
}
const SRXC = new Map();                                  // 等待中的幣：現在（最近 24 小時）的 BTC 相似度 { v, at }
const SRXCS = { at: 0, ok: 0, bad: 0, err: '' };         // 上一輪相似度計算的狀況（畫面上看得到，方便查問題）
const kl1h = async (sym, end) => {                       // 1 小時 K：先 Bitunix，抓不到換 Binance；end＝只要這個時間以前收盤的
  let B = [];
  try { B = end ? await xKlPage(sym, '1h', end) : await xKl(sym, '1h', HOUR, 30); } catch (e) { SRXCS.err = `Bitunix ${sym}：${e.message}`; }
  if (B.length < 13) { try { const r = await getJSON(`${BF}/fapi/v1/klines?symbol=${sym}&interval=1h&limit=40${end ? `&endTime=${end - 1}` : ''}`); B = r.map(k => ({ t: +k[0], o: +k[1], h: +k[2], l: +k[3], c: +k[4] })); } catch (e) {} }
  return B.filter(k => k.t + HOUR <= (end || Date.now()));
};
async function srxCorrTick() {
  const now = Date.now(); let ok = 0, bad = 0;
  try {
    const S = srxInit(), want = new Set();
    for (const [sym, st] of Object.entries(S.st || {})) for (const cfg of ['A', 'B']) { const cs = st[cfg]; if (cs && cs.dir && !cs.done) want.add(sym); }
    for (const X of allX()) for (const t of ltOpenTrades(X)) if (t.src === 'srx') want.add(t.sym);   // 持倉中的幣也算現在的相似度
    const todo = [...want].filter(s => !SRXC.has(s) || now - SRXC.get(s).at > (SRXC.get(s).v == null ? 5 : 30) * 60000).slice(0, 30);
    if (todo.length) { const btc = await kl1h('BTCUSDT');
      for (const sym of todo) { let v = null; try { v = btcSim(await kl1h(sym), btc); } catch (e) { SRXCS.err = `${sym}：${e.message}`; } SRXC.set(sym, { v, at: now }); v == null ? bad++ : ok++; await new Promise(f => setTimeout(f, 150)); } }
    let n = 0;                                           // 開過的單：進場前 24 小時的 BTC 相似度（算好就存在單上；算不出來的 1 小時後再試，最多 3 次）
    for (const X of allX()) for (const t of X.A.ltTrades) {
      if (t.src !== 'srx' || t.btcC != null || (t.btcN || 0) >= 3 || (t.btcT && now - t.btcT < HOUR) || !(t.et > 0) || n >= 10) continue; n++;
      try { const end = Math.floor(t.et / HOUR) * HOUR, [a, b] = await Promise.all([kl1h(t.sym, end), kl1h('BTCUSDT', end)]);
        const v = btcSim(a, b); t.btcT = now; t.btcN = (t.btcN || 0) + 1; if (v != null) t.btcC = v; v == null ? bad++ : ok++; dirty = true; } catch (e) { SRXCS.err = `${t.sym}：${e.message}`; }
      await new Promise(f => setTimeout(f, 250));
    }
  } catch (e) { SRXCS.err = e.message; log('BTC 相似度計算失敗', e.message); }
  Object.assign(SRXCS, { at: now, ok, bad }); if (bad && !ok) log('BTC 相似度這輪全部算不出來', SRXCS.err);
}
setTimeout(() => { srxCorrTick(); setInterval(srxCorrTick, 3 * 60000); }, 60000);
// ✋ 仙人指路的單是不是「自己平的」：網站平倉、一鍵全平；交易所平倉但平倉價不在止損附近（差 0.4% 以上）＝在 Bitunix App 自己平的；強平另外算
function srxManKind(t) {
  if (t.reason === 'manual' || t.reason === 'all') return 'man';
  if (t.reason === 'liq') return 'liq';
  if (t.reason !== 'exchange') return '';
  const px = +t.closePx || 0, sl = +t.pSl || 0;
  if (!(px > 0 && sl > 0)) return '';                    // 還查不到平倉價：分不出來，先照訊號結果算
  if (+t.pLk > 0 && Math.abs(px - t.pLk) / t.pLk < 0.004) return '';   // 🛡 平在開倉價附近＝保本止損觸發
  return Math.abs(px - sl) / sl < 0.004 ? '' : 'man';   // 平在止損價附近＝交易所止損觸發，照訊號結果算
}
function srxView(X, owner) {                             // 🔮 回給前端：沒解鎖只給鎖畫面，解鎖才給設定與訊號
  const S = srxInit(), C = X.A.lt, hasPw = !!(S.pass && S.pass.hash);
  if (!srxUnlocked(X.uid)) return { locked: true, hasPw };
  const open = X.A.ltTrades.filter(t => t.src === 'srx' && t.status === 'open');
  const waits = [];                                      // ⏳ 已武裝、等待小週期 K8 進場的幣
  for (const [sym, st] of Object.entries(S.st || {})) for (const cfg of ['A', 'B']) { const cs = st[cfg]; if (cs && cs.dir && !cs.done) waits.push({ sym, cfg, dir: cs.dir, pRef: cs.pRef, armT: cs.armT || cs.htfT || 0, btc: SRXC.has(sym) ? SRXC.get(sym).v : null }); }
  waits.sort((a, b) => (b.armT || 0) - (a.armT || 0));
  const m = srxSlmOf(C), fin = (s, k) => s.v === SRX_JV && s.j && s.j[k] && !s.j[k].prog;   // 📜 歷史訊號：照你選的止損（0.6／K8 影線）那一套結果
  const cmp = {}; for (const k of ['06', 'k8']) { const L = S.sigs.filter(s => fin(s, k)), rf = k === '06' ? 1 - SRX_SL6 : 1, R = L.reduce((a, s) => a + (+s.j[k].r || 0), 0);   // 兩種止損的比較：u＝換算成「每筆最多虧」的倍數（止損金額固定）
    cmp[k] = { n: L.length, w: L.filter(s => (+s.j[k].r || 0) > 0).length, be: L.filter(s => s.j[k].st === 'be' && !((+s.j[k].r || 0) > 0)).length, R:+R.toFixed(2), u: +(R / rf).toFixed(2) }; }
  const v = { locked: false, hasPw, cfg: { on: !!C.srxOn, a: C.srxA !== false, b: C.srxB !== false, max: C.srxMax, unit: C.srxUnit || 'U', cap: C.srxCap || 0, maxOpen: C.srxMaxOpen || 0, tpCut: C.srxTpCut, hold: C.srxHold, slm: m },
    open: open.map(t => ({ sym: t.sym, dir: t.dir, entry: t.entry, pSl: t.pSl, sl0: t.sl0 || t.pSl, slm: t.slm || (t.sl6 ? '06' : 'k8'), pTp: t.pTp, pLk: t.pLk || 0, lev: t.lev, margin: t.margin, roe: t.roe || 0, cur: t.cur || 0, et: t.et, tpair: t.tpair, tpN: t.tpN || 0, out: !!t.srxOut, exTP: !!t.exTP, tpNote: t.tpNote || '', btc0: t.btcC ?? null, btc: SRXC.has(t.sym) ? SRXC.get(t.sym).v : null })),
    waits: waits.slice(0, 40), sigs: S.sigs.slice(0, 40), cmp,
    corr: { ...SRXCS },
    trades: X.A.ltTrades.filter(t => t.src === 'srx').slice(0, 150).map(t => { const m0 = t.m0 || t.margin || 0;   // 📜 開過的單：BTC 相似度、時間、盈利 %（淨損益÷開倉保證金）、最大浮虧／浮盈 %（照槓桿算的報酬率）
      return { sym: t.sym, dir: t.dir, cfg: t.tpair || '', lev: t.lev, et: t.et, exitAt: t.exitAt || 0, open: t.status === 'open', reason: t.reason === 'exchange' ? (srxManKind(t) ? 'appman' : 'exchange') : t.reason || '', tpN: t.tpN || 0,
        m0: +(+m0 || 0).toFixed(4), pct: m0 > 0 ? +((t.status === 'open' ? ltNet(t) + (t.upnl || 0) : ltNet(t)) / m0 * 100).toFixed(1) : null, adv: +(+t.adv || 0).toFixed(1), fav: +(+t.fav || 0).toFixed(1), btc: t.btcC ?? null, net: +(t.status === 'open' ? ltNet(t) + (t.upnl || 0) : ltNet(t)).toFixed(2) }; }),
    man: X.A.ltTrades.filter(t => t.src === 'srx' && t.status === 'closed' && srxManKind(t)).slice(0, 200).map(t => {   // ✋ 自己手動平倉（網站／一鍵／App）、💥 強平的仙人指路單：用實際成交算 R（1R＝進場到 K8 影線），勝率、合計要算進去
      const sl0 = t.sl0 || t.pSl, q = t.qty0 || t.qty, risk = q > 0 && sl0 > 0 ? q * Math.abs(t.entry - sl0) : 0;
      return { card: t.card || '', k: srxManKind(t), sym: t.sym, dir: t.dir, cfg: t.tpair || '', et: t.et, exitAt: t.exitAt || 0, r: risk ? +((+t.realized || 0) / risk).toFixed(2) : 0, net: +ltNet(t).toFixed(2), tpN: t.tpN || 0 }; }),
    hist: S.sigs.filter(s => fin(s, m)).sort((a, b) => (b.j[m].exitAt || 0) - (a.j[m].exitAt || 0)).slice(0, 120)
      .map(s => { const J = s.j[m]; return { sym: s.sym, cfg: s.cfg, dir: s.dir, t: s.t, et: s.et, entry: s.entry, sl: s.sl, sl6: J.sl6, slm: m, tp: s.tp, st: J.st, exitAt: J.exitAt, exitPx: J.exitPx, r: J.r, chg: J.chg, mfe: J.mfe, tpN: J.tpN || 0, exits: J.exits || [] }; }),
    runN: S.sigs.filter(s => s.st === 'run' && !fin(s, m)).length, skip: (X.LT.srxSkip || []).slice(0, 20), scan: { A: S.scan.A, B: S.scan.B, err: S.scan.err } };
  if (owner) v.admin = srxAdminView(S);
  return v;
}
// ---- 純邏輯（已獨立單元測試，26/26 通過）----
const srxResample = (bars, bucketMs, anchorMs = 0) => {
  if (!bars || !bars.length) return [];
  const map = new Map(), out = [];
  for (const b of bars) {
    const key = Math.floor((b.t - anchorMs) / bucketMs);
    let g = map.get(key);
    if (!g) { g = { t: anchorMs + key * bucketMs, o: b.o, h: b.h, l: b.l, c: b.c, qv: b.qv || 0, n: 0, end: anchorMs + (key + 1) * bucketMs }; map.set(key, g); out.push(g); }
    g.h = Math.max(g.h, b.h); g.l = Math.min(g.l, b.l); g.c = b.c; g.qv += b.qv || 0; g.n++;
  }
  return out.sort((a, b) => a.t - b.t);
};
const srxClosed = (bars, now) => bars.filter(b => (b.end || 0) <= now);
const bodyHi = b => Math.max(b.o, b.c), bodyLo = b => Math.min(b.o, b.c);
const isRed = b => b.c > b.o, isBlack = b => b.c < b.o;   // 收紅＝漲、收黑＝跌
const srxEngBody = (p, c) => bodyHi(c) >= bodyHi(p) && bodyLo(c) <= bodyLo(p);
const bearEngulf = (p, c) => isRed(p) && isBlack(c) && srxEngBody(p, c);   // 黑吞 → 觸發做多
const bullEngulf = (p, c) => isBlack(p) && isRed(c) && srxEngBody(p, c);   // 紅吞 → 觸發做空
const srxMa = (bars, n, idx) => { if (idx + 1 < n) return NaN; let s = 0; for (let i = idx - n + 1; i <= idx; i++) s += bars[i].c; return s / n; };
function k8Hit(ltf, dir, pRef) {
  const n = ltf.length; if (n < 8) return null;
  const K8 = ltf[n - 1], w = ltf.slice(n - 8, n - 2);     // K1~K6
  if (!w.length) return null;
  if (dir > 0) { const hi6 = Math.max(...w.map(bodyHi)); if (K8.o > hi6 && isRed(K8) && K8.o > pRef) return { dir: 1, entry: K8.c, sl: K8.l, k8t: K8.t }; }
  else { const lo6 = Math.min(...w.map(bodyLo)); if (K8.o < lo6 && isBlack(K8) && K8.o < pRef) return { dir: -1, entry: K8.c, sl: K8.h, k8t: K8.t }; }
  return null;
}
// ---- 掃描編排 ----
const SRX_DAY = 86400000, SRX_H = 3600000;
const srxUserOn = (L, cfg) => !!L.srxOn && (cfg === 'A' ? L.srxA !== false : L.srxB !== false);   // 兩個模式可同時開
const srxCfgActive = cfg => allX().some(X => srxUserOn(X.A.lt, cfg) && srxUnlocked(X.uid));
const srxAdminView = S => ({ excl: S.excl, uniN: S.uniN, minQv: S.minQv, bxOnly: S.bxOnly !== false, uni: { at: SRXU.at, bn: SRXU.bn, main: SRXU.main || [], extra: SRXU.extra, err: SRXU.err } });
const SRXU = { at: 0, bn: 0, extra: [], err: '' };
// 📈 美股、ETF、黃金、原油這類非加密幣：只在 Bitunix 上架的一律算，再加上 Binance 也有上的常見代號
const SRX_TF = new Set(('XAU XAG XPT XPD CL BZ WTI BRENT NATGAS NG COPPER HG SPY QQQ TQQQ SQQQ SOXL SOXS IWM DIA EWY EWJ KORU ' +
  'NVDA TSLA AAPL MSFT GOOGL GOOG AMZN META NFLX AMD INTC MU AVGO TSM COIN MSTR HOOD CRCL PLTR ORCL SNDK SAMSUNG SKHYNIX SKHY MUU SNXX SPCX ANTHROPIC MINIMAX OPENAI').split(' '));
const srxTradfi = sym => SRXU.extra.includes(sym) || SRX_TF.has(String(sym).replace(/USDT$/, ''));
const US_HOL = new Set(['2026-01-01', '2026-01-19', '2026-02-16', '2026-04-03', '2026-05-25', '2026-06-19', '2026-07-03', '2026-09-07', '2026-11-26', '2026-12-25',
  '2027-01-01', '2027-01-18', '2027-02-15', '2027-03-26', '2027-05-31', '2027-06-18', '2027-07-05', '2027-09-06', '2027-11-25', '2027-12-24']);   // 美股休市日（紐約時間）
function usClosed(now = Date.now()) {                     // 美國假日：紐約時間的週六、週日、美股休市日 → 回傳原因；平日回傳 ''
  const p = Object.fromEntries(new Intl.DateTimeFormat('en-US', { timeZone: 'America/New_York', year: 'numeric', month: '2-digit', day: '2-digit', weekday: 'short' }).formatToParts(new Date(now)).map(x => [x.type, x.value]));
  const d = `${p.year}-${p.month}-${p.day}`;
  return p.weekday === 'Sat' || p.weekday === 'Sun' ? `紐約時間週${p.weekday === 'Sat' ? '六' : '日'}` : US_HOL.has(d) ? `美股休市日 ${d}` : '';
}    // 上一次掃描的幣：Binance 排名幾個＋只在 Bitunix 上架的幾個（給擁有者設定看）
async function srxUniverse() {
  const S = srxInit();
  await ltPair('BTCUSDT').catch(() => {});               // 確保 Bitunix 交易對已載入
  const uni = await BN.universe().catch(() => []), bx = LTP.pairs, excl = new Set((S.excl || []).map(x => String(x).toUpperCase()));
  const ok = sym => /USDT$/.test(sym) && bx.has(sym) && bx.get(sym).symbolStatus === 'OPEN' && !excl.has(sym.replace(/USDT$/, '').toUpperCase()) && !apiNo(sym);
  const main = uni.filter(u => u.qv >= S.minQv && ok(u.sym)).sort((a, b) => b.qv - a.qv).slice(0, Math.max(1, S.uniN)).map(u => u.sym);
  let extra = [];
  if (S.bxOnly !== false) {                              // ➕ 只在 Bitunix 上架、Binance 沒有的幣：用 Bitunix 自己的 24h 成交額排，一樣要過最低成交額，最多再加「掃描幣數上限」個
    const onBn = new Set(uni.map(u => u.sym));
    try { const L = await bxTickers(true); extra = L.filter(u => !onBn.has(u.sym) && u.qv >= S.minQv && ok(u.sym)).sort((a, b) => b.qv - a.qv).slice(0, Math.max(1, S.uniN)).map(u => u.sym); SRXU.err = ''; }
    catch (e) { SRXU.err = e.message; log('仙人指路：Bitunix 行情抓不到，這輪只掃 Binance 有的幣', e.message); }
  }
  Object.assign(SRXU, { at: Date.now(), bn: main.length, main, extra });
  return [...main, ...extra];
}
// 大週期 setup 狀態機：反色吞噬定方向、反向吞噬／(B)跌破 40MA 作廢、同向吞噬刷新 P_ref、只打第一個
function srxSetup(cs, cfg, htfAll, htfClosed, ma40) {
  const n = htfClosed.length; if (n < 2) return;
  const last = htfClosed[n - 1], prev = htfClosed[n - 2];
  if (cs.htfT === last.t) return;                        // 這根大週期 K 已處理過
  cs.htfT = last.t;
  const be = bearEngulf(prev, last), bu = bullEngulf(prev, last);
  const idx = htfAll.findIndex(b => b.t === last.t), nb = idx >= 0 ? htfAll[idx + 1] : null, pRef = nb ? nb.o : last.c;
  if (cs.dir > 0 && bu) cs.dir = 0;                      // 反向紅吞 → 放棄做多
  if (cs.dir < 0 && be) cs.dir = 0;                      // 反向黑吞 → 放棄做空
  if (be && (cfg === 'A' || (ma40 != null && last.c > ma40))) { cs.dir = 1; cs.pRef = pRef; cs.done = false; cs.armT = last.t; }
  else if (bu && (cfg === 'A' || (ma40 != null && last.c < ma40))) { cs.dir = -1; cs.pRef = pRef; cs.done = false; cs.armT = last.t; }
  if (cfg === 'B' && ma40 != null) { if (cs.dir > 0 && last.c < ma40) cs.dir = 0; if (cs.dir < 0 && last.c > ma40) cs.dir = 0; }   // (B) 跌破/升破 40MA 作廢
}
function srxFire(sym, cfg, hit, now) {
  const S = srxInit(), id = `srx|${sym}|${cfg}|${hit.k8t}|${hit.dir}`;
  const c = { id, sym, dir: hit.dir, src: 'srx', ttype: 'k8', tpair: cfg, last: hit.entry, sl: hit.sl, abN: 0 };
  S.sigs.unshift({ id, sym, cfg, dir: hit.dir, t: hit.k8t, at: now, entry: hit.entry, sl: hit.sl, tp: hit.entry + (hit.entry - hit.sl), et: hit.k8t + (cfg === 'A' ? SRX_DAY : 3 * SRX_H), st: 'run' }); if (S.sigs.length > 300) S.sigs.length = 300;   // st：run 追蹤中 → tp／sl／exp（見 srxTrack）
  for (const X of allX()) if (srxUserOn(X.A.lt, cfg) && srxUnlocked(X.uid)) ltOpen(X, c).catch(e => log('仙人指路下單失敗', X.uid, sym, e.message));
  try { dcX(ctx(ownerUid()), srxSigEmb(sym, cfg, hit, srxSlmOf((ctx(ownerUid()).A || {}).lt))); } catch (e) {}   // 🔮 卡片（紫色邊框），樣式跟特級咒具一樣
  dirty = true;
}
function srxSigEmb(sym, cfg, hit, slm) {                 // 🔮 仙人指路訊號卡片：方向、進場、兩種止損、三批止盈
  const d = hit.dir > 0, R = Math.abs(hit.entry - hit.sl), pct = x => `${(Math.abs(x / hit.entry - 1) * 100).toFixed(2)}%`, s6 = srxSl6(hit.entry, hit.sl);
  const tp = ([r, f], i) => { const px = hit.entry + hit.dir * r * R; return xF(`TP${i + 1}（${r}R 出 ${Math.round(f * 100)}%）`, px > 0 ? `${fpx(px)}（${pct(px)}）` : '到不了（價格會低於 0）'); };
  return xEmb(`🔮 ${sym.replace(/USDT$/, '')}・${cfg === 'A' ? '18D→日' : '日→3H'} K8・${d ? '做多' : '做空'}`, 0xa855f7,
    [xF('方向', d ? '🟢 做多' : '🔴 做空'), xF('進場（K8 收盤）', fpx(hit.entry)),
      xF(`SL 守 0.6${slm === '06' ? '（你用這個）' : ''}`, `${fpx(s6)}（${pct(s6)}）`), xF(`SL K8 ${d ? '最低' : '最高'}影線${slm === 'k8' ? '（你用這個）' : ''}`, `${fpx(hit.sl)}（${pct(hit.sl)}）`),
      ...SRX_TPL.map(tp), xF('大週期', `${cfg === 'A' ? '18D' : '日線'} ${d ? '黑吞（反色）→ 做多' : '紅吞（反色）→ 做空'}`)],
    `1R＝進場到 K8 影線 ${pct(hit.sl)}・止損不移動・18D 出現反向吞噬剩下全出・最大槓桿、每筆虧損固定`, hit.k8t || Date.now());
}
async function srxScan(cfg) {
  const S = srxInit(); if (!srxCfgActive(cfg)) return;
  const now = Date.now(), syms = await srxUniverse().catch(() => []), ltfMs = cfg === 'A' ? SRX_DAY : 3 * SRX_H; let n = 0;
  for (const sym of syms) {
    try {
      let htfAll, htfClosed, ltfClosed, ma40 = null;
      if (cfg === 'A') {                                 // HTF=18D（1d 重組）、LTF=日
        const d1 = await xKl(sym, '1d', SRX_DAY, 420); if (d1.length < 60) continue;
        htfAll = srxResample(d1, 18 * SRX_DAY, 0); htfClosed = srxClosed(htfAll, now);
        ltfClosed = d1;                                  // xKl 回傳的已是收盤 K
      } else {                                           // HTF=日（＋40MA）、LTF=3H（1h 重組）
        const d1 = await xKl(sym, '1d', SRX_DAY, 60); if (d1.length < 42) continue;
        const h1 = await xKl(sym, '1h', SRX_H, 320); if (h1.length < 30) continue;
        htfAll = d1.map(b => ({ ...b, end: b.t + SRX_DAY })); htfClosed = htfAll;
        ma40 = srxMa(d1, 40, d1.length - 1);
        ltfClosed = srxClosed(srxResample(h1, 3 * SRX_H, 0), now);
      }
      n++;
      const st = S.st[sym] || (S.st[sym] = {}), cs = st[cfg] || (st[cfg] = { dir: 0, pRef: 0, done: false, htfT: 0, firedK8: 0 });
      srxSetup(cs, cfg, htfAll, htfClosed, ma40);
      if (cs.dir && !cs.done && ltfClosed.length >= 8) {
        const hit = k8Hit(ltfClosed, cs.dir, cs.pRef), lastT = ltfClosed[ltfClosed.length - 1].t;
        if (hit && hit.k8t === lastT && cs.firedK8 !== lastT && now - (lastT + ltfMs) < ltfMs) {   // 只打剛收盤那根 K8（避免開機補到舊訊號）
          cs.done = true; cs.firedK8 = lastT; srxFire(sym, cfg, hit, now);
        }
      }
      await sleep(120);
    } catch (e) { S.scan.err = `${sym}：${e.message}`; }
  }
  S.scan[cfg] = { at: now, n }; dirty = true;
}
/* 📜 仙人指路歷史訊號：每個訊號 K8 收盤進場後追蹤走勢（跟有沒有人下單無關，看的是訊號本身）
   先碰到 1:1 算 🎯 止盈、先碰到 K8 止損算 ❌ 止損（同一根 K 兩個都碰到：分不出先後，保守算止損）；太久都沒碰到算 ⏳ 到期
   A（18D→日）用 4H K 線看、最多追 60 天；B（日→3H）用 1H K 線看、最多追 20 天 */
/* 2026-12-11 起照實際出場規則判（v:2）：止損守 0.6、套框分批 10R 出 50%／20R 出 30%／50R 出 20%（R＝進場到 K8 影線）、進場後 18D 出現反向吞噬剩下全出；
   同一根 K 碰到止損和止盈：保守先算止損。結果：win 三批都出完、sl 打到 0.6（可能已經先出過幾批）、htf 18D 吞噬出場、exp 追太久用最後價格結算（A 180 天、B 60 天） */
const SRX_EXP = { A: 180 * SRX_DAY, B: 60 * SRX_DAY };
function srxJudge(s, bars, now, h18, m) {                // 純邏輯：回傳結果（還沒跑完回傳 { prog }）；h18＝18D K 線（用來找吞噬出場，可不給）；m＝止損 '06' 守 0.6／'k8' K8 影線
  const up = s.dir > 0, d = up ? 1 : -1, risk = Math.abs(s.entry - s.sl), sl = srxSlPx(m || '06', s.entry, s.sl), tps = SRX_TPL.map(([r]) => s.entry + d * r * risk);
  let hx = null;
  if (h18) for (let i = 1; i < h18.length; i++) { const b = h18[i]; if (b.end > s.et && b.end <= now && (up ? bearEngulf(h18[i - 1], b) : bullEngulf(h18[i - 1], b))) { hx = b; break; } }
  let best = 0, last = null, rem = 1, got = 0, n = 0, be = false; const ex = [];   // be：已經到 2.5R，止損移到開倉價（從下一根 K 開始算，同一根分不出先後）
  const out = (st, px, t) => {
    if (rem > 1e-9) { got += rem * d * (px - s.entry) / risk; ex.push({ t, px, f: +rem.toFixed(2), why: st }); }
    const r = +(got - 2 * SRX_FEE * s.entry / risk).toFixed(2);   // 扣掉開倉＋平倉手續費（換算成 R）
    return { st, exitPx: px, exitAt: t, r, chg: +(r * risk / s.entry * 100).toFixed(2), mfe: +best.toFixed(2), tpN: n, exits: ex, sl6: sl };
  };
  for (const b of bars) {
    if (b.t < s.et) continue;
    if (hx && b.t >= hx.end) return out('htf', hx.c, hx.end);
    last = b;
    if (be && (up ? b.l <= s.entry : b.h >= s.entry)) return out('be', s.entry, b.t);
    if (up ? b.l <= sl : b.h >= sl) return out('sl', sl, b.t);
    best = Math.max(best, d * ((up ? b.h : b.l) - s.entry) / risk);   // 最多曾經跑到幾 R
    if (best >= SRX_BE) be = true;
    while (n < tps.length && tps[n] > 0 && (up ? b.h >= tps[n] : b.l <= tps[n])) { const [R, f] = SRX_TPL[n]; got += f * R; rem -= f; ex.push({ t: b.t, px: tps[n], f, why: 'tp' }); n++; }
    if (n >= tps.length) { rem = 0; return out('win', tps[n - 1], b.t); }
  }
  if (hx && now >= hx.end) return out('htf', hx.c, hx.end);
  if (last && now - s.et > (SRX_EXP[s.cfg] || SRX_EXP.B)) return out('exp', last.c, last.t);
  return { prog: true, tpN: n, mfe: +best.toFixed(2), exits: ex, sl6: sl };   // 還在跑：記一下目前出了幾批
}
async function srxTrack() {
  const S = srxInit(), now = Date.now();
  for (const s of S.sigs) if (s.v !== SRX_JV && s.st !== 'bad') {   // 兩種止損（守 0.6／K8 影線）各判一次，結果放 s.j['06']／s.j.k8；判法或止盈表換了（SRX_JV）就全部重判
    s.st = 'run'; s.chk = 0; s.j = {}; s.v = SRX_JV; for (const k of ['exitPx', 'exitAt', 'r', 'chg', 'mfe', 'tpN', 'exits', 'sl6']) delete s[k]; dirty = true;
  }
  const run = S.sigs.filter(s => !s.st || s.st === 'run');
  for (const s of run) {                                  // 補齊舊訊號的欄位：1:1 價、進場時間（K8 收盤）
    if (!(s.entry > 0 && s.sl > 0) || s.entry === s.sl) { s.st = 'bad'; dirty = true; continue; }
    if (!s.tp) s.tp = s.entry + (s.entry - s.sl);
    if (!s.et) s.et = s.t + (s.cfg === 'A' ? SRX_DAY : 3 * SRX_H);
    if (!s.st) { s.st = 'run'; dirty = true; }
  }
  const todo = run.filter(s => s.st === 'run' && now > s.et).sort((a, b) => (a.chk || 0) - (b.chk || 0)).slice(0, 40);   // 最久沒檢查的先看，一次最多 40 筆
  for (const s of todo) {
    const age = now - s.et, A = s.cfg === 'A', iv = A ? (age < 95 * SRX_DAY ? '4h' : '1d') : (age < 24 * SRX_DAY ? '1h' : '4h'), ms = { '1h': SRX_H, '4h': 4 * SRX_H, '1d': SRX_DAY }[iv];
    let bars, h18 = null; try { bars = await xKl(s.sym, iv, ms, Math.min(600, Math.ceil(age / ms) + 3)); } catch (e) { continue; }
    try { const d1 = await xKl(s.sym, '1d', SRX_DAY, 420); h18 = srxClosed(srxResample(d1, 18 * SRX_DAY, 0), now); } catch (e) {}
    s.j = s.j || {}; for (const m of ['06', 'k8']) if (!s.j[m] || s.j[m].prog) s.j[m] = srxJudge(s, bars, now, h18, m);
    if (!s.j['06'].prog && !s.j.k8.prog) s.st = 'done';
    s.chk = now; dirty = true; await sleep(150);
  }
}
/* ⏳ 等待中的訊號：點進去看圖表＋說明「現在在等什麼、預計哪裡進場、止損止盈大概在哪」
   用跟掃描一樣的 Bitunix K 線（B：1H 重組成 3H；A：日線），加上現在還沒收盤的那根（＝下一根 K8 候選）
   下一根 K8：開盤要跳過前 6 根（K1～K6）實體最高／最低，而且在參考線 P 外側，收紅／收黑 → 收盤進場；止損＝K8 最低／最高影線；止盈＝1:1 */
async function srxWaitInfo(sym, cfg, cs, slm) {
  const now = Date.now(), ltfMs = cfg === 'A' ? SRX_DAY : 3 * SRX_H, up = cs.dir > 0;
  const raw = (await xKlPage(sym, cfg === 'A' ? '1d' : '1h', 0)).filter(b => b.t <= now);   // 最新 200 根（含還沒收盤那根）
  const all = cfg === 'A' ? raw.map(b => ({ ...b, end: b.t + SRX_DAY })) : srxResample(raw, ltfMs, 0);
  const closed = all.filter(b => b.end <= now), cur = all.find(b => b.t <= now && now < b.end) || null, n = closed.length;
  if (n < 8) throw new Error('K 線不夠，稍後再試');
  const lvl = w => up ? Math.max(...w.map(bodyHi)) : Math.min(...w.map(bodyLo));
  const w1 = closed.slice(n - 7, n - 1), ext1 = lvl(w1), need1 = up ? Math.max(ext1, cs.pRef) : Math.min(ext1, cs.pRef);   // 現在這根（cur）當 K8 的條件
  const w2 = closed.slice(n - 6, n), ext2 = lvl(w2), need2 = up ? Math.max(ext2, cs.pRef) : Math.min(ext2, cs.pRef);       // 現在這根沒過 → 下一根當 K8 的條件
  const px = (PX.map && PX.map[sym]) || (cur && cur.c) || closed[n - 1].c;
  const rng = closed.slice(-20).reduce((s, b) => s + (b.h - b.l), 0) / Math.min(20, n);   // 最近 20 根平均振幅（粗估止損用）
  const live = !!(cur && (up ? cur.o > need1 : cur.o < need1));                            // 這根開盤已經符合：收盤收對顏色就進場
  let est;
  if (live) { const e = px, sl = up ? Math.min(cur.l, cur.o) : Math.max(cur.h, cur.o); est = { entry: e, sl0: sl, rough: false, colorOk: up ? px > cur.o : px < cur.o }; }
  else { const e = need2, sl = up ? e - rng * .8 : e + rng * .8; est = { entry: e, sl0: sl, rough: true }; }
  est.sl = srxSlPx(slm, est.entry, est.sl0); est.slm = slm || '06';   // 🔮 照自己選的止損（0.6／K8 影線）
  est.tps = SRX_TPL.map(([r]) => est.entry + r * (est.entry - est.sl0)); est.tp = est.tps[0];   // 套框分批出場 10R／20R／50R（R 照 K8 影線算）
  let ma40 = null; if (cfg === 'B') { try { const d1 = await xKl(sym, '1d', SRX_DAY, 60); ma40 = srxMa(d1, 40, d1.length - 1); if (!isFinite(ma40)) ma40 = null; } catch (e) {} }
  const B = all.slice(-70).map(b => ({ t: b.t, o: b.o, h: b.h, l: b.l, c: b.c }));
  return { sym, cfg, dir: cs.dir, pRef: cs.pRef, armT: cs.armT || 0, ltfMs, bars: B, px, ma40, live, est, rng,
    win1: w1.map(b => b.t), k7: closed[n - 1].t, need1, ext1, win2: w2.map(b => b.t), need2, ext2, cur: cur ? { t: cur.t, o: cur.o, h: cur.h, l: cur.l, c: cur.c, end: cur.end } : null };
}
/* 🔮 套框出場：持倉期間 18D 出現黑吞（做多）／紅吞（做空）→ 全數出場（說明書：後續 18D 黑吞，全數出場，重新找條件）
   用跟掃描同一套 18D（日線重組），只看「進場之後才收盤」的那根 18D；每 15 分鐘檢查一次，標記 t.srxOut，交給 ltManageX 平倉 */
async function srxHtfExitTick() {
  const open = []; for (const X of allX()) for (const t of ltOpenTrades(X)) if (t.src === 'srx' && !t.srxOut) open.push(t);
  if (!open.length) return;
  const now = Date.now();
  for (const sym of [...new Set(open.map(t => t.sym))]) {
    try {
      const d1 = await xKl(sym, '1d', SRX_DAY, 420), H = srxClosed(srxResample(d1, 18 * SRX_DAY, 0), now), n = H.length; if (n < 2) continue;
      const prev = H[n - 2], last = H[n - 1], be = bearEngulf(prev, last), bu = bullEngulf(prev, last);
      for (const t of open) if (t.sym === sym && last.end > t.et && (t.dir > 0 ? be : bu)) { t.srxOut = last.t; dirty = true; log('仙人指路 18D 吞噬出場', t.sym, t.dir > 0 ? '做多' : '做空'); }
    } catch (e) {}
    await sleep(150);
  }
}
setInterval(() => { srxHtfExitTick().catch(e => log('仙人指路 18D 出場檢查失敗', e.message)); }, 15 * 60000);
/* 🔮 止損守 0.6（2026-12-10）：更新前開的仙人指路單，止損從 K8 影線改到 0.6（止盈價位不動，照 K8 影線算 R），
   交易所上的止損一起改；每個帳號發一則 DC 列出改了哪些單。之後新開的單開倉時就直接掛 0.6，不另外通知 */
async function srxSl6Migrate() {
  for (const X of allX()) {
    if (srxSlmOf(X.A.lt) === 'k8') continue;            // 選了 K8 影線止損的人不改
    const L = ltOpenTrades(X).filter(t => t.src === 'srx' && t.pSl > 0 && t.entry > 0 && !t.sl6 && !t.slm && !t.closing);
    if (!L.length) continue;
    const lines = [];
    for (const t of L) {
      const sl0 = t.pSl, sl = srxSl6(t.entry, sl0), px = PX.map[t.sym] || t.cur || 0;
      t.sl0 = sl0; t.pSl = sl; t.sl6 = 1; touchLT(X);
      const gone = px > 0 && t.dir * (px - sl) <= 0;   // 現價已經在 0.6 外面：機器人會直接出場
      let ex = '';
      if (gone) ex = '現價已經在 0.6 外面，機器人直接出場';
      else if (t.srvSL) ex = '交易所不給改，由機器人到價出場';
      else { const r = await ltSlPx(X, t, sl).catch(e => ({ ok: false, err: e.message })); ex = r.ok ? '交易所止損已改' : r.api ? (t.srvSL = true, '交易所不給改，由機器人到價出場') : '交易所暫時改不了，每分鐘重試；機器人到價也會出場'; }
      lines.push(`・${t.dir > 0 ? '🟢' : '🔴'} **${mdEsc(t.sym)}** 進場 ${fpx(t.entry)}：止損 ${fpx(sl0)} → **${fpx(sl)}**（${ex}）`);
      await sleep(300);
    }
    dcX(X, `🔮 **仙人指路止損改成守 0.6**，改了 ${L.length} 筆：\n${lines.join('\n')}\n止盈價位不變（還是照 K8 影線算的 10R／20R／50R）。之後新開的單會直接掛 0.6`);
    log('仙人指路止損改 0.6', X.uid, L.length);
  }
}
setTimeout(() => { srxSl6Migrate().catch(e => log('仙人指路止損改 0.6 失敗', e.message)); }, 45000);
/* 🔮 2026-12-12 止盈改成 5R 出 50%／6R 出 30%／8R 出 20%：開著的仙人指路單一起換新表（已經出過的批數不變，接著用新表的下一批）。
   每個帳號發一則 DC 列出每筆的新止盈價；現價已經超過下一批的，機器人下一次檢查就會直接出那一批 */
async function srxTplMigrate() {
  for (const X of allX()) {
    const L = ltOpenTrades(X).filter(t => t.src === 'srx' && t.entry > 0 && (t.sl0 || t.pSl) > 0 && t.tplV !== SRX_TPLV);
    if (!L.length) continue;
    const lines = [];
    for (const t of L) {
      const N = t.tpN || 0, px = PX.map[t.sym] || t.cur || 0; t.tplV = SRX_TPLV;
      if (N < SRX_TPL.length) t.pTp = srxTpPx(t, N);
      const nx = SRX_TPL.map(([r, f], i) => i < N ? '' : `${r}R ${srxTpPx(t, i) > 0 ? fpx(srxTpPx(t, i)) : '價格到不了'} 出 ${Math.round(f * 100)}%`).filter(Boolean).join('、');
      const hit = N < SRX_TPL.length && px > 0 && t.dir * (px - srxTpPx(t, N)) >= 0;
      lines.push(`・${t.dir > 0 ? '🟢' : '🔴'} **${mdEsc(t.sym)}**${N ? `（已出 ${N} 批）` : ''}：${nx || '已全部出完'}${hit ? '\n　⚡ 現價已經超過下一批，機器人會馬上出這一批' : ''}`);
    }
    touchLT(X); dirty = true;
    if (!X.sim) dcX(X, `🔮 **仙人指路止盈改成 5R 出 50%、6R 出 30%、8R 出 20%**，手上 ${L.length} 筆一起改：\n${lines.join('\n')}\n止損不變。之後新開的單直接用新的止盈`);
    log('仙人指路止盈換新表', X.uid, L.length);
  }
}
setTimeout(() => { srxTplMigrate().catch(e => log('仙人指路止盈換新表失敗', e.message)); }, 50000);
const SRXT = { busy: false };
const srxTrackRun = async () => { if (SRXT.busy || !ST.srx) return; SRXT.busy = true; try { await srxTrack(); } catch (e) { log('仙人指路訊號追蹤失敗', e.message); } finally { SRXT.busy = false; } };
setTimeout(srxTrackRun, 2 * 60000); setInterval(srxTrackRun, 10 * 60000);   // 開機 2 分鐘後先跑一次，之後每 10 分鐘
const SRXR = { A: -1, B: -1, busy: false };
setInterval(async () => {                                // Config B：每根 3H 收盤後掃；Config A：每天收盤後掃
  if (!ST.srx || SRXR.busy) return;
  const t = Date.now() - 30000;
  if (srxCfgActive('B')) { const slot = Math.floor(t / (3 * SRX_H)); if (slot > SRXR.B) { SRXR.B = slot; SRXR.busy = true; try { ST.srx.scan.err = ''; await srxScan('B'); } catch (e) { ST.srx.scan.err = e.message; } finally { SRXR.busy = false; } } }
  if (!SRXR.busy && srxCfgActive('A')) { const slot = Math.floor(t / SRX_DAY); if (slot > SRXR.A) { SRXR.A = slot; SRXR.busy = true; try { ST.srx.scan.err = ''; await srxScan('A'); } catch (e) { ST.srx.scan.err = e.message; } finally { SRXR.busy = false; } } }
}, 60000);

/* ---------------- 📅 數據公布（經濟數據行事曆，來源：Forex Factory 公開 JSON） ----------------
   只看美國（USD）的高影響數據；公布前 30 分鐘、公布時各發一次 Discord，之後讀到實際值再補一次 */
const ECO = { list: [], at: 0, err: '', sent: {} };
const ECO_ZH = [
  [/core cpi/i, '核心 CPI（消費者物價）'], [/\bcpi\b/i, 'CPI（消費者物價指數）'], [/core pce/i, '核心 PCE 物價'], [/\bpce\b/i, 'PCE 物價'],
  [/core ppi/i, '核心 PPI（生產者物價）'], [/\bppi\b/i, 'PPI（生產者物價指數）'], [/non-farm|nonfarm/i, '非農就業人數'], [/unemployment rate/i, '失業率'],
  [/unemployment claims/i, '初領失業金人數'], [/average hourly earnings/i, '平均時薪'], [/federal funds rate/i, '聯準會利率決議'], [/fomc statement/i, 'FOMC 聲明'],
  [/fomc press conference/i, 'FOMC 記者會'], [/fomc meeting minutes/i, 'FOMC 會議紀要'], [/fed chair|powell/i, '聯準會主席談話'], [/advance gdp|prelim gdp|final gdp|\bgdp\b/i, 'GDP（國內生產毛額）'],
  [/retail sales/i, '零售銷售'], [/ism manufacturing/i, 'ISM 製造業指數'], [/ism services/i, 'ISM 服務業指數'], [/jolts/i, 'JOLTS 職缺'],
  [/consumer confidence/i, '消費者信心'], [/prelim uom|uom consumer sentiment/i, '密大消費者信心'], [/adp/i, 'ADP 就業人數'], [/durable goods/i, '耐久財訂單']
];
const ecoZh = t => { for (const [re, zh] of ECO_ZH) if (re.test(t)) return zh + (/(m\/m)/i.test(t) ? '（月增）' : /(y\/y)/i.test(t) ? '（年增）' : /(q\/q)/i.test(t) ? '（季增）' : ''); return t; };
/* 📅 資料源 faireconomy（ForexFactory 的行事曆）限制「5 分鐘最多 2 次」，超過會被封鎖一陣子 → 以前一次抓 2～4 個網址、伺服器一重啟又馬上抓，就會「讀取失敗」。
   現在：兩次請求之間至少隔 3 分鐘；本週平常 1 小時抓一次（公布前後 6 分鐘）、下週 6 小時抓一次；被擋就等 20 分鐘；抓到的存在硬碟，重啟不用重抓，抓失敗也照樣顯示上次的資料 */
const ECO_FILE = path.join(DATA_DIR, 'eco-cache.json'), ECO_GAP = 3 * 60000;
ECO.last = 0; ECO.wait = 0; ECO.wkAt = 0; ECO.nxAt = 0;
try { const c = JSON.parse(fs.readFileSync(ECO_FILE, 'utf8')); if (Array.isArray(c.list)) { ECO.list = c.list.filter(e => e.t > Date.now() - 8 * 24 * HOUR); ECO.at = c.at || 0; ECO.wkAt = c.wkAt || 0; ECO.nxAt = c.nxAt || 0; ECO.last = c.last || 0; ECO.wait = c.wait || 0; ECO.hasNext = !!c.hasNext; ECO.sent = c.sent || {}; } } catch (e) {}
const ecoSave = () => { try { fs.writeFileSync(ECO_FILE, JSON.stringify({ list: ECO.list, at: ECO.at, wkAt: ECO.wkAt, nxAt: ECO.nxAt, last: ECO.last, wait: ECO.wait, hasNext: ECO.hasNext, sent: ECO.sent })); } catch (e) {} };
async function ecoGet(url) {
  ECO.last = Date.now();
  try {
    const r = await fetch(url, { signal: AbortSignal.timeout(15000), headers: { 'User-Agent': 'Mozilla/5.0 (QEVRAX calendar)', Accept: 'application/json' } });
    const tx = await r.text();
    if (r.status === 429 || /request denied|exceeding|rate limit/i.test(tx.slice(0, 2000))) { ECO.wait = Date.now() + 20 * 60000; throw new Error('資料源暫時擋住（請求太頻繁），20 分鐘後自動再試'); }
    if (r.status === 404) return { miss: true };     // 下週的還沒出來
    if (!r.ok) throw new Error('HTTP ' + r.status);
    let j; try { j = JSON.parse(tx); } catch (e) { throw new Error('資料源回傳的不是 JSON'); }
    if (!Array.isArray(j)) throw new Error('資料格式不對');
    return { list: j };
  } catch (e) { ECO.err = e.name === 'TimeoutError' ? '資料源太久沒回應' : e.message; if (!(ECO.wait > Date.now())) ECO.wait = Date.now() + 10 * 60000; log('數據公布抓取失敗', ECO.err); return null; }
}
function ecoMerge(arr) {                               // 合併到現有清單（同一筆用新的；舊的保留 8 天）
  const m = new Map(ECO.list.filter(e => e.t > Date.now() - 8 * 24 * HOUR).map(e => [e.id, e]));
  for (const e of arr) {
    if (e.country !== 'USD' || (e.impact !== 'High' && e.impact !== 'Medium')) continue;   // 清單顯示高、中影響；Discord 只通知高影響
    const t = Date.parse(e.date); if (!Number.isFinite(t)) continue;
    const id = e.title + '|' + e.date;
    const old = m.get(id);                                // 資料源沒給實際值的話，保留之前從 BLS 抓到的
    m.set(id, { id, t, imp: e.impact === 'High' ? 'H' : 'M', title: e.title, zh: ecoZh(e.title), forecast: e.forecast || '', previous: e.previous || '', actual: e.actual || (old && old.actual) || '', src: e.actual ? '' : (old && old.src) || '' });
  }
  ECO.list = [...m.values()].sort((a, b) => a.t - b.t);
}
let ecoBusy = false;
async function ecoFetch() {                            // 每分鐘看一次「該不該抓」：一次最多抓一個網址
  const now = Date.now(); if (ecoBusy || now < ECO.wait || now - ECO.last < ECO_GAP) return;
  const base = process.env.ECO_URL || 'https://nfs.faireconomy.media/ff_calendar_thisweek.json';
  const near = ECO.list.some(e => e.imp === 'H' && e.t - now < 20 * 60000 && now - e.t < 60 * 60000 && !e.actual);   // 公布前後：等實際值
  const wkDue = now - ECO.wkAt > (near ? 6 : 60) * 60000 || !ECO.list.length || twDay(ECO.wkAt) !== twDay(now) && new Date(now + 8 * HOUR).getUTCDay() === 1;
  const nxDue = !wkDue && now - ECO.nxAt > 6 * HOUR;
  if (!wkDue && !nxDue) return;
  ecoBusy = true;
  try {
    const r = await ecoGet(wkDue ? base : base.replace('thisweek', 'nextweek'));
    if (!r) { ecoSave(); return; }
    if (wkDue) { ECO.wkAt = now; ECO.err = ''; ECO.wait = 0; } else { ECO.nxAt = now; ECO.hasNext = !r.miss; }
    if (r.list) ecoMerge(r.list); ECO.at = now; ecoSave();
  } finally { ecoBusy = false; }
}
/* 📊 數據公布結果（2026-12-15）：ForexFactory 的行事曆只有預測、前值，沒有實際值 →
   CPI、PPI、非農、失業率、平均時薪改從美國勞工統計局（BLS）公開 API 抓實際值（免金鑰，一天最多 25 次，這裡最多用 20 次）；
   同一個時間公布的數據合成一則通知：實際 vs 預測 → 對加密貨幣利多／利空，加上公布後 BTC 的實際反應；30 分鐘後再補一則 BTC 走勢 */
const BLS_S = { cpi: 'CUSR0000SA0', cpiY: 'CUUR0000SA0', ccpi: 'CUSR0000SA0L1E', ccpiY: 'CUUR0000SA0L1E', ppi: 'WPSFD4', ppiY: 'WPUFD4', cppi: 'WPSFD49104', cppiY: 'WPUFD49104', nfp: 'CES0000000001', ur: 'LNS14000000', ahe: 'CES0500000003' };
function ecoBlsKey(title) {                               // ForexFactory 的英文標題 → [BLS 序列, 算法]：m 月增、y 年增、d 比上月增減（千人）、v 數值本身
  const mm = /m\/m/i.test(title), yy = /y\/y/i.test(title), pick = (m, y) => mm ? [m, 'm'] : yy ? [y, 'y'] : null;
  if (/core cpi/i.test(title)) return pick('ccpi', 'ccpiY');
  if (/\bcpi\b/i.test(title)) return pick('cpi', 'cpiY');
  if (/core ppi/i.test(title)) return pick('cppi', 'cppiY');
  if (/\bppi\b/i.test(title)) return pick('ppi', 'ppiY');
  if (/non-?farm (employment change|payrolls)/i.test(title)) return ['nfp', 'd'];
  if (/^unemployment rate/i.test(title)) return ['ur', 'v'];
  if (/average hourly earnings/i.test(title)) return pick('ahe', 'ahe');
  return null;
}
function ecoBlsVal(key, how, data, rel) {                // data＝BLS 回傳的那個序列（新的在前）；rel＝公布時間 → 應該是公布月份的上一個月的資料
  const p = Object.fromEntries(new Intl.DateTimeFormat('en-US', { timeZone: 'America/New_York', year: 'numeric', month: 'numeric' }).formatToParts(new Date(rel)).map(x => [x.type, +x.value || x.value]));
  let y = +p.year, m = +p.month - 1; if (m < 1) { m = 12; y--; }
  const get = (yy, mm) => { if (mm < 1) { mm += 12; yy--; } const d = data.find(x => +x.year === yy && x.period === 'M' + String(mm).padStart(2, '0')); return d ? +d.value : NaN; };
  const v = get(y, m); if (!Number.isFinite(v)) return '';   // 還沒公布
  if (how === 'v') return v.toFixed(1) + '%';
  const pv = how === 'y' ? get(y - 1, m) : get(y, m - 1); if (!Number.isFinite(pv) || !pv) return '';
  if (how === 'd') return Math.round(v - pv) + 'K';
  return ((v / pv - 1) * 100).toFixed(1) + '%';
}
async function ecoBlsFetch(G) {                           // G＝同一個時間公布的高影響數據
  const day = twDay(Date.now()); if (ECO.blsDay !== day) { ECO.blsDay = day; ECO.blsN = 0; }
  if (ECO.blsN >= 20) return; ECO.blsN++;
  const need = G.map(e => [e, ecoBlsKey(e.title)]).filter(x => x[1] && !x[0].actual), ids = [...new Set(need.map(x => BLS_S[x[1][0]]))]; if (!ids.length) return;
  try {
    const r = await fetch('https://api.bls.gov/publicAPI/v1/timeseries/data/', { method: 'POST', signal: AbortSignal.timeout(15000), headers: { 'Content-Type': 'application/json', 'User-Agent': 'Mozilla/5.0' }, body: JSON.stringify({ seriesid: ids }) });
    const j = await r.json(); if (j.status !== 'REQUEST_SUCCEEDED') throw new Error((j.message || []).join(' ') || j.status || 'BLS 回傳失敗');
    const S = new Map((j.Results && j.Results.series || []).map(s => [s.seriesID, s.data || []]));
    for (const [e, [k, how]] of need) { const v = ecoBlsVal(k, how, S.get(BLS_S[k]) || [], e.t); if (v) { e.actual = v; e.src = 'BLS'; } }
    ecoSave();
  } catch (e) { ECO.err = 'BLS：' + e.message; log('BLS 實際值抓取失敗', e.message); }
}
const ecoNum = s => { const m = String(s || '').replace(/,/g, '').match(/(-?\d+(?:\.\d+)?)\s*([KMB%])?/i); if (!m) return NaN; let v = +m[1]; const u = (m[2] || '').toUpperCase(); return u === 'M' ? v * 1000 : u === 'B' ? v * 1e6 : v; };
// 實際比預測「高」時對加密貨幣的方向：失業率、初領失業金高＝經濟轉弱→降息機會大→利多(+1)；通膨、就業、薪資、景氣數據高＝偏熱→降息機會小→利空(-1)
const ecoDir = t => /unemployment rate|unemployment claims|jobless/i.test(t) ? 1 : /cpi|ppi|pce|price index|non-?farm|hourly earnings|adp|employment|jolts|retail sales|ism|gdp|durable|confidence|sentiment|federal funds/i.test(t) ? -1 : 0;
function ecoJudge(e) {                                    // → { s: +1 利多／-1 利空／0 中性, txt }
  const a = ecoNum(e.actual), f = ecoNum(e.forecast), d = ecoDir(e.title);
  if (!e.actual) return { s: 0, txt: '實際值還抓不到（資料源沒有這一項）', na: 1 };
  if (!Number.isFinite(a) || !Number.isFinite(f)) return { s: 0, txt: '沒有預測值可以比較' };
  if (Math.abs(a - f) < 1e-9) return { s: 0, txt: '符合預期 ⚪ 中性' };
  const s = Math.sign(a - f) * d, hi = a > f ? '高於預期' : '低於預期';
  return { s, txt: `${hi} ${s > 0 ? '🟢 利多' : s < 0 ? '🔴 利空' : '⚪ 影響不明確'}` };
}
async function ecoBtcPx(t) {                              // 公布那一分鐘的 BTC 開盤價、現在價格
  const [k, p] = await Promise.all([getJSON(`${BF}/fapi/v1/klines?symbol=BTCUSDT&interval=1m&startTime=${Math.floor(t / 60000) * 60000}&limit=1`).catch(() => null), getJSON(`${BF}/fapi/v1/ticker/price?symbol=BTCUSDT`).catch(() => null)]);
  return { at: k && k[0] ? +k[0][1] : 0, now: p ? +p.price : 0 };
}
const ecoBtcF = (b, lab) => b.at > 0 && b.now > 0 ? xF(`₿ ${lab}`, `**${b.now.toLocaleString('en-US', { maximumFractionDigits: 0 })}**（${b.now >= b.at ? '+' : ''}${((b.now / b.at - 1) * 100).toFixed(2)}%）\n公布時 ${b.at.toLocaleString('en-US', { maximumFractionDigits: 0 })}`, false) : null;
async function ecoResult(t, G) {                          // 📦 結果卡片：顏色＝整體利多（綠）／利空（紅）／中性（灰）
  const J = G.map(e => [e, ecoJudge(e)]), sum = J.reduce((a, [, j]) => a + j.s, 0), any = J.some(([, j]) => !j.na);
  const [col, all] = !any ? [0x94a3b8, '⚪ **抓不到實際值**，看下面 BTC 的實際反應'] : sum < 0 ? [0xef4444, '🔴 **整體偏利空**\n比預期「熱」→ 降息機會變小']
    : sum > 0 ? [0x22c55e, '🟢 **整體偏利多**\n比預期「冷」→ 降息機會變大'] : [0x94a3b8, '⚪ **整體中性**\n符合預期，或好壞互相抵消'];
  const fs = J.map(([e, j]) => xF(`🇺🇸 ${e.zh || e.title}`, `${e.actual ? `實際 **${e.actual}**` : '實際 —'}${ecoFv(e) ? '　' + ecoFv(e) : ''}\n→ ${j.txt}`, false));
  const b = await ecoBtcPx(t);
  dcAll(ecoEmb(`📊 數據公布結果・${tw(t).slice(-11)}`, col, all, [...fs, ecoBtcF(b, `公布後 ${Math.max(1, Math.round((Date.now() - t) / 60000))} 分鐘 BTC`)], '依「實際 vs 預測」的一般解讀，行情以市場實際反應為準'), N => N.enabled);
}
function ecoTick() {
  const now = Date.now(), fv = e => `${e.forecast ? `預測 ${e.forecast}` : ''}${e.forecast && e.previous ? '・' : ''}${e.previous ? `前值 ${e.previous}` : ''}`;
  const groups = new Map(), pre = new Map();
  for (const e of ECO.list) {
    if (e.imp !== 'H') continue;
    const k = e.id;
    if (e.t - now <= 30 * 60000 && e.t > now && !ECO.sent[k + 'pre']) { ECO.sent[k + 'pre'] = 1; (pre.get(e.t) || pre.set(e.t, []).get(e.t)).push(e); }
    if (now >= e.t && now - e.t < 6 * HOUR) (groups.get(e.t) || groups.set(e.t, []).get(e.t)).push(e);
  }
  for (const [t, L] of pre) dcAll(ecoEmb(`⏰ 數據即將公布・${tw(t).slice(-11)}`, 0xf59e0b, `**${Math.max(1, Math.round((t - now) / 60000))} 分鐘後**公布，高影響數據，前後波動可能很大`, L.map(e => xF(`🇺🇸 ${e.zh || e.title}`, ecoFv(e) || '沒有預測值', false)), '公布後會再發結果：實際值、利多／利空、BTC 反應'), N => N.enabled);   // 同一個時間的合成一張卡
  for (const [t, G] of groups) {                         // 同一個時間公布的合成一則
    const R = 'G' + t, age = now - t;
    if (!ECO.sent[R + 'res']) {
      const blsWait = G.some(e => !e.actual && ecoBlsKey(e.title));
      if (blsWait && age >= 20000 && age < 40 * 60000 && now - (ECO.blsAt || 0) >= 90000) { ECO.blsAt = now; ecoBlsFetch(G).catch(() => {}); }   // 公布後 20 秒開始，每 90 秒抓一次 BLS
      if ((G.every(e => e.actual) || age >= 30 * 60000) && age < 3 * HOUR) { ECO.sent[R + 'res'] = now; ecoSave(); ecoResult(t, G).catch(e => log('數據結果通知失敗', e.message)); }
    } else if (!ECO.sent[R + 'btc'] && age >= 30 * 60000 && age < 3 * HOUR && ECO.sent[R + 'res'] - t < 25 * 60000) {   // 結果很早就發了：30 分鐘後再補 BTC 走勢
      ECO.sent[R + 'btc'] = 1; ecoSave();
      ecoBtcPx(t).then(b => { const f = ecoBtcF(b, '公布 30 分鐘後 BTC'); if (f) dcAll(ecoEmb('📈 數據公布後的走勢', b.now >= b.at ? 0x22c55e : 0xef4444, G.map(e => e.zh || e.title).join('、'), [f], `${tw(t).slice(-11)} 公布`), N => N.enabled); }).catch(() => {});
    }
  }
}
// 每 30 分鐘抓一次（公布時間前後改成每 5 分鐘，才拿得到實際值）；每 30 秒檢查要不要發通知
setTimeout(ecoFetch, 4000);                          // 重啟時：硬碟有 1 小時內的資料就不會重抓（ecoFetch 自己判斷）
setInterval(ecoFetch, 60000);
setInterval(ecoTick, 30000);

/* ---------------- 📈 BTC 急漲急跌統計：抓過去 N 天的 BTC 1 分鐘 K 線，算「W 分鐘內漲跌超過 X%」多久發生一次 ----------------
   一頁一頁抓、只留數字（13 萬根也只佔幾 MB）；同一波行情觸發後 30 分鐘內不重複算 */
const BSTAT = { busy: false, msg: '', at: 0, v: null };
async function btcStat(days = 90) {
  if (BSTAT.busy) return; BSTAT.busy = true; BSTAT.msg = '開始抓 BTC 1 分鐘 K 線…';
  try {
    const M = 60000, end = Math.floor(Date.now() / M) * M, from = end - days * 24 * HOUR, N = Math.ceil((end - from) / M);
    const T = new Float64Array(N), H = new Float64Array(N), L = new Float64Array(N), C = new Float64Array(N); let n = 0;
    for (let f = from, pg = 0; f < end; f += 1000 * M, pg++) {
      const rows = await getJSON(`${BF}/fapi/v1/klines?symbol=BTCUSDT&interval=1m&startTime=${f}&limit=1000`);
      for (const r of rows) { const t = +r[0]; if (t >= end || (n && t <= T[n - 1])) continue; T[n] = t; H[n] = +r[2]; L[n] = +r[3]; C[n] = +r[4]; n++; }
      BSTAT.msg = `抓 K 線中…${Math.min(100, Math.round((pg + 1) * 1000 / N * 100))}%`;
    }
    if (n < 1000) throw new Error('抓到的 K 線太少');
    BSTAT.msg = '計算中…';
    const span = (T[n - 1] - T[0]) / (7 * 24 * HOUR), COOL = 30;   // 幾週、觸發後冷卻幾分鐘
    const scan = (W, thr, dir) => {                     // dir 1＝急漲（現在的高點比 W 分鐘內最低點高 thr%）；-1＝急跌
      const ev = [];
      for (let i = W; i < n; i++) {
        let ext = dir > 0 ? Infinity : 0;
        for (let k = i - W + 1; k <= i; k++) ext = dir > 0 ? Math.min(ext, L[k]) : Math.max(ext, H[k]);
        const mv = dir > 0 ? H[i] / ext - 1 : 1 - L[i] / ext;
        if (mv * 100 >= thr) { ev.push(i); i += COOL; }
      }
      return ev;
    };
    const Ws = [3, 5, 10, 15], Ts = [0.5, 0.75, 1, 1.5, 2], grid = [];
    for (const W of Ws) for (const thr of Ts) {
      const up = scan(W, thr, 1), dn = scan(W, thr, -1);
      grid.push({ W, thr, up: up.length, dn: dn.length, upW: Math.round(up.length / span * 10) / 10, dnW: Math.round(dn.length / span * 10) / 10 });
    }
    // 以「5 分鐘 1%」為例：觸發後 30、60 分鐘是繼續往同方向，還是拉回來（用觸發那根 K 棒的收盤價當作「我們出手的價格」）
    const after = (dir) => scan(5, 1, dir).map(i => {
      const p0 = C[i], at = (m) => (i + m < n ? (C[i + m] / p0 - 1) * 100 * dir : null);
      let more = 0, back = 0; for (let k = i + 1; k <= Math.min(n - 1, i + 60); k++) { more = Math.max(more, ((dir > 0 ? H[k] : L[k]) / p0 - 1) * 100 * dir); back = Math.min(back, ((dir > 0 ? L[k] : H[k]) / p0 - 1) * 100 * dir); }
      return { t: T[i], px: p0, a30: at(30), a60: at(60), more: Math.round(more * 100) / 100, back: Math.round(back * 100) / 100 };
    });
    const sum = list => { const d = list.filter(x => x.a30 !== null); return { n: list.length, cont30: d.filter(x => x.a30 > 0).length, rev30: d.filter(x => x.a30 <= 0).length, avg30: d.length ? Math.round(d.reduce((a, x) => a + x.a30, 0) / d.length * 100) / 100 : null, avgMore: list.length ? Math.round(list.reduce((a, x) => a + x.more, 0) / list.length * 100) / 100 : null }; };
    const up = after(1), dn = after(-1);
    BSTAT.v = { at: Date.now(), from: T[0], to: T[n - 1], bars: n, weeks: Math.round(span * 10) / 10, cool: COOL, grid, up: { ...sum(up), list: up.slice(-15).reverse() }, dn: { ...sum(dn), list: dn.slice(-15).reverse() } };
    BSTAT.at = Date.now(); BSTAT.msg = ''; ST.bstat = BSTAT.v; dirty = true;
    log('BTC 急漲急跌統計完成', n, '根 K 線');
  } catch (e) { BSTAT.msg = '統計失敗：' + e.message; log('BTC 急漲急跌統計失敗', e.message); }
  BSTAT.busy = false;
}

/* ---------------- 🩺 伺服器健康：出問題就傳 Discord，每天早上回報一次 ---------------- */
const BOOT = Date.now(), HL = { scanBad: 0, bx: {} };
function healthTick() {
  const now = Date.now(), OX = ctx(ownerUid());
  // 掃描超過 10 分鐘沒成功（幣安連不到、程式卡住）→ 告訴擁有者；一小時最多一次，恢復時也說一聲
  const age = now - (SCAN.okAt || BOOT);
  if (SP_ONLY) {}                                     // 🗡 特級專用版沒有 CVD 掃描，不用檢查
  else if (age > 10 * 60000) { if (now - HL.scanBad > HOUR) { HL.scanBad = now; dcX(OX, `🩺 **掃描已經 ${Math.round(age / 60000)} 分鐘沒成功**${SCAN.err ? `：${mdEsc(SCAN.err)}` : ''}\n新訊號會停住，已開的單照常管理。持續沒恢復請在 SSH 打 \`journalctl -u quant -n 50\` 看原因`); } }
  else if (HL.scanBad) { HL.scanBad = 0; dcX(OX, '🩺 **掃描恢復正常**'); }
  // 每個帳號：Bitunix 連續 5 分鐘讀不到 → 告訴那個帳號（讀不到就沒辦法管理持倉）
  for (const X of allX()) {
    if (!hasKey(X)) continue;
    const bad = X.BX.err && now - (X.BX.at || BOOT) > 5 * 60000, H = HL.bx[X.uid] || (HL.bx[X.uid] = { at: 0 });
    if (bad) { if (now - H.at > HOUR) { H.at = now; dcX(X, `🩺 **讀不到你的 Bitunix 帳戶已經 ${Math.round((now - (X.BX.at || BOOT)) / 60000)} 分鐘**：${mdEsc(X.BX.err)}\n這段時間伺服器沒辦法幫你管理持倉（鎖利、到期）。常見原因：API 金鑰被刪、IP 白名單不對、Bitunix 維護`); } }
    else if (H.at) { H.at = 0; dcX(X, '🩺 **Bitunix 帳戶恢復連線**'); }
  }
  // 每天早上 9 點（台北）跟擁有者回報一次：沒收到這則，就代表伺服器可能掛了
  const tp = new Date(now + TZ), day = tp.toISOString().slice(0, 10);
  if (tp.getUTCHours() >= 9 && ST.hb !== day) {
    ST.hb = day; dirty = true;
    const XS = allX(), on = XS.filter(X => X.A.lt.on).length, open = XS.reduce((a, X) => a + ltOpenTrades(X).length, 0), mem = process.memoryUsage().rss / 1048576;
    dcX(OX, `🩺 **伺服器正常**（每天早上 9 點回報）\n版本 ${VER}・已連續運作 ${durTxt(now - BOOT)}・記憶體 ${mem.toFixed(0)}MB\n帳號 ${ST.users.length} 個（自動交易運作中 ${on} 個）・自動單持倉 ${open} 筆・最後成功掃描 ${tw(SCAN.okAt || BOOT)}\n-# 哪天早上沒收到這則，請檢查伺服器`);
  }
}
setInterval(healthTick, 60000);

/* ---------------- 💰 AWS 帳單提醒（傳到 Discord） ----------------
   伺服器沒有 AWS 帳號權限，讀不到真正的帳單，所以是用「主機建立日」推算：
   Lightsail $5 方案從建立起大約 90 天免費 → 結束前 7 天、前 1 天、結束當天各提醒一次；之後每月 1 號提醒一次。 */
const DEF_AWS = { on: true, created: 0, auto: true, price: 5, sent: {} };
ST.aws = { ...DEF_AWS, ...(ST.aws || {}) };
const AWS_FREE_DAYS = 90, DAY = 24 * HOUR;
function awsDetect() {                                  // 主機第一次開機時 cloud-init 會建立這個資料夾，它的建立時間≈主機建立日
  for (const p of ['/var/lib/cloud/instance', '/etc/machine-id']) {
    try { const t = fs.statSync(p).birthtimeMs; if (t > Date.UTC(2024, 0, 1) && t <= Date.now()) return Math.round(t); } catch (e) {}
  }
  return 0;
}
if (ST.aws.auto) { const t = awsDetect(); if (t && t !== ST.aws.created) { ST.aws.created = t; dirty = true; } }
const twDate = t => { const d = new Date(t + TZ); return `${d.getUTCFullYear()}/${p2(d.getUTCMonth() + 1)}/${p2(d.getUTCDate())}`; };
function awsPlan(now = Date.now()) {                   // 列出所有提醒時間點（台北時間早上 10 點送）
  const A = ST.aws, ev = [], at10 = t => { const d = new Date(t + TZ); return Date.UTC(d.getUTCFullYear(), d.getUTCMonth(), d.getUTCDate(), 10) - TZ; };
  const end = A.created ? A.created + AWS_FREE_DAYS * DAY : 0;
  if (end) {
    ev.push({ k: 'free-7', at: at10(end - 7 * DAY), win: 6 * DAY, msg: `💰 **AWS 帳單提醒**｜Lightsail 免費期剩 **${Math.max(1, Math.ceil((end - now) / DAY))} 天**\n預計 **${twDate(end)}** 結束，之後每月約 **$${A.price} 美元**（雪梨主機＋固定 IP）。\n還要繼續跑就不用做任何事；不用了請到 Lightsail 把**主機和固定 IP 都刪掉**（只刪主機，固定 IP 還是會收錢）。` });
    ev.push({ k: 'free-1', at: at10(end - DAY), win: DAY - HOUR, msg: `💰 **AWS 帳單提醒**｜Lightsail 免費期**明天**（${twDate(end)}）結束\n之後每月約 **$${A.price} 美元**。不用了請今天把主機和固定 IP 都刪掉。` });
    ev.push({ k: 'free-0', at: Math.max(end, at10(end)), win: 3 * DAY, msg: `💰 **AWS 帳單提醒**｜Lightsail 免費期已結束，從今天開始計費（每月約 **$${A.price} 美元**）\n之後每月 1 號會提醒一次。實際金額請以 AWS Billing 為準。` });
  }
  const d = new Date(now + TZ), m1 = Date.UTC(d.getUTCFullYear(), d.getUTCMonth(), 1, 10) - TZ;
  if (!end || m1 >= end + DAY) ev.push({ k: 'm-' + twDate(m1).slice(0, 7), at: m1, win: 3 * DAY, msg: `💰 **AWS 帳單提醒**｜${d.getUTCMonth() + 1} 月\nLightsail 雪梨主機這個月約 **$${A.price} 美元**（流量超過方案額度才會多收）。\n建議到 AWS Billing 看一下上個月的帳單；不用了請把**主機和固定 IP 都刪掉**。` });
  return { end, ev };
}
function awsTick() {
  const A = ST.aws, OX = ctx(ownerUid()), ON = OX.A.notify; if (!A.on || !ON.enabled || !ON.webhook) return;   // 帳單只跟擁有者有關
  const now = Date.now(), { ev } = awsPlan(now);
  if (!A.sent.hello) {
    A.sent.hello = now; dirty = true;
    const { end, next } = awsNext();
    dcX(OX, `💰 **AWS 帳單提醒已開啟**\n${end ? `Lightsail 免費期預計到 **${twDate(end)}**（主機建立日 ${twDate(A.created)} ＋ 90 天）` : '還不知道主機建立日，請到網站「☁ 雲端伺服器」填寫'}\n${next ? `下一次提醒：${tw(next)}（台北）` : ''}\n-# 伺服器讀不到真正的帳單，日期是推算的；實際金額以 AWS Billing 為準`);
  }
  for (const e of ev) {
    if (A.sent[e.k] || now < e.at) continue;
    A.sent[e.k] = now; dirty = true;                     // 錯過太久（例如伺服器當時沒開）就不補發舊的
    if (now - e.at <= e.win) dcX(OX, e.msg);
  }
}
function awsNext() {                                    // 給網頁顯示「下一次提醒」
  const now = Date.now(), { end, ev } = awsPlan(now), A = ST.aws;
  const nx = ev.filter(e => !A.sent[e.k] && e.at > now).map(e => e.at);
  const d = new Date(now + TZ), m2 = Date.UTC(d.getUTCFullYear(), d.getUTCMonth() + 1, 1, 10) - TZ;
  if (!end || m2 >= end + DAY) nx.push(m2);
  return { end, next: nx.length ? Math.min(...nx) : 0 };
}
let AWS_T = setTimeout(awsTick, 60000);
setInterval(awsTick, 10 * 60000);

/* ---------------- 匯入（網頁的「匯出紀錄」檔） ---------------- */
function importData(data) {
  const inCards = Array.isArray(data.quantCards) ? data.quantCards : [];
  const inBT = data.quantBT && Array.isArray(data.quantBT.trades) ? data.quantBT : { trades: [] };
  const cm = new Map(ST.cards.map(c => [c.id, c]));
  inCards.forEach(c => { if (!c || !c.id) return; const o = cm.get(c.id); if (!o || (c.t || 0) > (o.t || 0) || ((c.trk && c.trk.end) || 0) > ((o.trk && o.trk.end) || 0)) cm.set(c.id, c); });
  ST.cards = [...cm.values()].sort((a, b) => (b.t || 0) - (a.t || 0)).slice(0, 300);
  const bm = new Map(ST.bt.trades.map(t => [t.id, t]));
  inBT.trades.forEach(t => { if (!t || !t.id) return; const o = bm.get(t.id); if (!o || (t.end || 0) > (o.end || 0)) bm.set(t.id, t); });
  ST.bt = { at: Math.max(ST.bt.at || 0, inBT.at || 0), coins: Math.max(ST.bt.coins || 0, inBT.coins || 0), trades: [...bm.values()].sort((a, b) => b.et - a.et).slice(0, 4000) };
  touchCards(); touchBT();
  return { cards: ST.cards.length, trades: ST.bt.trades.length };
}

/* ---------------- HTTP API ---------------- */
function send(res, code, obj) {
  const body = JSON.stringify(obj);
  res.writeHead(code, {
    'Content-Type': 'application/json; charset=utf-8', 'Cache-Control': 'no-store',
    'Access-Control-Allow-Origin': '*', 'Access-Control-Allow-Headers': 'Content-Type, X-Key, Authorization, X-Guest', 'Access-Control-Allow-Methods': 'GET, POST, OPTIONS'
  });
  res.end(body);
}
/* 🧠 歷史單 AI 白話總結：把「已經在前端算好」的統計數據丟給 Claude，用白話講哪裡該注意。金鑰只在伺服器（.env 的 ANTHROPIC_API_KEY），不會進到瀏覽器 */
async function aiSummary(stats) {
  if (!AI_KEY) throw new Error('伺服器還沒設定 AI 金鑰：請在 /opt/quant/.env 加一行 ANTHROPIC_API_KEY=你的金鑰，再重啟 quant');
  const prompt = `你是一位專業的量化交易教練，用繁體中文、口語白話、直接講重點。下面是使用者「特級自動交易」的歷史單統計（已經算好，數字都是真的，不要改也不要自己編造沒有的數字）。請用條列回答：
1. 整體表現一句話評語。
2. 最該注意的 2～3 個「容易止損的地方」（哪個幣／方向／時段／型態），每個說明該怎麼調整（少做、換時段、改型態等）。
3. 表現最好、可以多做的地方。
4. 最後一句提醒：筆數少的結論只能參考。
不要給免責聲明以外的廢話。

=== 統計數據 ===
${stats}`;
  const ac = new AbortController(), to = setTimeout(() => ac.abort(), 30000);
  try {
    const r = await fetch('https://api.anthropic.com/v1/messages', {
      method: 'POST', signal: ac.signal,
      headers: { 'content-type': 'application/json', 'x-api-key': AI_KEY, 'anthropic-version': '2023-06-01' },
      body: JSON.stringify({ model: AI_MODEL, max_tokens: 1200, messages: [{ role: 'user', content: prompt }] })
    });
    const j = await r.json().catch(() => null);
    if (!r.ok || !j) throw new Error(`AI 服務回應失敗（${r.status}）` + (j && j.error ? '：' + j.error.message : '，請確認 .env 的 ANTHROPIC_API_KEY 和 ANTHROPIC_MODEL 正確'));
    return (j.content || []).map(c => c.text || '').join('').trim() || '（AI 沒有回傳內容）';
  } catch (e) { throw new Error(e.name === 'AbortError' ? 'AI 服務逾時（30 秒），請稍後再試' : e.message); }
  finally { clearTimeout(to); }
}
/* ---------------- 登入：Bitunix UID ＋ 密碼 ---------------- */
// 密碼用 scrypt 加鹽雜湊後才存；登入憑證只存雜湊；同一個 IP 連續輸錯 5 次鎖 15 分鐘
const SESSION_DAYS = 30;
const hashPw = (pw, salt = crypto.randomBytes(16).toString('hex')) => ({ salt, hash: crypto.scryptSync(pw, salt, 64).toString('hex') });
const pwOk = (u, pw) => { const h = crypto.scryptSync(pw, u.salt, 64); const a = Buffer.from(u.hash, 'hex'); return a.length === h.length && crypto.timingSafeEqual(a, h); };
const tokHash = t => crypto.createHash('sha256').update(t).digest('hex');
const FAILS = new Map();
const ipOf = req => String(req.headers['x-forwarded-for'] || req.socket.remoteAddress || '').split(',')[0].trim();
/* ---------------- 📱 iPhone 主畫面小工具（Scriptable）：用「小工具金鑰」只能讀，不能下單、看不到 API 和設定 ---------------- */
function widgetData(usr) {
  const X = ctx(usr.uid), C = X.A.lt || {}, TR = X.A.ltTrades || [], now = Date.now();
  const day = new Date(now + TZ).toISOString().slice(0, 10), d0 = Date.parse(day + 'T00:00:00Z') - TZ;   // 台北時間今天 00:00
  const botIds = new Set(TR.filter(t => t.status === 'open' && t.positionId).map(t => t.positionId));
  const pos = (X.BX.pos || []).map(p => {
    const im = p.entry > 0 && p.qty > 0 && p.lev > 0 ? p.entry * p.qty / p.lev : (p.margin || 0), up = p.upnl || 0;   // 收益率跟 Bitunix 一樣：未實現損益 ÷ 起始保證金
    return { s: p.sym.replace(/USDT$/, ''), d: p.dir, lev: p.lev, e: p.entry, px: PX.map[p.sym] || 0, u: +up.toFixed(2), r: im > 0 ? +(up / im * 100).toFixed(2) : 0, bot: botIds.has(p.id) };
  }).sort((a, b) => Math.abs(b.u) - Math.abs(a.u));
  let today = 0;                                       // 今日損益：自動單今天平掉的＋持有中的浮動，手動單今天平掉的＋持有中的浮動
  for (const t of TR) { for (const c of t.closes || []) if (c.t >= d0) today += c.pnl || 0; if (t.status === 'open') today += t.upnl || 0; }
  for (const m of (X.A.man && X.A.man.list) || []) if (m.at >= d0) today += m.pnl || 0;
  for (const q of X.BX.pos || []) if (!botIds.has(q.id)) today += q.upnl || 0;
  const eq = bxEquity(X) || 0, base0 = eq - today;
  let w = 0, l = 0, be = 0;                            // 累積勝率：跟網站「成功率」同一套（保本出場 0%～−10% 不算勝也不算敗）
  for (const t of TR) {
    if (t.status === 'open' || !inStat(t, C.startAt || 0)) continue;
    const q0 = t.qty0 || t.qty, im0 = t.entry > 0 && q0 > 0 && t.lev > 0 ? t.entry * q0 / t.lev : (t.m0 || C.margin || 0.3), roe = (t.realized || 0) / im0 * 100;
    if (roe > 0) w++; else if (roe >= -10 && (t.pLk > 0 || t.reason === 'lock')) be++; else l++;
  }
  const sp = SP_ONLY || (C.spBudget > 0 && toolOkUid(X.uid)), E = sp ? ltSpEq(X) : ltBotEq(X);   // 累積報酬：特級（或一般）交易目前的資金 ÷ 投入資金
  const base = sp ? (C.spBudget || 0) - (C.spWd || 0) : (C.budget > 0 ? C.budget : C.startCap || 0) - (C.wd || 0);
  return { at: now, uid: usr.uid, eq: +eq.toFixed(2), err: X.BX.err ? 'Bitunix 讀取失敗' : '', pos,
    today: { u: +today.toFixed(2), pct: base0 > 0 ? +(today / base0 * 100).toFixed(2) : 0 },
    wr: { w, l, be, pct: w + l ? +(w / (w + l) * 100).toFixed(1) : null },
    ret: { label: sp ? '特級累積報酬' : '累積報酬', u: +(E.eq - base).toFixed(2), pct: base > 0 ? +((E.eq - base) / base * 100).toFixed(2) : null } };
}
/* ---------------- 🙂 Face ID／指紋登入（通行密鑰 WebAuthn）：臉和指紋不會離開手機，伺服器只驗證手機簽的名 ----------------
   通行密鑰綁定網站的網域（例如 xxx.github.io）：更新網站或伺服器都不影響；換網域才要重新設定 */
const PKC = new Map();                                   // 一次性的挑戰碼：5 分鐘內有效，用一次就作廢
const b64u = b => Buffer.from(b).toString('base64url'), unb64u = v => Buffer.from(String(v || ''), 'base64url');
const sha256 = b => crypto.createHash('sha256').update(b).digest();
function pkOrigin(req) {                                 // 網頁的來源：要 https（本機測試的 localhost 例外），網域就是通行密鑰綁定的對象
  try { const x = new URL(String(req.headers.origin || '')); if (x.protocol === 'https:' || x.hostname === 'localhost') return { origin: x.origin, rp: x.hostname }; } catch (e) {}
  return null;
}
function pkChallenge(kind, uid, rp) {
  const now = Date.now(); for (const [k, v] of PKC) if (v.exp < now) PKC.delete(k);
  if (PKC.size > 5000) PKC.delete(PKC.keys().next().value);
  const id = crypto.randomBytes(12).toString('hex'), ch = b64u(crypto.randomBytes(32));
  PKC.set(id, { kind, uid, rp, ch, exp: now + 5 * 60000 }); return { id, ch };
}
function pkCheck(P, O, kind, cdj, ad, rp) {             // 共用檢查：挑戰碼、網頁來源、網域、使用者真的有驗證（Face ID／指紋／密碼鎖）
  if (!P || P.exp < Date.now() || P.kind !== kind) throw new Error('驗證逾時，請再按一次');
  if (!O || O.rp !== P.rp || O.rp !== rp) throw new Error('網址不對，請從原本的網站登入');
  let c; try { c = JSON.parse(cdj.toString('utf8')); } catch (e) { throw new Error('驗證資料格式不對'); }
  if (c.type !== (kind === 'reg' ? 'webauthn.create' : 'webauthn.get') || c.challenge !== P.ch || c.origin !== O.origin) throw new Error('驗證資料對不上，請再試一次');
  if (ad.length < 37 || !ad.subarray(0, 32).equals(sha256(rp))) throw new Error('網域對不上');
  if (!(ad[32] & 1) || !(ad[32] & 4)) throw new Error('裝置沒有完成 Face ID／指紋驗證');
  return { cnt: ad.readUInt32BE(33) };
}
function pkDev(ua) {                                     // 裝置名稱（給「已啟用的裝置」清單看）
  ua = String(ua || '');
  const d = /iPhone/.test(ua) ? 'iPhone' : /iPad/.test(ua) ? 'iPad' : /Android/.test(ua) ? 'Android' : /Macintosh|Mac OS X/.test(ua) ? 'Mac' : /Windows/.test(ua) ? 'Windows' : /Linux/.test(ua) ? 'Linux' : '裝置';
  const b = /EdgA?\//.test(ua) ? 'Edge' : /CriOS|Chrome\//.test(ua) ? 'Chrome' : /FxiOS|Firefox\//.test(ua) ? 'Firefox' : /Safari\//.test(ua) ? 'Safari' : '';
  return b ? `${d}・${b}` : d;
}
const pkOut = u => (u.pk || []).map(k => ({ id: k.id, nm: k.nm, at: k.at, last: k.last || 0 }));
/* ---------------- 💬 小Q 客服：常見問題（擁有者可以改）＋ 問題與反饋（用戶 ↔ 擁有者對話）----------------
   沒登入的人＝「訪客」：瀏覽器存一把訪客金鑰（伺服器只存它的雜湊），回到同一個瀏覽器就看得到回覆；想收通知就留信箱
   截圖：瀏覽器先壓縮成 JPEG，存在 DATA_DIR/cs/；問題結案 90 天後連圖一起刪 */
const CS_DIR = path.join(DATA_DIR, 'cs'); try { fs.mkdirSync(CS_DIR, { recursive: true }); } catch (e) {}
const CS_FAQ0 = [
  ['🔑 API 設定', 'api,金鑰,key,secret,ip,白名單,權限,api設定,綁定交易所,bitunix', '到「☰ 選單 → 設定 → Bitunix API」貼上 API Key 和 Secret，按「儲存並測試」。\n・權限只要勾「交易」，不要開提現\n・IP 白名單填設定頁上顯示的伺服器 IP\n・換金鑰時特級交易會自動暫停，確認沒問題再按開始', 'set'],
  ['💰 投入資金／收回', '投入資金,收回,加碼,減碼,資金,本金,提領,拿回,出金', '「☰ 選單 → 設定 → 💰 資金與交易設定」：\n・投入資金改多＝加碼、改少＝收回差額（例如 500U 改成 200U＝收回 300U），之前的盈虧照算\n・要全部拿回：按「💸 收回全部資金」，特級交易會暫停；之後重新填投入資金就從那個金額重新開始', 'set'],
  ['🛡 套保是什麼', '套保,保本,移動止損,鎖利,止損移動,breakeven', '價格往有利方向走 1%，止損移到進場價（保本）；之後每多走 1%，止損再往前 1%。\n・100 倍時價格 +1%＝報酬 +100%\n・保本出場會被手續費吃掉一點，通常是小虧\n・交易所不給改止損時，伺服器會自己盯價格出場', ''],
  ['⏭ 為什麼沒下單', '沒下單,沒有下單,不下單,跳過,沒開單,沒進場,略過,沒有開', '最常見的原因：\n1. 美國重要數據前後 4 小時停單\n2. 同一個幣已經有同方向的單\n3. 可用餘額不足\n4. 每筆保證金比投入資金還大\n每一筆沒下單的原因都會發到你的 Discord，也記在網站的特級咒具紀錄。', ''],
  ...(SP_ONLY ? [['🎟 註冊／邀請碼', '註冊,邀請碼,開帳號,申請帳號,怎麼加入,加入,免費,繳費,付款,方案,開通,審核', '登入畫面按「🎟 免費註冊（用邀請碼）」，填 UID、密碼、信箱和手機，再填邀請碼送出。\n送出後等審核通過就能登入；超過一天還沒通過，可以到「📮 問題與反饋」問我們。', 'pay']]
    : [['💳 繳費／方案', '繳費,付款,方案,續費,到期,價格,多少錢,購買,開通,usdt,轉帳', '到「☰ 選單 → 💳 方案與繳費」選方案，照畫面上的地址和金額轉 USDT。系統收到款項會自動開通（通常幾分鐘內）。\n付款後超過 30 分鐘還沒開通，請到「📮 問題與反饋」附上轉帳截圖。', 'pay']]),
  ['🙂 Face ID 登入', 'face,faceid,face id,臉,人臉,指紋,touch id,通行密鑰,passkey', '先用密碼登入，到「☰ 選單 → 設定 → 🙂 Face ID 登入」按「在這台裝置啟用」。之後登入畫面按「用 Face ID 登入」就可以。\n・需要 iOS 16 以上\n・顯示「已取消」：可能這台還沒啟用，或在 iPhone 跳出 Face ID 時按了取消', 'set'],
  ['📱 iPhone 小工具', '小工具,widget,scriptable,桌面,主畫面', '1. App Store 下載免費的 Scriptable\n2. 網站「設定 → 📱 iPhone 小工具」按「複製小工具程式」\n3. Scriptable 右上角＋ → 貼上 → 標題改 QEVRAX\n4. 主畫面長按 → ＋ → Scriptable → 選大小 → 編輯小工具選 QEVRAX', 'set'],
  ['🔔 Discord 通知', 'discord,dc,通知,webhook,收不到,訊息', '到「☰ 選單 → 設定 → Discord 通知」貼上頻道的 Webhook 網址，按「儲存」後再按「測試」。\n收不到的話：確認 Webhook 沒被刪掉、頻道權限正常，再重新貼一次。', 'set'],
  ['🔐 忘記密碼', '忘記密碼,密碼,登不進去,登入不了,重設密碼,改密碼', '登入畫面按「忘記密碼」，驗證碼會寄到你綁定的信箱。\n已經登入想改密碼：「☰ 選單 → 設定 → 更改密碼」。', ''],
  ['🗡 特級交易怎麼開始', '開始,啟動,開啟,特級交易,怎麼用,新手,教學', '1. 設定 Bitunix API\n2. 「💰 資金與交易設定」填投入資金（每筆保證金建議是投入資金的 1/100）\n3. 按「開始特級交易」\n第一次使用可以先看「☰ 選單 → 使用說明」。', 'guide'],
  ['📉 止損止盈怎麼設', '止損,止盈,停損,停利,tp,sl,1:1', '止損放在 4H／1H FVG／OB 的外緣，止盈是 1:1（止損距離多少，止盈就多遠），之後每 +1% 價格套保一次。這些由策略自動算，不用自己設。', ''],
  ['🗑 刪除帳號', '刪除帳號,註銷,取消帳號,不用了,刪帳號', '「☰ 選單 → 設定」最下面「🗑 刪除帳號」：輸入密碼、打「刪除帳號」、勾選確認後才會刪。還有特級持倉時不能刪。刪除後所有資料都清除、沒辦法復原。', 'set'],
];
function csInit() {
  if (!ST.cs) ST.cs = { seq: 0, tickets: [], faq: null };
  if (!ST.cs.faq) { ST.cs.faq = CS_FAQ0.map(([q, kw, a, act], i) => ({ id: 'f' + (i + 1), q, kw, a, act, chip: i < 6 })); dirty = true; }
  if (!ST.cs.settle) ST.cs.settle = [];            // 📊 用戶單期結算紀錄（只有擁有者看得到）
  if (!ST.cs.seSeq) ST.cs.seSeq = 0;
  return ST.cs;
}
const csGid = k => /^[0-9a-f]{40}$/.test(String(k || '')) ? 'g' + crypto.createHash('sha256').update(String(k)).digest('hex').slice(0, 24) : '';
const csMine = (t, me, gid) => me ? t.uid === me.uid : !!gid && t.gid === gid;
const csOutT = (t, side) => ({ id: t.id, title: t.title, st: t.st, at: t.at, upd: t.upd, uid: t.uid || '', name: t.uid || '訪客', notify: t.notify, email: side === 'o' ? t.email || '' : t.email ? maskMail(t.email) : '',
  unread: side === 'o' ? t.msgs.filter(m => m.by === 'u' && m.t > (t.oSeen || 0)).length : t.msgs.filter(m => m.by === 'o' && m.t > (t.uSeen || 0)).length,
  last: (t.msgs[t.msgs.length - 1] || {}).text ? String(t.msgs[t.msgs.length - 1].text).slice(0, 80) : (t.msgs.length ? '📷 圖片' : '') });
const csOutM = t => t.msgs.map(m => ({ by: m.by, t: m.t, text: m.text, img: m.img || [] }));
const CSR = new Map();                                 // 防洗版：每個人每分鐘最多 5 則；同一個 IP（可能是同一個 Wi-Fi 的好幾個人）每分鐘最多 20 則
function csRate(key, n = 5) { const now = Date.now(), a = (CSR.get(key) || []).filter(x => now - x < 60000); if (a.length >= n) return false; a.push(now); CSR.set(key, a); if (CSR.size > 20000) CSR.clear(); return true; }
function csImgs(arr, tid) {                            // 存圖：每則最多 3 張、每張 1.5MB 以內、只收 JPEG／PNG／WebP
  const out = [];
  for (const d of (Array.isArray(arr) ? arr : []).slice(0, 3)) {
    const m = String(d || '').match(/^data:image\/(jpeg|png|webp);base64,([A-Za-z0-9+/=]+)$/); if (!m) continue;
    const buf = Buffer.from(m[2], 'base64'); if (!buf.length || buf.length > 1.5e6) continue;
    const id = tid + '-' + crypto.randomBytes(8).toString('hex') + '.' + (m[1] === 'jpeg' ? 'jpg' : m[1]);
    fs.writeFileSync(path.join(CS_DIR, id), buf); out.push(id);
  }
  return out;
}
function csDelImgs(t) { for (const m of t.msgs) for (const id of m.img || []) try { fs.unlinkSync(path.join(CS_DIR, id)); } catch (e) {} }
function csDelUser(uid) { const C = csInit(); for (const t of C.tickets.filter(x => x.uid === uid)) csDelImgs(t); C.tickets = C.tickets.filter(x => x.uid !== uid); dirty = true; }
async function csNotifyUser(t, text) {                 // 擁有者回覆了：照用戶選的方式通知（網站紅點本來就有）
  const link = SITE + '?cs=' + t.id;
  try {
    if (t.notify === 'mail') { const to = t.email || (t.uid && (ST.users.find(x => x.uid === t.uid) || {}).bind || {}).email; if (to && mailOn()) await sendMail(to, `QEVRAX 客服回覆了你的問題 #${t.id}`, `你好，\n\nQEVRAX 客服回覆了你的問題「${t.title}」：\n\n${text}\n\n到網站點右下角的小Q 就能看到並繼續回覆：${link}\n\n（這封信是系統自動寄出，請不要直接回信）`); }
    else if (t.notify === 'dc' && t.uid && ST.accts[t.uid]) dcX(ctx(t.uid), `📮 **QEVRAX 客服回覆了你的問題 #${t.id}**「${mdEsc(t.title)}」\n${mdEsc(String(text).slice(0, 300))}\n到網站點小Q 就能繼續回覆`);
  } catch (e) { log('客服通知失敗', t.id, e.message); }
}
function csNotifyOwner(t, text, isNew) {               // 有新問題／新訊息：發 Discord 給擁有者
  const O = ownerUid(); if (!O || !ST.accts[O]) return;
  dcX(ctx(O), `📮 **${isNew ? '新的問題' : '問題有新訊息'} #${t.id}**・${t.uid ? 'UID ' + t.uid : '訪客'}「${mdEsc(t.title)}」\n${mdEsc(String(text || '📷 圖片').slice(0, 300))}\n到網站點小Q →「📥 收件匣」回覆`);
}
/* ---------------- 📊 用戶單期結算：每個用戶跨到新的一期時，自動結算上一期、通知擁有者（Discord ＋ 小Q 客服「用戶單期結算」） ---------------- */
function usSettleTick() {
  const C = csInit(), now = Date.now(); let ch = false;
  for (const usr of ST.users) {
    const A = ST.accts[usr.uid]; if (!A || !A.lt) continue; const L = A.lt;
    const trades = (A.ltTrades || []).filter(t => t.status === 'closed' && t.exitAt && (!SP_ONLY || t.src === 'tool'));
    const firstEt = trades.reduce((m, t) => Math.min(m, t.et || Infinity), Infinity);
    const anchor = L.spStartAt > 0 ? L.spStartAt : (isFinite(firstEt) ? firstEt : 0);
    if (!anchor) continue;
    let lastEnd = 0, lastI = -1;
    for (let i = 0; i < 600; i++) { const e = usAddMonth(anchor, i + 1); if (e > now) break; lastEnd = e; lastI = i; }
    if (lastI < 0) continue;                           // 還沒有任何一期結束
    if (L.spSettleAt === undefined) { L.spSettleAt = lastEnd; ch = true; continue; }   // 第一次上線：把已經過去的期數標記成「已結算」，不回頭補通知，只通知之後才結束的
    for (let i = 0; i <= lastI; i++) {
      const s = usAddMonth(anchor, i), e = usAddMonth(anchor, i + 1);
      if (e <= L.spSettleAt || e > now) continue;
      const arr = trades.filter(t => t.exitAt >= s && t.exitAt < e), st = mStat(arr);
      let gross = 0, fee = 0; for (const t of arr) { gross += t.realized || 0; fee += Math.abs(t.fee || 0); }
      const via = refVia(usr), rec = { id: ++C.seSeq, uid: usr.uid, owner: usr.uid === ownerUid(), i: i + 1,
        from: usDate(s), to: usDate(e - DAYMS), at: Date.now(), via: via ? via.name : '', viaUid: via && via.uid || '',
        n: st.n, wr: st.wr, sl: st.sl, be: st.be, gross: +gross.toFixed(2), fee: +fee.toFixed(2), net: st.net };
      C.settle.unshift(rec); if (C.settle.length > 3000) C.settle.length = 3000;
      L.spSettleAt = e; ch = true;
      dcX(ctx(ownerUid()), `📊 **用戶單期結算 #${rec.id}**：UID ${mdEsc(usr.uid)}（邀請人：${via ? mdEsc(via.name) : '⚠️ 沒有選'}）\n第 ${rec.i} 期 ${rec.from}～${rec.to}\n${rec.n} 筆・勝率 ${rec.wr}%・止損率 ${rec.sl}%・淨 ${rec.net >= 0 ? '+' : ''}${rec.net}U・手續費 ${rec.fee}U\n到網站點小Q →「📊 用戶單期結算」看`);
      log('用戶單期結算', usr.uid, `第${rec.i}期`, `淨${rec.net}U`);
    }
  }
  if (ch) dirty = true;
}
setInterval(() => { try { usSettleTick(); } catch (e) { log('單期結算檢查失敗', e.message); } }, 10 * 60000);   // 每 10 分鐘檢查一次有沒有用戶跨期
setTimeout(() => { try { usSettleTick(); } catch (e) {} }, 25000);   // 啟動後先跑一次（主要是把已過去的期數標記成已結算）
setInterval(() => {                                    // 每小時：結案 90 天的問題連圖一起刪；總數最多 5000 筆
  const C = csInit(), now = Date.now(), old = C.tickets.filter(t => t.st === 'closed' && now - (t.closedAt || t.upd) > 90 * 86400000);
  if (old.length) { old.forEach(csDelImgs); C.tickets = C.tickets.filter(t => !old.includes(t)); dirty = true; }
  if (C.tickets.length > 5000) { const x = C.tickets.slice(5000); x.forEach(csDelImgs); C.tickets = C.tickets.slice(0, 5000); dirty = true; }
}, 3600000);
function locked(ip) { const f = FAILS.get(ip); return f && f.n >= 5 && Date.now() - f.t < 15 * 60000; }
function failed(ip) { const f = FAILS.get(ip); FAILS.set(ip, { n: f && Date.now() - f.t < 15 * 60000 ? f.n + 1 : 1, t: Date.now() }); }
function newSession(u) {
  const token = crypto.randomBytes(32).toString('hex'), now = Date.now();
  ST.sessions = ST.sessions.filter(x => x.exp > now).slice(-200);
  ST.sessions.push({ h: tokHash(token), uid: u.uid, exp: now + SESSION_DAYS * 24 * HOUR });
  u.last = now; dirty = true;
  return token;
}
function who(req) {                                   // 回傳登入的使用者（沒登入回 null）
  const m = String(req.headers.authorization || '').match(/^Bearer\s+([0-9a-f]{64})$/i); if (!m) return null;
  const h = tokHash(m[1]), s = ST.sessions.find(x => x.h === h && x.exp > Date.now()); if (!s) return null;
  return ST.users.find(u => u.uid === s.uid) || null;
}
const validUid = x => /^\d{4,20}$/.test(String(x || ''));
const validPw = x => typeof x === 'string' && x.length >= 8 && x.length <= 128;
/* 🔐 太弱／常見的密碼不給設（Chrome 會跳「密碼已在資料侵害事件中外洩」就是這種）：同一個字、連續數字字母、常見密碼、含 UID、短的純數字 */
const PW_COMMON = new Set(['password', 'password1', 'passw0rd', 'p@ssw0rd', 'qwertyui', 'qwerty123', 'qwertyuiop', '1qaz2wsx', '1q2w3e4r', '1q2w3e4r5t', 'abcd1234', 'abc12345', 'a1234567', 'aa123456', 'a12345678', 'zxcvbnm1', 'iloveyou', 'asdfghjk', 'asdf1234', 'qwer1234', '12341234', '11223344', '12344321', '5201314a', 'woaini1314', 'admin123', 'test1234', '12qwaszx', 'qazwsxedc', '1qaz2wsx3edc', 'qwe12345', 'aaaa1111', 'abc123456', 'q1w2e3r4', 'zaq12wsx', 'bitunix123', 'qevrax123']);
function pwWeak(pw, uid) {
  const p = String(pw || ''), l = p.toLowerCase();
  if (/^(.)\1+$/.test(p)) return '密碼不能全部是同一個字';
  let up = true, dn = true; for (let i = 1; i < l.length; i++) { const d = l.charCodeAt(i) - l.charCodeAt(i - 1); if (d !== 1) up = false; if (d !== -1) dn = false; }
  if (up || dn) return '密碼不能是連續的數字或字母（例如 12345678、abcdefgh）';
  if (PW_COMMON.has(l)) return '這組密碼太常見了（在外洩資料裡很常出現），請換一組';
  if (uid && String(uid).length >= 4 && l.includes(String(uid))) return '密碼不能包含你的 UID';
  if (/^\d+$/.test(p) && p.length < 10) return '只有數字的密碼至少要 10 碼，建議英文加數字';
  return '';
}
function keyOk(req) {
  if (!ADMIN_KEY) return false;
  const k = Buffer.from(String(req.headers['x-key'] || '')), a = Buffer.from(ADMIN_KEY);
  return k.length === a.length && crypto.timingSafeEqual(k, a);
}
function readBody(req, max = 30e6) {
  return new Promise((ok, no) => {
    let n = 0; const parts = [];
    req.on('data', d => { n += d.length; if (n > max) { no(new Error('資料太大')); req.destroy(); } else parts.push(d); });
    req.on('end', () => { try { ok(parts.length ? JSON.parse(Buffer.concat(parts).toString('utf8')) : {}); } catch (e) { no(new Error('JSON 格式錯誤')); } });
    req.on('error', no);
  });
}
/* ---------------- 📧 寄信（Gmail SMTP，用「應用程式密碼」）：忘記密碼、擁有者登入驗證碼、轉讓擁有者驗證碼 ----------------
   設定放在 /opt/quant/.env：SMTP_USER=寄件的 Gmail、SMTP_PASS=16 碼應用程式密碼（不用另外裝套件） */
const tlsM = require('tls'), netM = require('net');
const MAIL = { host: process.env.SMTP_HOST || 'smtp.gmail.com', port: +process.env.SMTP_PORT || 465, user: process.env.SMTP_USER || '', pass: String(process.env.SMTP_PASS || '').replace(/\s+/g, ''), secure: process.env.SMTP_SECURE !== '0', name: process.env.MAIL_NAME || 'QEVRAX' };
const mailOn = () => !!(MAIL.user && MAIL.pass);
const SITE = (process.env.SITE_URL || 'https://moocow0216-lab.github.io/trace-back/').replace(/\/?$/, '/');
const b64 = x => Buffer.from(String(x), 'utf8').toString('base64');
const maskMail = e => String(e || '').replace(/^([^@]{1,2})[^@]*(@.*)$/, '$1***$2');   // ab***@gmail.com
function sendMail(to, subject, text, html) {
  return new Promise((resolve, reject) => {
    if (!mailOn()) return reject(new Error('伺服器還沒設定寄信'));
    if (!/^[^\s<>@]+@[^\s<>@]+$/.test(to)) return reject(new Error('收件信箱格式不對'));
    const body = b64(text).replace(/.{76}/g, '$&\r\n');
    const msg = [`From: =?UTF-8?B?${b64(MAIL.name)}?= <${MAIL.user}>`, `To: <${to}>`, `Subject: =?UTF-8?B?${b64(subject)}?=`, `Date: ${new Date().toUTCString()}`,
      `Message-ID: <${crypto.randomBytes(12).toString('hex')}@quant>`, 'MIME-Version: 1.0', ...(html ? (() => { const bd = 'q' + crypto.randomBytes(12).toString('hex');   // 有 HTML（例如信裡的按鈕）：純文字＋HTML 兩種都放，收信軟體自己挑
        return [`Content-Type: multipart/alternative; boundary="${bd}"`, '', `--${bd}`, 'Content-Type: text/plain; charset=UTF-8', 'Content-Transfer-Encoding: base64', '', body, `--${bd}`, 'Content-Type: text/html; charset=UTF-8', 'Content-Transfer-Encoding: base64', '', b64(html).replace(/.{76}/g, '$&\r\n'), `--${bd}--`]; })() : ['Content-Type: text/plain; charset=UTF-8', 'Content-Transfer-Encoding: base64', '', body])].join('\r\n');
    // SMTP 對話：等到預期的回應碼才送下一句
    const steps = [[220, () => 'EHLO quant-server'], [250, () => 'AUTH LOGIN'], [334, () => b64(MAIL.user)], [334, () => b64(MAIL.pass)], [235, () => `MAIL FROM:<${MAIL.user}>`],
      [250, () => `RCPT TO:<${to}>`], [250, () => 'DATA'], [354, () => msg + '\r\n.'], [250, () => 'QUIT'], [221, null]];
    const sock = MAIL.secure ? tlsM.connect({ host: MAIL.host, port: MAIL.port, servername: MAIL.host }) : netM.connect({ host: MAIL.host, port: MAIL.port });
    let buf = '', i = 0, done = false;
    const end = (e) => { if (done) return; done = true; try { sock.destroy(); } catch (x) {} e ? reject(e) : resolve(true); };
    sock.setTimeout(20000, () => end(new Error('寄信逾時')));
    sock.on('error', e => end(e));
    sock.on('close', () => end(i >= 9 ? null : new Error('寄信伺服器中斷連線')));
    sock.on('data', d => {
      buf += d.toString('utf8');
      const lines = buf.split(/\r?\n/); buf = lines.pop();
      for (const ln of lines) {
        if (!/^\d{3}( |$)/.test(ln)) continue;        // 多行回應（250-xxx）等最後一行
        const code = +ln.slice(0, 3), [want, next] = steps[i] || [];
        if (code !== want) return end(new Error(code === 535 ? 'Gmail 帳號或應用程式密碼不對（535）' : `寄信失敗：${ln.slice(0, 120)}`));
        i++;
        if (i === 9) return end(null);                   // DATA 送出後回 250 就算寄成功（不用等 QUIT）
        sock.write(next() + '\r\n');
      }
    });
  });
}
// 寄信次數限制：同一個帳號每小時 3 封、同一個 IP 每小時 10 封
const MAILRL = new Map();
function mailAllow(key, max) { const now = Date.now(), a = (MAILRL.get(key) || []).filter(t => now - t < HOUR); if (a.length >= max) return false; a.push(now); MAILRL.set(key, a); return true; }
// 一次性憑證：忘記密碼連結（30 分鐘）、6 位數驗證碼（10 分鐘，最多試 5 次）
const RESETS = new Map(), CODES = new Map();
const newCode = () => String(crypto.randomInt(0, 1e6)).padStart(6, '0');
function codeCheck(pre, code, kind) {
  const c = CODES.get(String(pre || ''));
  if (!c || c.kind !== kind || c.exp < Date.now()) { CODES.delete(String(pre || '')); return { err: '驗證碼已過期，請重新來一次' }; }
  if (++c.tries > 5) { CODES.delete(String(pre)); return { err: '錯太多次了，請重新來一次' }; }
  if (!crypto.timingSafeEqual(Buffer.from(sha(String(code || '').trim())), Buffer.from(c.h))) return { err: `驗證碼不對（還可以試 ${5 - c.tries} 次）` };
  CODES.delete(String(pre)); return { c };
}
async function mailCode(usr, kind, extra = {}) {      // 寄 6 位數驗證碼到綁定的信箱，回傳 pre（用來配對驗證碼）
  const code = newCode(), pre = crypto.randomBytes(16).toString('hex');
  for (const [k, v] of CODES) if (v.exp < Date.now()) CODES.delete(k);
  CODES.set(pre, { uid: usr.uid, kind, h: sha(code), exp: Date.now() + 10 * 60000, tries: 0, ...extra });
  const what = kind === 'login' ? '擁有者登入' : `把擁有者轉讓給 ${extra.to}`;
  await sendMail(usr.bind.email, `QEVRAX：${what}的驗證碼 ${code}`, `你的驗證碼是：${code}\n\n用途：帳號 ${usr.uid} ${what}\n10 分鐘內有效，只能用一次。\n\n如果不是你本人在操作，代表你的密碼可能外洩了，請盡快改密碼。`);
  return pre;
}

/* ---------------- 帳號綁定：Google 信箱＋手機號碼，綁好才能用網站 ----------------
   有設定 Google 用戶端 ID：用 Google 登入按鈕驗證信箱（伺服器向 Google 確認）；還沒設定：先手動輸入 Gmail。
   手機號碼目前只檢查格式（簡訊驗證碼要接付費簡訊服務）。同一個信箱、同一支手機只能綁一個帳號。 */
const GOOGLE_INFO = process.env.GOOGLE_TOKENINFO || 'https://oauth2.googleapis.com/tokeninfo';
const gClient = () => '';                              // Google 用戶端 ID 已經拿掉：綁定手動輸入 Gmail，擁有者登入、轉讓都改用信箱驗證碼
const normPhone = x => {
  let v = String(x || '').replace(/[\s\-()（）]/g, '');
  if (/^09\d{8}$/.test(v)) v = '+886' + v.slice(1);                   // 台灣手機 09xx → +8869xx
  else if (/^8869\d{8}$/.test(v)) v = '+' + v;
  else if (/^\+8860?9\d{8}$/.test(v)) v = '+8869' + v.slice(-8);
  return /^\+[1-9]\d{7,14}$/.test(v) ? v : '';
};
const needBind = usr => !!usr && !(usr.bind && usr.bind.email && usr.bind.phone);
const bindOut = usr => (usr && usr.bind ? { email: usr.bind.email, phone: usr.bind.phone, google: !!usr.bind.google, at: usr.bind.at } : null);
async function googleEmail(cred, cid) {               // 向 Google 確認登入憑證是真的、是發給我們網站的、信箱已驗證
  const r = await fetch(GOOGLE_INFO + '?id_token=' + encodeURIComponent(cred), { signal: AbortSignal.timeout(15000) }).catch(() => null);
  const j = r && r.ok ? await r.json().catch(() => null) : null;
  if (!j || j.aud !== cid || !['accounts.google.com', 'https://accounts.google.com'].includes(j.iss) || String(j.email_verified) !== 'true' || !(+j.exp * 1000 > Date.now()) || !j.email) return '';
  return String(j.email).toLowerCase();
}
const PRE = new Map();                                 // 擁有者登入：密碼過了、等 Google 驗證的暫時憑證（5 分鐘）
const pick = (o, keys) => Object.fromEntries(keys.filter(k => o[k] !== undefined).map(k => [k, o[k]]));
http.createServer(async (req, res) => {
  try {
    if (req.method === 'OPTIONS') return send(res, 204, {});
    const u = new URL(req.url, 'http://x');
    if (req.method === 'GET' && u.pathname === '/api/ping') return send(res, 200, { ok: true, time: Date.now() });
    if (req.method === 'GET' && u.pathname === '/api/health') {   // 給外部監控用：掃描 10 分鐘沒成功就回 503（不需要登入，也不透露任何帳號資料）
      const age = SP_ONLY ? 0 : Date.now() - (SCAN.okAt || BOOT);   // 🗡 特級專用版沒有 CVD 掃描：伺服器有回應就算正常（跟 healthTick 一樣）
      return send(res, age < 10 * 60000 ? 200 : 503, { ok: age < 10 * 60000, scanAgeS: Math.round(age / 1000), up: Math.round((Date.now() - BOOT) / 1000) });
    }
    if (req.method === 'GET' && u.pathname === '/api/auth') return send(res, 200, { needSetup: !ST.users.length });
    if (u.pathname === '/api/kl' && req.method === 'GET') {   // 📈 特級咒具卡片圖表：K 線由伺服器抓，跟產生卡片時同一套（先 Binance、抓不到再換 Bitunix），確保對得上、SOXL 這種也能顯示
      const me = who(req); if (!me) return send(res, 401, { error: '請先登入', needLogin: true });
      const KL_MS = { '1m': 60000, '5m': 5 * 60000, '15m': 15 * 60000, '1h': HOUR, '4h': 4 * HOUR, '1d': 24 * HOUR };
      const sym = String(u.searchParams.get('sym') || '').toUpperCase(), tf = String(u.searchParams.get('tf') || ''), ms = KL_MS[tf];
      if (!/^[A-Z0-9]{2,20}$/.test(sym) || !ms) return send(res, 400, { error: '參數不對' });
      if (!csRate('kl:' + me.uid, 60)) return send(res, 429, { error: '圖表請求太頻繁，請稍等一下' });
      const now = Date.now(), from = Math.max(0, Math.min(+u.searchParams.get('from') || 0, now - 500 * ms)), to = Math.min(now, +u.searchParams.get('to') || now);
      try {
        let bars = [], src = 'binance';
        try { bars = from > 0 ? await toolKlRange(sym, tf, ms, from, to) : await toolKl(sym, tf, 1000, ms); } catch (e) { bars = []; }
        if (!bars.length) { try { bars = await xKl(sym, tf, ms, 1000); src = 'bitunix'; } catch (e) {} }   // Binance 沒有（例如 SOXL）→ 換成伺服器交易用的 Bitunix
        if (!bars.length) return send(res, 200, { bars: [], src: '', note: `Binance 和 Bitunix 都抓不到 ${sym} 的 K 線` });
        return send(res, 200, { bars: bars.map(b => ({ t: b.t, o: b.o, h: b.h, l: b.l, c: b.c })), src });
      } catch (e) { return send(res, 502, { error: 'K 線讀取失敗：' + e.message }); }
    }
    if (u.pathname === '/api/cs/faq' && req.method === 'GET') return send(res, 200, { faq: csInit().faq.map(f => ({ id: f.id, q: f.q, kw: f.kw, a: f.a, act: f.act || '', btn: f.btn || '', chip: !!f.chip })) });
    if (u.pathname === '/api/cs/img' && req.method === 'GET') {   // 截圖：本人（登入或訪客金鑰）或擁有者才看得到
      const id = String(u.searchParams.get('id') || ''); if (!/^\d+-[0-9a-f]{16}\.(jpg|png|webp)$/.test(id)) return send(res, 404, { error: '找不到' });
      const me = who(req), gid = csGid(req.headers['x-guest']), t = csInit().tickets.find(x => x.id === +id.split('-')[0]);
      if (!t || !(csMine(t, me, gid) || (me && me.uid === ownerUid()))) return send(res, 403, { error: '沒有權限' });
      try { const buf = fs.readFileSync(path.join(CS_DIR, id)); res.writeHead(200, { 'Content-Type': id.endsWith('.png') ? 'image/png' : id.endsWith('.webp') ? 'image/webp' : 'image/jpeg', 'Cache-Control': 'private, max-age=86400', 'Access-Control-Allow-Origin': '*' }); return res.end(buf); }
      catch (e) { return send(res, 404, { error: '圖片已刪除' }); }
    }
    if (req.method === 'POST' && u.pathname === '/api/cs') {   // 💬 問題與反饋（用戶端：登入的人用帳號，訪客用訪客金鑰）
      const ip = ipOf(req), b = await readBody(req, 7e6), me = who(req), gid = me ? '' : csGid(req.headers['x-guest']), C = csInit(), op = String(b.op || 'list');
      if (!me && !gid) return send(res, 400, { error: '缺少訪客金鑰，請重新整理網頁' });
      if (me && needBind(me) && op !== 'list') return send(res, 400, { error: '請先完成綁定信箱和手機' });
      const mine = C.tickets.filter(t => csMine(t, me, gid));
      if (op === 'list') return send(res, 200, { list: mine.map(t => csOutT(t, 'u')), unread: mine.reduce((n, t) => n + csOutT(t, 'u').unread, 0), mail: !!(me && me.bind && me.bind.email), dc: !!(me && ST.accts[me.uid] && ST.accts[me.uid].notify && ST.accts[me.uid].notify.webhook), mailOn: mailOn() });
      const T = mine.find(t => t.id === +b.id);
      if (op === 'get') { if (!T) return send(res, 404, { error: '找不到這個問題' }); T.uSeen = Date.now(); dirty = true; return send(res, 200, { t: csOutT(T, 'u'), msgs: csOutM(T) }); }
      const text = String(b.text || '').trim().slice(0, 2000), notify = ['mail', 'dc', 'none'].includes(b.notify) ? b.notify : null;
      if (op === 'new' || op === 'send') {
        if (!text && !(b.imgs || []).length) return send(res, 400, { error: '請輸入內容' });
        if (!csRate(me ? 'u' + me.uid : gid) || !csRate('ip' + ip, 20)) return send(res, 429, { error: '訊息太頻繁，請 1 分鐘後再試' });
      }
      if (op === 'new') {
        if (mine.filter(t => t.st !== 'closed').length >= 3) return send(res, 400, { error: '你已經有 3 個還沒結束的問題，請先在原本的問題繼續回覆，或把解決的按「已解決」' });
        const email = String(b.email || '').trim().slice(0, 120);
        if (!me && notify === 'mail' && !/^[^\s<>@]+@[^\s<>@]+\.[^\s<>@]+$/.test(email)) return send(res, 400, { error: '選「信箱通知」要填正確的信箱' });
        const t = { id: ++C.seq, uid: me ? me.uid : '', gid, email: me ? '' : email, notify: notify || 'none', st: 'open', at: Date.now(), upd: Date.now(), title: String(b.title || text.split('\n')[0] || '問題').trim().slice(0, 60), msgs: [], uSeen: Date.now(), oSeen: 0, ip };
        t.msgs.push({ by: 'u', t: Date.now(), text, img: csImgs(b.imgs, t.id) });
        if (b.from) t.msgs.unshift({ by: 'sys', t: Date.now() - 1, text: `小Q 轉過來的問題：「${String(b.from).slice(0, 200)}」` });
        C.tickets.unshift(t); dirty = true; log('新問題', t.id, t.uid || '訪客'); csNotifyOwner(t, text, true);
        return send(res, 200, { t: csOutT(t, 'u'), msgs: csOutM(t) });
      }
      if (!T) return send(res, 404, { error: '找不到這個問題' });
      if (op === 'send') {
        T.msgs.push({ by: 'u', t: Date.now(), text, img: csImgs(b.imgs, T.id) }); T.upd = T.uSeen = Date.now(); if (T.st !== 'open') { T.st = 'open'; delete T.closedAt; } dirty = true;
        csNotifyOwner(T, text, false); return send(res, 200, { t: csOutT(T, 'u'), msgs: csOutM(T) });
      }
      if (op === 'close' || op === 'reopen') { T.st = op === 'close' ? 'closed' : 'open'; if (op === 'close') T.closedAt = Date.now(); else delete T.closedAt; T.msgs.push({ by: 'sys', t: Date.now(), text: op === 'close' ? '已標記為「已解決」' : '重新開啟' }); T.upd = Date.now(); dirty = true; return send(res, 200, { t: csOutT(T, 'u'), msgs: csOutM(T) }); }
      if (op === 'notify') { if (notify) { if (notify === 'mail' && !me && !/^[^\s<>@]+@[^\s<>@]+\.[^\s<>@]+$/.test(String(b.email || T.email || ''))) return send(res, 400, { error: '要填正確的信箱' }); T.notify = notify; if (!me && b.email) T.email = String(b.email).trim().slice(0, 120); dirty = true; } return send(res, 200, { t: csOutT(T, 'u') }); }
      return send(res, 400, { error: '不支援的操作' });
    }
    if (req.method === 'POST' && u.pathname === '/api/cs/admin') {   // 📥 擁有者：收件匣、回覆、改狀態、常見問題編輯
      const me = who(req), b = await readBody(req, 7e6), C = csInit(), op = String(b.op || 'list');
      if (!me || me.uid !== ownerUid()) return send(res, 403, { error: '只有擁有者可以使用' });
      const T = C.tickets.find(t => t.id === +b.id);
      if (op === 'list') return send(res, 200, { list: C.tickets.slice(0, 500).map(t => csOutT(t, 'o')), unread: C.tickets.reduce((n, t) => n + csOutT(t, 'o').unread, 0), wait: C.tickets.filter(t => t.st === 'open').length, settleUnread: (C.settle || []).filter(s => s.at > (C.settleSeen || 0)).length });
      if (op === 'settle') { C.settleSeen = Date.now(); dirty = true; return send(res, 200, { settle: (C.settle || []).slice(0, 500) }); }   // 📊 用戶單期結算（擁有者）
      if (op === 'settleClear') { C.settle = []; dirty = true; log('清除用戶單期結算紀錄'); return send(res, 200, { ok: true }); }
      if (op === 'get') { if (!T) return send(res, 404, { error: '找不到' }); T.oSeen = Date.now(); dirty = true; return send(res, 200, { t: csOutT(T, 'o'), msgs: csOutM(T) }); }
      if (op === 'reply') {
        if (!T) return send(res, 404, { error: '找不到' }); const text = String(b.text || '').trim().slice(0, 4000);
        if (!text && !(b.imgs || []).length) return send(res, 400, { error: '請輸入內容' });
        T.msgs.push({ by: 'o', t: Date.now(), text, img: csImgs(b.imgs, T.id) }); T.upd = T.oSeen = Date.now(); if (T.st === 'open') T.st = 'replied'; dirty = true;
        csNotifyUser(T, text || '（圖片）'); return send(res, 200, { t: csOutT(T, 'o'), msgs: csOutM(T) });
      }
      if (op === 'status') { if (!T || !['open', 'replied', 'closed'].includes(b.st)) return send(res, 400, { error: '參數不對' }); T.st = b.st; if (b.st === 'closed') T.closedAt = Date.now(); else delete T.closedAt; T.upd = Date.now(); dirty = true; return send(res, 200, { t: csOutT(T, 'o'), msgs: csOutM(T) }); }
      if (op === 'del') { if (!T) return send(res, 404, { error: '找不到' }); csDelImgs(T); C.tickets = C.tickets.filter(x => x !== T); dirty = true; return send(res, 200, { ok: true }); }
      if (op === 'faq') {                              // 常見問題：整份存回來（新增、修改、刪除、排序都在網頁上做）
        const L = (Array.isArray(b.faq) ? b.faq : []).slice(0, 200).map((f, i) => ({ id: String(f.id || 'f' + Date.now().toString(36) + i).slice(0, 20), q: String(f.q || '').trim().slice(0, 60), kw: String(f.kw || '').trim().slice(0, 400), a: String(f.a || '').trim().slice(0, 3000), act: /^(|set|guide|pay|fb|reg|p:[a-z]{2,12})$/.test(String(f.act || '')) ? String(f.act || '') : '', btn: String(f.btn || '').trim().slice(0, 20), chip: !!f.chip })).filter(f => f.q && f.a);
        C.faq = L; dirty = true; log('更新常見問題', L.length); return send(res, 200, { faq: C.faq });
      }
      return send(res, 400, { error: '不支援的操作' });
    }
    if (req.method === 'POST' && (u.pathname === '/api/pk/opt' || u.pathname === '/api/pk/login')) {   // 🙂 Face ID 登入（不用先登入）
      const ip = ipOf(req), b = await readBody(req, 2e4), O = pkOrigin(req);
      if (locked(ip)) return send(res, 429, { error: '錯太多次，請 15 分鐘後再試' });
      if (!O) return send(res, 400, { error: '這個網址不能用 Face ID 登入（要 https）' });
      if (u.pathname === '/api/pk/opt') { const c = pkChallenge('get', null, O.rp); return send(res, 200, { cid: c.id, challenge: c.ch, rpId: O.rp }); }
      const P = PKC.get(String(b.cid || '')); PKC.delete(String(b.cid || ''));
      const id = String(b.id || ''), usr = id && ST.users.find(x => (x.pk || []).some(k => k.id === id)), K = usr && usr.pk.find(k => k.id === id);
      if (!K) { failed(ip); return send(res, 401, { error: '這把 Face ID 已經沒有綁定任何帳號（可能被移除了），請用密碼登入後重新啟用' }); }
      try {
        const cdj = unb64u(b.cdj), ad = unb64u(b.ad), sig = unb64u(b.sig);
        const { cnt } = pkCheck(P, O, 'get', cdj, ad, K.rp);
        if (b.uh && unb64u(b.uh).toString('utf8') !== usr.uid) throw new Error('帳號對不上');
        const ok = crypto.verify('sha256', Buffer.concat([ad, sha256(cdj)]), { key: unb64u(K.pub), format: 'der', type: 'spki' }, sig);
        if (!ok) throw new Error('簽章驗證失敗');
        if ((cnt || K.cnt) && cnt <= K.cnt) throw new Error('這把通行密鑰的計數不對（可能被複製），已拒絕');
        K.cnt = cnt; K.last = Date.now(); dirty = true;
      } catch (e) { failed(ip); log('Face ID 登入失敗', usr.uid, e.message); return send(res, 401, { error: e.message }); }
      FAILS.delete(ip); log('Face ID 登入', usr.uid);
      return send(res, 200, { token: newSession(usr), uid: usr.uid, role: usr.role });
    }
    if (req.method === 'POST' && ['/api/login', '/api/setup', '/api/logout', '/api/login/google', '/api/login/code', '/api/forgot', '/api/reset', '/api/rs', '/api/trial/apply', '/api/buy', '/api/ref'].includes(u.pathname)) {
      const ip = ipOf(req), b = await readBody(req, 1e5);
      if (u.pathname === '/api/logout') { const m = String(req.headers.authorization || '').match(/^Bearer\s+(\w+)$/); if (m) { const h = tokHash(m[1]); ST.sessions = ST.sessions.filter(x => x.h !== h); dirty = true; } return send(res, 200, { ok: true }); }
      if (locked(ip)) return send(res, 429, { error: '輸錯太多次，請 15 分鐘後再試' });
      if (u.pathname === '/api/setup') {                // 第一次使用：用管理金鑰建立第一個管理員帳號
        if (ST.users.length) return send(res, 400, { error: '已經設定過了，請直接登入' });
        if (!keyOk({ headers: { 'x-key': b.key } })) { failed(ip); return send(res, 401, { error: '管理金鑰不對' }); }
        if (!validUid(b.uid)) return send(res, 400, { error: 'UID 應該是 4～20 位數字' });
        if (!validPw(b.password)) return send(res, 400, { error: '密碼至少 8 個字' });
        const usr = { uid: String(b.uid), role: 'admin', ...hashPw(b.password), created: Date.now() };
        ST.users.push(usr); log('建立管理員帳號', usr.uid);
        if (ST.accts.__owner && !ST.accts[usr.uid]) { ST.accts[usr.uid] = ST.accts.__owner; delete ST.accts.__owner; RT.delete('__owner'); }   // 還沒建帳號前存的資料交給第一個管理員
        ST.owner = usr.uid; dirty = true;
        return send(res, 200, { token: newSession(usr), uid: usr.uid, role: usr.role });
      }
      if (u.pathname === '/api/trial/apply' && REF().on) return send(res, 400, { error: '試用已經取消，現在改成用邀請碼免費申請：請到「免費申請」頁面申請' });
      if (u.pathname === '/api/ref') {                   // 🎟 免費申請（不用登入）：看邀請人清單、送出申請（建立帳號，審核通過才能自動交易）
        const R = REF(), op = String(b.op || 'info'); refSync();
        const tm = SP_ONLY ? { terms: FREE_TERMS.split('{min}').join((+R.minVol || 0).toLocaleString()), termsVer: FREE_VER, privacy: FREE_PRIVACY } : { terms: REF_TERMS.replace('{min}', (+R.minVol || 0).toLocaleString()) + '\n\n────────────\n\n' + BL().terms, termsVer: BL().termsVer, privacy: LEGAL.privacy };
        const shown = R.refs.filter(refShown);           // 註冊頁只顯示已經取好名字的管理員
        if (op === 'info') return send(res, 200, { on: R.on, minVol: R.minVol, refs: shown.map(r => ({ id: r.id, name: r.name, code: r.code || '', link: r.link || '', ig: r.ig || '', bio: r.bio || '', avatar: r.avatar || '', owner: r.uid === ownerUid() })), mail: mailOn(), ...tm });
        if (op === 'apply') {
          if (!R.on) return send(res, 400, { error: '目前沒有開放免費申請' });
          if (!mailAllow('refip:' + ip, 10)) return send(res, 429, { error: '申請太多次了，請一小時後再試' });
          if (b.agree !== true) return send(res, 400, { error: '請先閱讀並勾選同意服務條款' });
          const uid = String(b.uid || '').trim(), email = String(b.email || '').trim().toLowerCase(), phone = normPhone(b.phone), via = String(b.via || '');
          if (!validUid(uid)) return send(res, 400, { error: 'UID 應該是 4～20 位數字（Bitunix 的 UID）' });
          // 🔁 重新申請：被拒絕／還在審核中的申請，用同一個信箱（驗證碼證明是本人）再申請，舊的申請自動作廢（例如重新用邀請連結註冊了新的 UID）
          const redo = x => !!(x && !refExempt(x) && x.ref && (x.ref.st === 'no' || x.ref.st === 'pending') && x.bind && x.bind.email === email);
          const same = ST.users.find(x => x.uid === uid);
          if (same && !redo(same)) return send(res, 400, { error: '這個 UID 已經有帳號了，請直接登入', needLogin: true });
          if (!validPw(b.password)) return send(res, 400, { error: '密碼至少 8 個字' });
          { const w = pwWeak(b.password, uid); if (w) return send(res, 400, { error: w }); }
          if (!phone) return send(res, 400, { error: '手機號碼格式不對（台灣手機請填 09 開頭的 10 碼）' });
          if (shown.length && !shown.some(r => r.id === via)) return send(res, 400, { error: '請選擇邀請你的管理員（你用誰的邀請碼註冊 Bitunix）' });
          const C = BUYC.get(email); if (!C || C.exp < Date.now() || C.n >= 5) return send(res, 400, { error: '請先寄驗證碼到信箱，再輸入信裡的 6 位數字' });
          if (C.h !== sha(String(b.emailCode || '').trim())) { C.n++; return send(res, 400, { error: '信箱驗證碼不對' }); }
          const cs = ST.users.filter(x => x.bind && (x.bind.email === email || x.bind.phone === phone)), bad = cs.find(x => !redo(x));
          if (bad) return send(res, 400, { error: `這個${bad.bind.email === email ? '信箱' : '手機號碼'}已經綁定其他帳號了，請直接登入那個帳號` });
          const old = [...new Set([same, ...cs].filter(Boolean))];
          for (const x of old) { log('重新申請，舊申請作廢', x.uid, '→', uid); trialRemove(x.uid); }
          const now = Date.now(), inList = R.list.includes(uid);
          const usr = { uid, role: 'viewer', ...hashPw(String(b.password)), created: now, bind: { email, phone, google: false, at: now }, termsAt: now, termsVer: tm.termsVer || '', ref: { st: 'pending', at: now, via } };   // 一律人工審核（在邀請名單裡只是標示給審核的人看）
          if (!ST.tool.grants.includes(uid)) ST.tool.grants.push(uid); ST.users.push(usr); BUYC.delete(email); dirty = true;
          log('免費申請', uid, inList ? '待審核（在邀請名單裡）' : '待審核'); refNotifyNew(usr, old.map(x => x.uid));
          billMail(usr, '帳號已建立（審核中）', `帳號已經建立！\n\nUID：${uid}\n密碼：你申請時設定的那組\n登入網址：${SITE}\n\n我們會確認你是用我們的邀請碼註冊 Bitunix，通過後會寄信通知你。審核前可以先登入、設定 Bitunix API 和 Discord，但還不能開始自動交易。`);
          return send(res, 200, { ok: true, st: usr.ref.st, token: newSession(usr), uid, role: usr.role });
        }
        return send(res, 400, { error: '不支援的操作' });
      }
      if (u.pathname === '/api/buy') {                   // 💳 獨立繳費頁（不用登入）：看方案、寄信箱驗證碼、下單、查付款、認領
        const B = BL(), op = String(b.op || 'info');
        if (op === 'info') return send(res, 200, { on: B.on && !!B.addr, addr: B.addr || '', price: B.price, days: B.days, plans: B.plans.map(p => ({ ...p, price: billPrice('', p.m).price })), terms: B.terms, orderHours: B.orderHours, mail: mailOn(), ...legalOut(B) });
        if (op === 'terms') { const h = (B.termsHist || []).find(x => x.ver === String(b.ver || B.termsVer)); return h ? send(res, 200, { ver: h.ver, at: h.at, text: h.text, cur: B.termsVer }) : send(res, 404, { error: '找不到這個版本' }); }   // 📜 看某一版的條款全文
        if (op === 'quote') { const q = billPrice(b.code, b.m); if (b.code && !q.code) return send(res, 400, { error: '邀請碼不對' }); return send(res, 200, q); }
        if (op === 'code') {                             // 📧 寄信箱驗證碼（10 分鐘內有效）
          const email = String(b.email || '').trim().toLowerCase();
          if (!mailOn()) return send(res, 400, { error: '伺服器還沒設定寄信，請聯絡擁有者' });
          if (!/^[a-z0-9.+_-]{1,64}@(gmail|googlemail)\.com$/.test(email)) return send(res, 400, { error: '請輸入 Google 信箱（@gmail.com）' });
          if (!mailAllow('buyip:' + ip, 8) || !mailAllow('buymail:' + email, 4)) return send(res, 429, { error: '寄太多次了，請一小時後再試' });
          const code = String(crypto.randomInt(100000, 1000000)); BUYC.set(email, { h: sha(code), exp: Date.now() + 10 * 60000, n: 0 });
          sendMail(email, 'QEVRAX：信箱驗證碼', `你的驗證碼是：${code}\n\n10 分鐘內有效。如果不是你本人操作，忽略這封信就好。`).catch(e => log('驗證碼寄不出去', maskMail(email), e.message));
          return send(res, 200, { ok: true, msg: '驗證碼已寄出，請到信箱收信（也看一下垃圾郵件）' });
        }
        if (op === 'order') {                            // 🆕 新用戶下單：UID、密碼、信箱（驗證碼）、手機都對才開付款單；付款成功才建立帳號
          if (!B.on || !B.addr) return send(res, 400, { error: '目前沒有開放購買' });
          { const le = legalCheck(B, b); if (le === 'TERMS_CHANGED') return send(res, 409, { error: '服務條款剛更新了，請重新閱讀並勾選後再產生付款單', termsChanged: true }); if (le) return send(res, 400, { error: le }); }
          const uid = String(b.uid || '').trim(), email = String(b.email || '').trim().toLowerCase(), phone = normPhone(b.phone);
          if (!validUid(uid)) return send(res, 400, { error: 'UID 應該是 4～20 位數字（Bitunix 的 UID）' });
          if (ST.users.some(x => x.uid === uid)) return send(res, 400, { error: '這個 UID 已經有帳號了，請先登入，再到「💳 方案與繳費」續費', needLogin: true });
          if (!validPw(b.password)) return send(res, 400, { error: '密碼至少 8 個字' });
          if (!phone) return send(res, 400, { error: '手機號碼格式不對（台灣手機請填 09 開頭的 10 碼）' });
          const C = BUYC.get(email); if (!C || C.exp < Date.now() || C.n >= 5) return send(res, 400, { error: '請先寄驗證碼到信箱，再輸入信裡的 6 位數字' });
          if (C.h !== sha(String(b.emailCode || '').trim())) { C.n++; return send(res, 400, { error: '信箱驗證碼不對' }); }
          const c = ST.users.find(x => x.bind && (x.bind.email === email || x.bind.phone === phone));
          if (c) return send(res, 400, { error: `這個${c.bind.email === email ? '信箱' : '手機號碼'}已經綁定其他帳號了，請直接登入那個帳號續費` });
          if (b.code && !billPrice(b.code, b.m).code) return send(res, 400, { error: '邀請碼不對' });
          const rto = String(b.refundTo || '').trim(); if (!TRON_RE.test(rto)) return send(res, 400, { error: '請填退款地址（USDT TRC20，T 開頭、34 個英數字）：從交易所付款的話，要填你在交易所的「充值地址」' }); if (rto === B.addr) return send(res, 400, { error: '退款地址不能填我們的收款地址：請填你自己的錢包地址，或你在交易所的充值地址' }); const rv = rfVia(b); if (!rv) return send(res, 400, { error: '請選退款地址是「錢包」還是「交易所」，並填是哪一個錢包／哪一家交易所' });
          const o = billOrder(uid, b.code, b.m), otok = crypto.randomBytes(16).toString('hex');
          o.refundTo = rto; Object.assign(o, rv); o.newAcct = { ...hashPw(String(b.password)), email, phone }; o.otok = sha(otok); o.agreeAt = Date.now(); o.termsVer = B.termsVer; o.acks = LEGAL.acks.length; o.ip = ip; BUYC.delete(email); dirty = true;
          dcX(ctx(ownerUid()), `🛒 **有人要直接購買**：UID ${uid}・${maskMail(email)}・${o.amount} USDT（${o.m} 個月），等他付款`);
          return send(res, 200, { order: { id: o.id, amount: o.amount, addr: o.addr, exp: o.exp, m: o.m, pct: o.pct, code: o.code, uid }, otok });
        }
        const o = B.orders.find(x => x.id === String(b.id || '') && x.otok && x.otok === sha(String(b.otok || '')));
        if (!o) return send(res, 404, { error: '找不到這張付款單' });
        if (op === 'status') {
          if (o.status !== 'paid' && Date.now() - B.scan.at > 20000) await billScan(false).catch(() => {});
          const usr = ST.users.find(x => x.uid === o.uid);
          return send(res, 200, { status: o.status, amount: o.amount, addr: o.addr, exp: o.exp, uid: o.uid, until: o.status === 'paid' && usr ? usr.paidUntil : 0, refund: B.refunds.filter(r => r.orderId === o.id).map(r => ({ id: r.id, amount: r.amount, status: r.status, from: r.from, to: rTo(r), label: rfLabel(r.toKind, r.toVia) })) });
        }
        if (op === 'refundTo') {                           // ↩️ 新購買的人（還沒登入）：金額不對要退款時，可以改退款地址（例如交易所充值地址）
          const r = B.refunds.find(x => x.id === String(b.rid || '') && x.orderId === o.id && x.status === 'todo'); if (!r) return send(res, 404, { error: '找不到這筆待退款（可能已經退款完成了）' });
          const to = String(b.to || '').trim(); if (!TRON_RE.test(to)) return send(res, 400, { error: '地址格式不對：TRON 地址是 T 開頭、34 個英數字' }); if (to === B.addr) return send(res, 400, { error: '退款地址不能填我們的收款地址' });
          r.to = to === r.from ? undefined : to; r.toAt = Date.now(); { const rv = rfVia(b); r.toKind = rv ? rv.refundKind : undefined; r.toVia = rv ? rv.refundVia : undefined; } dirty = true;
          dcX(ctx(ownerUid()), `↩️ **退款地址改了**：${r.amount} USDT → ${rToTxt(r)}（付款單 ${o.uid}）`); return send(res, 200, { ok: true, to: rTo(r) });
        }
        if (op === 'cancel') { if (o.status === 'pending') { o.status = 'cancel'; dirty = true; } return send(res, 200, { ok: true }); }
        if (op === 'claim') {
          const tx = String(b.tx || '').trim().toLowerCase().replace(/^.*transaction\//, '').replace(/[^0-9a-f]/g, '');
          if (!/^[0-9a-f]{64}$/.test(tx)) return send(res, 400, { error: '交易編號應該是 64 個英數字（可以直接貼 Tronscan 的連結）' });
          if (!mailAllow('claim:' + o.id, 10)) return send(res, 429, { error: '查太多次了，請一小時後再試' });
          try { const r = await billClaim({ uid: o.uid }, tx); return send(res, r.error ? 400 : 200, r); } catch (e) { return send(res, 502, { error: '查詢區塊鏈失敗，請稍後再試' }); }
        }
        return send(res, 400, { error: '不認得的操作' });
      }
      if (u.pathname === '/api/trial/apply') {          // 🧪 申請 7 天試用（不用登入）：等擁有者或管理員開通
        if (!mailAllow('trial:' + ip, 5)) return send(res, 429, { error: '這台裝置申請太多次了，請一小時後再試' });
        const uid = String(b.uid || '').trim(), email = String(b.email || '').trim().toLowerCase(), phone = normPhone(b.phone);
        if (!validUid(uid)) return send(res, 400, { error: 'UID 應該是 4～20 位數字' });
        if (!validPw(b.password)) return send(res, 400, { error: '密碼至少 8 個字' });
        if (!/^[a-z0-9.+_-]{1,64}@(gmail|googlemail)\.com$/.test(email)) return send(res, 400, { error: '請輸入 Google 信箱（@gmail.com），忘記密碼時會寄到這裡' });
        if (!phone) return send(res, 400, { error: '手機號碼格式不對（台灣手機請填 09 開頭的 10 碼）' });
        if (ST.users.some(x => x.uid === uid)) return send(res, 400, { error: '這個 UID 已經有帳號了，請直接登入' });
        if (ST.trials.some(x => x.uid === uid && x.status === 'pending')) return send(res, 400, { error: '這個 UID 已經申請過了，請等擁有者或管理員審核' });
        if (mailOn()) {                                  // 📧 信箱驗證碼（跟繳費頁共用「寄驗證碼」）
          const C = BUYC.get(email); if (!C || C.exp < Date.now() || C.n >= 5) return send(res, 400, { error: '請先按「寄驗證碼」，再輸入信裡的 6 位數字' });
          if (C.h !== sha(String(b.emailCode || '').trim())) { C.n++; return send(res, 400, { error: '信箱驗證碼不對' }); }
          BUYC.delete(email);
        }
        const r = { id: crypto.randomBytes(6).toString('hex'), uid, email, phone, ...hashPw(String(b.password)), at: Date.now(), ip, status: 'pending', verified: mailOn() };
        ST.trials.unshift(r); if (ST.trials.length > 5000) ST.trials.length = 5000; dirty = true;
        const d = trialDups(r); log('試用申請', uid, maskMail(email), d.length ? '重複' : '');
        if (!d.length && r.verified && !trialActivate(r, 'auto')) {   // 第一次申請、資料都沒重複、信箱驗證過 → 直接開通
          dcX(ctx(ownerUid()), `🧪 **試用已自動開通**：UID ${uid}・${maskMail(email)}・${phone.slice(0, 6)}****（7 天）`);
          return send(res, 200, { ok: true, active: true, msg: '✅ 試用已開通！現在就可以用這組 UID 和密碼登入，試用 7 天。' });
        }
        dcX(ctx(ownerUid()), `🧪 **試用申請需要審核**：UID ${uid}・${maskMail(email)}・${phone.slice(0, 6)}****${d.length ? `\n⚠️ 有 ${d.length} 筆資料重複：${mdEsc(d.map(x => `${x.f.join('、')}跟 ${x.uid}`).join('；'))}` : '\n（伺服器沒設定寄信，沒辦法驗證信箱）'}\n請到「🔐 帳號管理」開通或拒絕`);
        return send(res, 200, { ok: true, msg: d.length ? '申請已送出。你的資料跟之前申請過的帳號有重複，需要擁有者或管理員審核，通過後就可以登入。' : '申請已送出！擁有者或管理員開通之後，就可以用這組 UID 和密碼登入。' });
      }
      if (u.pathname === '/api/forgot') {               // 🔑 忘記密碼：UID＋綁定的信箱都對，才寄重設連結（不管對不對都回一樣的話，別人猜不出帳號）
        if (!mailOn()) return send(res, 400, { error: '伺服器還沒設定寄信功能，請聯絡擁有者幫你改密碼' });
        const OK = { ok: true, msg: '如果 UID 和信箱正確，重設密碼的信已經寄出了。請到信箱收信（也看一下垃圾郵件），連結 30 分鐘內有效。' };
        if (!mailAllow('ip:' + ip, 10)) return send(res, 429, { error: '這台裝置寄太多次了，請一小時後再試' });
        const usr = ST.users.find(x => x.uid === String(b.uid || '').trim()), email = String(b.email || '').trim().toLowerCase();
        if (!usr || !usr.bind || usr.bind.email !== email) { failed(ip); return send(res, 200, OK); }
        if (!mailAllow('uid:' + usr.uid, 3)) return send(res, 200, OK);
        const tok = crypto.randomBytes(24).toString('hex');
        for (const [k, v] of RESETS) if (v.exp < Date.now() || v.uid === usr.uid) RESETS.delete(k);   // 同一個帳號只留最新的連結
        RESETS.set(sha(tok), { uid: usr.uid, exp: Date.now() + 30 * 60000 });
        sendMail(email, 'QEVRAX：重設密碼', `你好，\n\n有人（希望是你）要求重設帳號 ${usr.uid} 的密碼。請在 30 分鐘內打開下面的連結設定新密碼：\n\n${SITE}?reset=${tok}\n\n連結只能用一次。重設後，這個帳號在所有裝置的登入都會被登出。\n\n如果不是你本人要求的，忽略這封信就好，你的密碼不會被改。`)
          .then(() => log('寄出重設密碼信', usr.uid, maskMail(email)))
          .catch(e => { log('重設密碼信寄不出去', usr.uid, e.message); dcX(ctx(ownerUid()), `📧 **寄信失敗**（${usr.uid} 的重設密碼信）：${mdEsc(e.message)}\n請檢查 /opt/quant/.env 的 SMTP_USER、SMTP_PASS`); });
        return send(res, 200, OK);
      }
      if (u.pathname === '/api/rs') {                   // 📧 暫停提醒信的「要／不要」：peek＝確認頁先顯示資訊；do＝按了確認才真的動作
        const F = rsFind(b.token), a = b.a === 'no' ? 'no' : 'yes';
        if (!F || F.A.rsTok.used || F.A.rsTok.exp < Date.now()) { failed(ip); return send(res, 400, { error: F && F.A.rsTok.used ? '這個連結已經用過了。要重新開始的話，請登入網站手動打開特級交易。' : '連結已經失效（超過 24 小時或不存在）。要重新開始的話，請登入網站手動打開特級交易。' }); }
        const { usr, A } = F, X = ctx(usr.uid);
        if (b.op !== 'do') return send(res, 200, { uid: usr.uid, why: A.pz ? A.pz.why : '', since: A.pz ? A.pz.t : 0, running: !!A.lt.sp, a });
        A.rsTok.used = Date.now(); dirty = true;
        if (a === 'no') {
          (A.pzLog = A.pzLog || []).unshift({ t: Date.now(), why: '用戶在信裡選「不要」重新開始', on: false }); A.pzLog.length = Math.min(A.pzLog.length, 30);
          dcX(X, `⏸ **你選擇不要重新開始特級交易**\n${rsNo()}`); log('暫停提醒：用戶選不要', usr.uid);
          return send(res, 200, { ok: true, a, msg: rsNo() });
        }
        if (A.lt.sp) return send(res, 200, { ok: true, a, msg: '特級交易已經在運作中，不用再開。' });
        const err = spStartErr(X); if (err) { A.rsTok.used = 0; return send(res, 400, { error: `沒辦法開始：${err}。請登入網站處理後再手動打開。` }); }
        const C = A.lt; C.sp = true; C.spAllOff = false; C.rsSp = false; X.LT.pause = null; touchLT(X);
        if (A.pzLog && A.pzLog[0] && A.pzLog[0].on) A.pzLog[0].why = '用戶在信裡選「要」，已重新開啟系統';   // 把剛剛那筆「已恢復」改寫成明確的回覆，發送訊息紀錄才看得出來是用戶選「要」
        else { (A.pzLog = A.pzLog || []).unshift({ t: Date.now(), why: '用戶在信裡選「要」，已重新開啟系統', on: true }); A.pzLog.length = Math.min(A.pzLog.length, 30); }
        const m = `✅ **UID：${mdEsc(usr.uid)} 已重新開啟系統**（從暫停提醒信按「要」）`;
        dcX(X, m); if (usr.uid !== ownerUid()) dcX(ctx(ownerUid()), m); log('暫停提醒：用戶重新開始', usr.uid);
        const EB = ecoBlockInfo();                      // 正在數據停單時段：開是開了，但要等時段結束才會下新單
        return send(res, 200, { ok: true, a, msg: `已重新開啟系統，UID：${usr.uid} 的特級交易開始運作。${EB ? `\n📅 現在是數據公布前的停單時段，${tw(EB.until).slice(-11)} 之後才會開始下新單。` : ''}` });
      }
      if (u.pathname === '/api/reset') {                // 🔑 用信裡的連結設定新密碼
        const R = RESETS.get(sha(String(b.token || '')));
        if (!R || R.exp < Date.now()) { failed(ip); return send(res, 400, { error: '連結已經失效（超過 30 分鐘或已經用過），請重新按「忘記密碼」' }); }
        if (!validPw(b.password)) return send(res, 400, { error: '新密碼至少 8 個字' });
        { const w = pwWeak(b.password, R.uid); if (w) return send(res, 400, { error: w }); }
        const usr = ST.users.find(x => x.uid === R.uid); if (!usr) return send(res, 400, { error: '找不到這個帳號' });
        RESETS.delete(sha(String(b.token)));
        Object.assign(usr, hashPw(b.password)); ST.sessions = ST.sessions.filter(x => x.uid !== usr.uid); dirty = true;
        log('用信箱重設密碼', usr.uid); dcX(ctx(usr.uid), '🔑 **你的密碼已經用信箱連結重設**，所有裝置都被登出了。如果不是你本人，請馬上聯絡擁有者。');
        return send(res, 200, { ok: true, uid: usr.uid });
      }
      if (u.pathname === '/api/login/code') {           // 擁有者第二步：輸入寄到信箱的 6 位數驗證碼
        const r = codeCheck(b.pre, b.code, 'login');
        if (r.err) { failed(ip); return send(res, 401, { error: r.err }); }
        const usr = ST.users.find(x => x.uid === r.c.uid); if (!usr) return send(res, 401, { error: '找不到帳號' });
        FAILS.delete(ip); log('擁有者登入（信箱驗證碼）', usr.uid);
        return send(res, 200, { token: newSession(usr), uid: usr.uid, role: usr.role });
      }
      if (u.pathname === '/api/login/google') {         // 擁有者第二步：Google 驗證綁定的信箱
        const P = PRE.get(String(b.pre || '')); PRE.delete(String(b.pre || ''));
        const usr = P && P.exp > Date.now() ? ST.users.find(x => x.uid === P.uid) : null;
        if (!usr) return send(res, 401, { error: '驗證逾時，請重新輸入密碼登入' });
        const email = b.credential ? await googleEmail(String(b.credential), gClient()) : '';
        if (!email || !usr.bind || email !== usr.bind.email) { failed(ip); log('擁有者 Google 驗證失敗', usr.uid, email); return send(res, 401, { error: email ? `要用綁定的信箱登入，你選的是 ${email}` : 'Google 驗證失敗' }); }
        FAILS.delete(ip); log('擁有者登入（Google 驗證）', usr.uid);
        return send(res, 200, { token: newSession(usr), uid: usr.uid, role: usr.role });
      }
      const usr = ST.users.find(x => x.uid === String(b.uid || ''));
      if (!usr && validPw(b.password)) {                // 🧪 還沒開通的試用申請：密碼對的話告訴他目前的狀態
        const tr = ST.trials.find(x => x.uid === String(b.uid || '') && ['pending', 'rejected', 'ended', 'closing'].includes(x.status));
        if (tr && pwOk(tr, b.password)) return send(res, 403, { error: tr.status === 'pending' ? '試用申請審核中，擁有者或管理員開通後就可以登入' : tr.status === 'rejected' ? '試用申請沒有通過，有問題請聯絡擁有者' : '試用期已經結束，帳號已刪除' });
      }
      if (!usr || !validPw(b.password) || !pwOk(usr, b.password)) { failed(ip); return send(res, 401, { error: 'UID 或密碼不對' }); }
      FAILS.delete(ip);
      if (usr.uid === ownerUid() && gClient() && usr.bind && usr.bind.email) {   // 👑 擁有者：密碼對了還要第二層 Google 驗證
        const pre = crypto.randomBytes(16).toString('hex'); PRE.set(pre, { uid: usr.uid, exp: Date.now() + 5 * 60000 });
        for (const [k, v] of PRE) if (v.exp < Date.now()) PRE.delete(k);
        return send(res, 200, { need2fa: true, pre, google: gClient(), email: maskMail(usr.bind.email) });
      }
      if (usr.uid === ownerUid() && mailOn() && usr.bind && usr.bind.email) {   // 👑 擁有者：密碼對了，再寄驗證碼到綁定的信箱
        try { const pre = await mailCode(usr, 'login'); return send(res, 200, { need2fa: true, via: 'mail', pre, email: maskMail(usr.bind.email) }); }
        catch (e) { log('擁有者驗證碼寄不出去，這次只用密碼登入', e.message); dcX(ctx(usr.uid), `📧 **驗證碼寄不出去**（${mdEsc(e.message)}），這次擁有者登入只用了密碼。請檢查寄信設定。`); }
      }
      return send(res, 200, { token: newSession(usr), uid: usr.uid, role: usr.role });
    }
    if (req.method === 'GET' && u.pathname === '/api/widget') {   // 📱 小工具：只認小工具金鑰（跟登入分開，可以隨時重新產生讓舊的失效）
      const wip = ipOf(req); if (locked(wip)) return send(res, 429, { error: '錯太多次，15 分鐘後再試' });
      const k = String(u.searchParams.get('k') || ''), kb = Buffer.from(k);
      const usr = k.length === 48 && ST.users.find(x => x.wk && x.wk.length === 48 && crypto.timingSafeEqual(Buffer.from(x.wk), kb));
      if (!usr) { failed(wip); return send(res, 401, { error: '小工具金鑰不對，請到網站重新複製' }); }
      return send(res, 200, widgetData(usr));
    }
    const me = who(req), admin = keyOk(req) || (me && me.role === 'admin'), owner = keyOk(req) || (me && me.uid === ownerUid());   // 擁有者 ⊃ 灰色管理員 ⊃ 一般
    if (u.pathname.startsWith('/api/') && !me && !keyOk(req)) return send(res, 401, { error: '請先登入', needLogin: true, needSetup: !ST.users.length });
    if (me && needBind(me) && !['/api/me', '/api/bind', '/api/me/delete'].includes(u.pathname)) return send(res, 403, { error: '請先綁定 Google 信箱和手機號碼', needBind: true });
    const meU = me || ST.users.find(x => x.uid === ownerUid()), simOn = !!(meU && ((admin && meU.sim) || trialSim(meU)));   // 試用中的人一律用模擬盤   // 🧪 管理員、擁有者切到模擬盤：整個網站看的、改的都是模擬帳號
    const X = ctx((me ? me.uid : ownerUid()) + (simOn ? '~sim' : ''));   // 這次請求的「自己」：每個帳號只看得到、改得到自己的 Bitunix／自動交易／Discord（用管理金鑰登入＝擁有者）
    if (req.method === 'GET' && u.pathname === '/api/me') return send(res, 200, { uid: me ? me.uid : '管理金鑰', role: admin ? 'admin' : 'viewer', owner: !!owner, needBind: needBind(me), bind: bindOut(me), google: gClient(), trialEnd: me && me.trialEnd || 0, bill: me ? billState(me) : null });
    if (req.method === 'GET' && u.pathname === '/api/sys') {   // 🖥 主機狀態：只有擁有者
      if (!owner) return send(res, 403, { error: '只有擁有者可以看' });
      return send(res, 200, sysNow());
    }
    if (req.method === 'GET' && u.pathname === '/api/users') {
      if (!admin) return send(res, 403, { error: '只有管理員可以看' });
      refSync();
      return send(res, 200, { users: ST.users.map(x => { const A = ST.accts[x.uid]; const v = refVia(x); return { uid: x.uid, role: x.role, created: x.created, last: x.last || 0, sessions: ST.sessions.filter(s => s.uid === x.uid && s.exp > Date.now()).length,
        api: !!(A && A.bx.key), auto: !!(A && A.lt.on), sp: !!(A && A.lt.sp), tool: toolOkUid(x.uid), srx: srxUnlocked(x.uid) ? (A && A.lt.srxOn ? 2 : 1) : 0, pz: A && A.pz || null, pzLog: A ? (A.pzLog || []).slice(0, 10) : [], open: A ? A.ltTrades.filter(t => t.status === 'open').length : 0, owner: x.uid === ownerUid(), bind: bindOut(x), note: x.note || '', noteAt: x.noteAt || 0, noteBy: x.noteBy || '', via: v ? v.name : '', viaId: (x.ref && x.ref.via) || '', exempt: refExempt(x) }; }), refs: REF().refs.filter(refShown).map(r => ({ id: r.id, name: r.name })), refOn: !!REF().on, google: gClient(), googleEnv: !!process.env.GOOGLE_CLIENT_ID, mail: { on: mailOn(), from: maskMail(MAIL.user) } });   // 只給管理員看「有沒有設」，不會給金鑰
    }
    if (req.method === 'GET' && u.pathname === '/api/user-stats') {      // 📈 用戶盈利狀態（擁有者＋管理員）：每個用戶每月盈虧、手續費、勝率、暫停紀錄
      if (!admin) return send(res, 403, { error: '只有擁有者和管理員可以看' });
      return send(res, 200, { users: usReport(), now: Date.now() });
    }
    if (req.method === 'GET' && u.pathname === '/api/users/view') {      // 管理員查看某個帳號的狀況：只能看，沒有任何能動倉位或資金的東西，也不會給金鑰
      if (!admin) return send(res, 403, { error: '只有管理員可以看' });
      const usr = ST.users.find(x => x.uid === String(u.searchParams.get('uid') || ''));
      if (!usr) return send(res, 404, { error: '找不到這個帳號' });
      const out = { uid: usr.uid, role: usr.role, owner: usr.uid === ownerUid(), bind: bindOut(usr), last: usr.last || 0, created: usr.created || 0, note: usr.note || '' };
      if (!ST.accts[usr.uid]) return send(res, 200, { ...out, api: false, empty: true });
      const V = ctx(usr.uid), L = V.A.lt, TR = V.A.ltTrades.filter(t => SP_ONLY ? t.src === 'tool' && inStat(t, L.spStartAt) : inStat(t, L.startAt));   // 🗡 特級專用版：只算特級交易
      const done = TR.filter(t => t.status === 'closed'), net = done.reduce((a, t) => a + ltNet(t), 0);
      return send(res, 200, {
        ...out, api: hasKey(V), err: V.BX.err, at: V.BX.at, acctEq: bxEquity(V), bot: ltBotEq(V), dayPnl: V.LT.dayPnl || 0, msg: V.LT.msg, hook: !!V.A.notify.webhook,
        lt: { on: L.on, tp: L.tp || ST.trade.tp, budget: L.budget, margin: L.margin, lev: L.lev, dayLoss: L.dayLoss, sl: L.sl, step: L.step, hold: L.hold, startCap: L.startCap, startAt: L.startAt, sp: L.sp, spBudget: L.spBudget, spMargin: L.spMargin, spLev: L.spLev, spDayLoss: L.spDayLoss, spHold: L.spHold },
        spBot: ltSpEq(V), spDay: V.LT.spDayPnl || 0, firstTrade: V.A.ltTrades.reduce((m, t) => t.et > 0 && (!m || t.et < m) ? t.et : m, 0),   // 第一筆自動單的時間（算「使用機器人天數」）
        pos: V.BX.pos.map(p => { const bt = V.A.ltTrades.find(t => t.status === 'open' && t.positionId === p.id); return { id: p.id, sym: p.sym, dir: p.dir, lev: p.lev, qty: p.qty, entry: p.entry, px: PX.map[p.sym] || null, upnl: p.upnl, margin: p.margin, liq: p.liq, ctime: p.ctime, bot: !!bt, src: bt ? bt.src || '' : '' }; }),
        srx: (() => { const XT = V.A.ltTrades.filter(t => t.src === 'srx'), xd = XT.filter(t => t.status === 'closed'), xo = XT.filter(t => t.status === 'open');   // 🔮 仙人指路：狀態、設定、統計、最近 30 筆
          return { st: srxUnlocked(usr.uid) ? (L.srxOn ? 2 : 1) : 0, max: L.srxMax, unit: L.srxUnit || 'U', cap: L.srxCap || 0, maxOpen: L.srxMaxOpen || 0, slm: srxSlmOf(L), a: L.srxA !== false, b: L.srxB !== false,
            n: xd.length, win: xd.filter(t => ltNet(t) > 0).length, net: xd.reduce((a, t) => a + ltNet(t), 0), fee: XT.reduce((a, t) => a + Math.abs(t.fee || 0), 0), open: xo.length, upnl: xo.reduce((a, t) => a + (t.upnl || 0), 0), mg: xo.reduce((a, t) => a + (t.margin || 0), 0),
            trades: XT.slice(0, 30).map(t => ({ sym: t.sym, dir: t.dir, lev: t.lev, et: t.et, exitAt: t.exitAt || 0, status: t.status, reason: t.reason === 'exchange' && t.status === 'closed' ? (srxManKind(t) ? 'appman' : +t.closePx > 0 && +t.pSl > 0 ? 'appsl' : 'exchange') : t.reason || '', net: ltNet(t), upnl: t.upnl || 0, tpN: t.tpN || 0, tpair: t.tpair || '' })) }; })(),
        stats: (() => { const roe = t => { const im = t.entry > 0 && (t.qty0 || t.qty) > 0 && t.lev > 0 ? t.entry * (t.qty0 || t.qty) / t.lev : 0; return im ? (t.realized || 0) / im * 100 : 0; };
          const be = done.filter(t => roe(t) <= 0 && roe(t) >= -10 && (t.pLk > 0 || t.reason === 'lock'));   // 🛡 套保後撞回開倉價：不算勝率（跟網頁同一套）
          return { n: done.length - be.length, win: done.filter(t => roe(t) > 0).length, be: be.length, net, fee: TR.reduce((a, t) => a + Math.abs(t.fee || 0), 0) }; })(),
        trades: V.A.ltTrades.filter(t => !SP_ONLY || t.src === 'tool').slice(0, 30).map(t => ({ sym: t.sym, dir: t.dir, lev: t.lev, et: t.et, exitAt: t.exitAt || 0, status: t.status, reason: t.reason || '', net: ltNet(t), upnl: t.upnl || 0, m0: t.m0 || 0 }))
      });
    }
    if (req.method === 'GET' && u.pathname === '/api/state') {
      const out = {
        time: Date.now(), ver: VER, spOnly: SP_ONLY, notice: ST.notice || null, cv: CV, bv: BV * 2 + (X.A.lt.btcF ? 1 : 0), set: ST.set, trade: ST.trade, canWrite: !!ADMIN_KEY,
        scan: { ...SCAN, pause: RL.pause }, bt: { at: ST.bt.at, coins: ST.bt.coins, n: btActive().length, cmp: btCompare() }, btp: BTP, bstat: { busy: BSTAT.busy, msg: BSTAT.msg, v: BSTAT.v || ST.bstat || null },
        notify: { enabled: X.A.notify.enabled, entry: X.A.notify.entry, exit: X.A.notify.exit, pat: X.A.notify.pat !== false, hasHook: !!X.A.notify.webhook, name: X.A.notify.name, last: dcStat(X.A.notify.webhook) },
        me: { uid: me ? me.uid : '管理金鑰', admin: !!admin, owner: !!owner, ref: (() => { const R = REF(); if (!R.on || !me) return null; if (refExempt(me)) return { st: 'exempt' }; const r = me.ref || { st: 'pending' }, v = refVia(me); return { st: r.st, note: r.note || '', via: v ? v.name : '', viaLock: !!(me.ref && me.ref.via), vol: Math.round(refVol(me.uid)), minVol: R.minVol, low: !!r.low }; })() },
        eq: ST.eq, rep: { ...ST.rep, busy: REP.busy, msg: REP.msg }, rv: RV,
        bx: { set: hasKey(X), notify: X.A.bx.notify, liq: X.A.bx.liq, liqPct: X.A.bx.liqPct, at: X.BX.at, err: X.BX.err, acct: X.BX.acct,
          pos: X.BX.pos.map(p => ({ ...p, px: PX.map[p.sym] || null, tp: ((X.BX.tpsl && X.BX.tpsl.get(p.id)) || {}).tp || 0, sl: ((X.BX.tpsl && X.BX.tpsl.get(p.id)) || {}).sl || 0, sig: !!ST.cards.find(c => c.sym === p.sym && c.dir === p.dir && c.et && isLive(c)), bot: !!X.A.ltTrades.find(t => t.status === 'open' && t.positionId === p.id) })) },
        eco: { list: ECO.list.filter(e => e.t > Date.now() - 7 * 24 * HOUR), at: ECO.at, err: ECO.err, hasNext: !!ECO.hasNext, today: ecoToday().map(e => ({ t: e.t, zh: e.zh || e.title })), block: (() => { const B = ecoNext(); return B ? { on: B.from <= Date.now(), from: B.from, until: B.until, list: B.list.map(e => ({ t: e.t, zh: e.zh || e.title })) } : null; })() },
        sim: meU && (admin || trialSim(meU)) ? (() => { const L = ctx(meU.uid).A.lt, o = { on: simOn, liveOn: !!(L.on || L.sp), trial: trialSim(meU) }; if (simOn) { const a = simAcct(X.A.bx); Object.assign(o, { bal: +X.A.bx.bal.toFixed(4), eq: +a.eq.toFixed(4), avail: +a.avail.toFixed(4), open: X.A.bx.pos.length }); } return o; })() : null,
        lt: { cfg: X.A.lt, spSkip: X.LT.spSkip || [], bud: ltBudEq(X), man: (X.A.man && X.A.man.list || []).slice(0, SP_ONLY ? 300 : 20), low: (() => { const ov = ltOver(X); return ov ? { why: ov } : null; })(), spLow: ltLow(X), pause: X.LT.pause || null, toolOk: toolOkUid(X.uid), spBot: ltSpEq(X), spDay: X.LT.spDayPnl || 0, spRecN: ST.set.spRecN || 5, msg: X.LT.msg, dayPnl: X.LT.dayPnl || 0, v: X.v, bot: ltBotEq(X), acctEq: bxEquity(X) },
        aws: !(X.base === ownerUid()) ? null : { on: ST.aws.on, created: ST.aws.created, auto: ST.aws.auto, price: ST.aws.price, detected: awsDetect(), ...awsNext() },
        srx: srxView(X, !!owner)   // 🔮 仙人指路（沒解鎖只給鎖畫面）
      };
      if (+u.searchParams.get('cv') !== CV) out.cards = ST.cards;
      if (+u.searchParams.get('bv') !== BV * 2 + (X.A.lt.btcF ? 1 : 0)) out.trades = ST.bt.trades.filter(t => (X.A.lt.btcF ? t.c1 : t.c0) !== false);   // 自己開著 BTC 過濾就看有過濾的那條
      if (+u.searchParams.get('rv') !== RV) out.reports = ST.reports;
      if (+u.searchParams.get('lv') !== X.v) out.ltTrades = X.A.ltTrades.map(({ closing, ...t }) => t);
      return send(res, 200, out);
    }
    if (req.method === 'POST' && u.pathname.startsWith('/api/')) {
      // 個人設定：每個帳號都能改「自己的」；其他（掃描條件、浮盈規則、回測、帳號管理、AWS）只有管理員能改
      // 個人（每個帳號）：自己的 API、Discord、交易設定、平倉；管理員（灰色）：帳號管理；其他全站設定只有擁有者能改
      const PERSONAL = ['/api/me/delete', '/api/pk', '/api/widget/key', '/api/bind', '/api/bitunix', '/api/lt/config', '/api/lt/testOpen', '/api/lt/close', '/api/lt/closeAll', '/api/lt/adopt', '/api/notify', '/api/notify/test', '/api/me/password', '/api/tool', '/api/lt/withdraw', '/api/lt/audit', '/api/flow', '/api/sim', '/api/xent', '/api/bill', '/api/chartcfg', '/api/chartlock', '/api/ref/mybind', '/api/srx', '/api/pat'];
      const ADMIN = ['/api/users', '/api/users/delete', '/api/users/kick', '/api/check', '/api/trial', '/api/ref/admin', '/api/mail/test'];
      if (ADMIN.includes(u.pathname) && !admin) return send(res, 403, { error: '這個功能只有管理員可以用' });
      if (!PERSONAL.includes(u.pathname) && !ADMIN.includes(u.pathname) && !owner) return send(res, 403, { error: '這個設定只有擁有者可以改' });
      if (u.pathname === '/api/mail/test') {             // 📧 擁有者按一下，寄一封測試信給自己，確認 SMTP 真的通（也能順便看會不會進垃圾匣）
        if (!owner) return send(res, 403, { error: '只有擁有者可以用' });
        if (!mailOn()) return send(res, 400, { error: '還沒設定寄信功能（/opt/quant/.env 的 SMTP_USER／SMTP_PASS）' });
        const mailTo = me && ST.users.find(x => x.uid === me.uid); const to = mailTo && mailTo.bind && mailTo.bind.email;
        if (!to) return send(res, 400, { error: '你的帳號還沒綁定 Google 信箱，沒有收件地址' });
        try { await sendMail(to, 'QEVRAX：寄信測試', `這是一封測試信。\n\n如果你收到了，代表 QEVRAX 的寄信功能正常，忘記密碼、設定提醒、停著提醒都寄得出去。\n\n寄出時間：${tw(Date.now())}\n\nQEVRAX`); return send(res, 200, { ok: true, to: maskMail(to) }); }
        catch (e) { return send(res, 502, { error: '寄出失敗：' + e.message }); }
      }
      const b = await readBody(req);
      if (u.pathname === '/api/ref/mybind') {            // 🎟 用戶自己補綁邀請人：只能綁一次，綁過或已經有邀請人的不能改
        if (!me) return send(res, 400, { error: '請先登入' });
        const R = REF(); refSync();
        if (!R.on) return send(res, 400, { error: '目前沒有開啟邀請碼制' });
        if (refExempt(me)) return send(res, 400, { error: '你是擁有者或管理員，不需要綁定邀請人' });
        if (me.ref && me.ref.via) return send(res, 400, { error: '你已經綁過邀請人了，不能再更改（要更改請聯絡擁有者）' });
        const vid = String(b.via || '').trim(), r = R.refs.find(x => x.id === vid && refShown(x));
        if (!r) return send(res, 400, { error: '請選擇一位邀請人' });
        if (r.uid && r.uid === me.uid) return send(res, 400, { error: '不能選自己當邀請人' });
        me.ref = { ...(me.ref || { st: 'pending', at: Date.now() }), via: vid, viaAt: Date.now(), viaBy: '本人補綁' }; dirty = true;
        log('用戶補綁邀請人', me.uid, '→', r.name);
        const own = ownerUid(), msg = `🎟 **用戶補綁邀請人**：UID ${mdEsc(me.uid)} 補綁了邀請人 **${mdEsc(r.name)}**`;
        dcX(ctx(own), msg); if (r.uid && r.uid !== own && ST.users.some(x => x.uid === r.uid)) dcX(ctx(r.uid), msg);
        return send(res, 200, { ok: true, via: r.name });
      }
      if (u.pathname === '/api/ref/admin') {             // 🎟 邀請碼審核（擁有者＋管理員）；設定只有擁有者能改
        const R = REF(), op = String(b.op || 'list'), by = me ? me.uid : '管理金鑰'; refSync();
        if (op === 'mine') {                             // 管理員改自己在註冊頁顯示的名字、邀請碼、邀請連結
          const r = me && R.refs.find(x => x.uid === me.uid); if (!r) return send(res, 404, { error: '找不到你的邀請人資料' });
          const nm = String(b.name || '').trim().slice(0, 30); if (!nm) return send(res, 400, { error: '名字不能空白' });
          if (R.refs.some(x => x !== r && x.name === nm)) return send(res, 400, { error: '這個名字已經有人用了' });
          { const e = refProfErr(b); if (e) return send(res, 400, { error: e }); }
          r.name = nm; Object.assign(r, refProf(b)); dirty = true; log('改邀請人資料', me.uid, nm);
          return send(res, 200, { ok: true });
        }
        if (op === 'cfg') {
          if (!owner) return send(res, 403, { error: '邀請碼的設定只有擁有者可以改' });
          if (b.minVol !== undefined) { const v = +b.minVol; if (!(v >= 0 && v <= 1e9)) return send(res, 400, { error: '活躍門檻要是 0 以上的數字' }); R.minVol = v; }
          if (Array.isArray(b.refs)) {
            for (const r of b.refs) { const e = refProfErr(r); if (e) return send(res, 400, { error: `${String(r.name || '').slice(0, 30)}：${e}` }); }
            R.refs = b.refs.slice(0, 50).map(r => ({ id: String(r.id || crypto.randomBytes(4).toString('hex')).slice(0, 20), name: String(r.name || '').trim().slice(0, 30), uid: String(r.uid || '').trim().slice(0, 20), ...refProf(r), ...(r.auto ? { auto: true } : {}) })).filter(r => r.name); refSync();
          }
          if (typeof b.on === 'boolean' && b.on !== R.on && !SP_ONLY) {   // 特級專用版一律開著
            R.on = b.on;
            if (b.on) { let n = 0; for (const x of ST.users) if (!x.ref) { x.ref = { st: 'ok', at: Date.now(), by: '開啟前的帳號', doneAt: Date.now() }; n++; } log('開啟邀請碼制', `現有 ${n} 個帳號自動通過`); }
          }
          dirty = true; return send(res, 200, { ok: true });
        }
        if (op === 'listSet') {                          // 貼上代理商後台的 UID 名單（mode: add 加進去／replace 整份換掉）
          const uids = [...new Set(String(b.text || '').match(/\b\d{4,20}\b/g) || [])];
          if (!uids.length && b.mode !== 'replace') return send(res, 400, { error: '沒有找到 UID（4～20 位數字）' });
          R.list = b.mode === 'replace' ? uids : [...new Set([...R.list, ...uids])]; if (R.list.length > 50000) R.list = R.list.slice(-50000); R.listAt = Date.now(); dirty = true;
          log('更新邀請名單', by, uids.length);                        // 名單只用來標示，不會自動通過（一律人工審核）
          return send(res, 200, { ok: true, got: uids.length, total: R.list.length, approved: 0 });
        }
        if (['approve', 'reject', 'revoke'].includes(op)) {
          const usr = ST.users.find(x => x.uid === String(b.uid || '')); if (!usr) return send(res, 404, { error: '找不到這個帳號' });
          if (refExempt(usr)) return send(res, 400, { error: '擁有者、管理員和免費名單不用審核' });
          refSet(usr, op === 'approve' ? 'ok' : op === 'reject' ? 'no' : 'revoked', by, b.note); return send(res, 200, { ok: true });
        }
        const inL = new Set(R.list);                     // list：所有帳號的審核狀態、邀請人、近 30 天交易量（跟代理商後台對帳用）
        const users = ST.users.filter(x => !refExempt(x)).map(x => { const r = x.ref || { st: 'pending' }, v = refVia(x), A = ST.accts[x.uid];
          return { uid: x.uid, email: x.bind ? x.bind.email : '', phone: x.bind ? x.bind.phone : '', created: x.created || 0, st: r.st, at: r.at || 0, doneAt: r.doneAt || 0, by: r.by || '', note: r.note || '', via: v ? v.name : '', viaId: r.via || '', auto: !!r.auto, inList: inL.has(x.uid), vol: Math.round(refVol(x.uid)), low: !!r.low, api: !!(A && A.bx && A.bx.key), sp: !!(A && A.lt && A.lt.sp) }; });
        return send(res, 200, { owner: !!owner, meUid: me ? me.uid : '', cfg: { on: R.on, minVol: R.minVol, refs: R.refs.map(r => ({ ...r, own: r.uid === ownerUid(), ...(refUnnamed(r) ? { unnamed: true } : {}) })), listN: R.list.length, listAt: R.listAt }, users });
      }
      if (u.pathname === '/api/xent') {                  // 🔔 額外進場：自己的關注清單、通知頻道
        const uid = meU ? meU.uid : ownerUid(), c = xCfg(uid), op = String(b.op || 'get'), rbY = rbOk(uid), RL = rbLockOf();
        if (op === 'get') { const m1 = new Set(c.syms || []), m8 = new Set(c.syms8 || []), mA = new Set(c.symsAv || []), mR = new Set(rbY ? c.symsRb || [] : []); return send(res, 200, { cfg: { syms: c.syms, crt: c.crt !== false, h4: c.h4, h1: c.h1, syms8: c.syms8 || [], o8: c.o8 !== false, symsAv: c.symsAv || [], av: c.av !== false, av15: c.av15 !== false, av5: c.av5 !== false, avMode: avMode(c), ...(rbY ? { symsRb: c.symsRb || [], rb: c.rb !== false, r4: c.r4 !== false, r1: c.r1 !== false } : {}) }, avBars: ST.xent.avBars || 5000, avNames: AVPS.map(x => [x.nm, x.zh]), owner: !!owner,
          avPick: Object.fromEntries(Object.entries(ST.xent.avPick || {}).filter(([k]) => mA.has(k.split('|')[0]))), hook: !!c.hook, hooks: Object.fromEntries(Object.entries(XHK).map(([k, f]) => [k, { on: !!c[f], last: (() => { try { return c[f] ? dcStat(dec(c[f])) : null; } catch (e) { return null; } })() }])),
          sigs: ST.xent.sigs.filter(x => (x.type === 'o8' ? m8 : x.type === 'av' ? mA : x.type === 'rb' ? mR : m1).has(x.sym) && (x.type !== 'av' || avFor(c, x))).slice(0, 300), all: ST.xent.sigs.filter(x => rbY || x.type !== 'rb').slice(0, 30), scanRb: rbY ? ST.xent.scanRb || null : null,
          rbLock: { ok: rbY, set: !!(RL && RL.hash), open: !!(RL && RL.open), v: owner && RL ? RL.v : undefined, n: owner && RL ? Object.values(ST.xent.cfg).filter(x => x.rbV === RL.v).length : undefined }, scan: ST.xent.scan, scan8: ST.xent.scan8 || null, uni: TOOLU.list.slice(0, 80), names: XN }); }
        if (op === 'set') {
          const norm = A => [...new Set((Array.isArray(A) ? A : []).map(x => String(x).toUpperCase().replace(/[^A-Z0-9]/g, '')).filter(Boolean).map(x => /USDT$/.test(x) ? x : x + 'USDT'))];
          const syms = norm(b.syms), syms8 = b.syms8 === undefined ? (c.syms8 || []) : norm(b.syms8), symsAv = b.symsAv === undefined ? (c.symsAv || []) : norm(b.symsAv), symsRb = b.symsRb === undefined || !rbY ? (c.symsRb || []) : norm(b.symsRb);
          if (syms.length > 30 || syms8.length > 30 || symsAv.length > 30 || symsRb.length > 30) return send(res, 400, { error: '每一套最多關注 30 個幣' });
          if ([...syms, ...syms8, ...symsAv, ...symsRb].some(x => !/^[A-Z0-9]{2,20}USDT$/.test(x))) return send(res, 400, { error: '幣種格式不對' });
          Object.assign(c, { syms, crt: b.crt !== false, h4: b.h4 !== false, h1: b.h1 !== false, syms8, o8: b.o8 === undefined ? c.o8 !== false : !!b.o8, symsAv, avMode: b.avMode === undefined ? avMode(c) : b.avMode === 'auto' ? 'auto' : Math.max(0, Math.min(5, Math.round(+b.avMode) || 0)), av: b.av === undefined ? c.av !== false : !!b.av, av15: b.av15 === undefined ? c.av15 !== false : !!b.av15, av5: b.av5 === undefined ? c.av5 !== false : !!b.av5 });
          if (rbY) Object.assign(c, { symsRb, rb: b.rb === undefined ? c.rb !== false : !!b.rb, r4: b.r4 === undefined ? c.r4 !== false : !!b.r4, r1: b.r1 === undefined ? c.r1 !== false : !!b.r1 });   // 🎗 沒解鎖的人改不到
          if (owner && [5000, 10000, 20000].includes(+b.avBars)) ST.xent.avBars = +b.avBars;   // 圖表 K 棒數（全站共用，只有擁有者能改）
          dirty = true; return send(res, 200, { ok: true });
        }
        if (op === 'rbStats') {                            // 🎗 Ribbon Trend 檢視勝率：歷史訊號達到任何 TP／停損的次數與勝率（達到 T1 以上＝贏，沒到 TP 就停損＝輸）
          if (!rbY) return send(res, 403, { error: 'Ribbon Trend 還在實測，要先輸入密碼' });
          const calc = arr => {
            const n = arr.length, live = arr.filter(s => s.st === 0 || !s.done).length;
            const flip = arr.filter(s => s.st === 2 && (s.hit || 0) === 0).length;   // 沒到任何 TP 就被反向翻轉取代（不分勝負）
            const tp = arr.filter(s => (s.hit || 0) >= 1).length, sl = arr.filter(s => s.st === -1 && (s.hit || 0) === 0).length;
            const hk = k => arr.filter(s => (s.hit || 0) >= k).length, dec = tp + sl;
            return { n, live, flip, tp, sl, dec, wr: dec ? +(tp / dec * 100).toFixed(1) : 0, t1: hk(1), t2: hk(2), t3: hk(3), t4: hk(4) };
          };
          const rb = ST.xent.sigs.filter(s => s.type === 'rb'), ts = rb.map(s => s.t || s.bt || 0).filter(Boolean);
          return send(res, 200, { all: calc(rb), r4: calc(rb.filter(s => s.pair === 'r4')), r1: calc(rb.filter(s => s.pair === 'r1')), total: rb.length, since: ts.length ? Math.min(...ts) : 0, cap: 600 });
        }
        if (op === 'rbUnlock') {                           // 🎗 Ribbon Trend 實測鎖：輸入擁有者設的密碼（5 次錯就等 15 分鐘）
          const k = 'rb:' + uid, pw = String(b.pw || '');
          if (rbY) return send(res, 200, { ok: true });
          if (!RL || !RL.hash) return send(res, 403, { error: 'Ribbon Trend 還在實測，目前沒有開放' });
          if (locked(k)) return send(res, 429, { error: '密碼錯太多次，請 15 分鐘後再試' });
          if (!pw || pw.length > 100 || !pwOk(RL, pw)) { failed(k); return send(res, 403, { error: '密碼不對' }); }
          FAILS.delete(k); c.rbV = RL.v; dirty = true; return send(res, 200, { ok: true });
        }
        if (op === 'rbLock') {                             // 擁有者：設定／更換密碼（換了之後大家要重新輸入）、全部開放／重新鎖上
          if (!owner) return send(res, 403, { error: '只有擁有者能設定' });
          const L = { ...(RL || { v: 0 }) };
          if (b.pw !== undefined) { const pw = String(b.pw); if (pw.length < 4 || pw.length > 100) return send(res, 400, { error: '密碼 4～100 個字' }); Object.assign(L, hashPw(pw), { v: (L.v || 0) + 1 }); }
          if (b.open !== undefined) L.open = !!b.open;
          ST.xent.rbLock = L; dirty = true; return send(res, 200, { ok: true });
        }
        const sys = XHK[b.sys] ? b.sys : 'crt', hf = XHK[sys];
        if (sys === 'rb' && !rbY) return send(res, 403, { error: 'Ribbon Trend 還在實測，要先輸入密碼' });   // 三套各自的 Webhook：crt＝hook（原本那個）、o8＝hook8、av＝hookAv
        if (op === 'hook') { const w = String(b.webhook || '').trim(); if (w && !/^https:\/\/(discord|discordapp)\.com\/api\/webhooks\//.test(w)) return send(res, 400, { error: '這不是 Discord Webhook 網址' }); c[hf] = w ? enc(w) : ''; dirty = true; return send(res, 200, { ok: true }); }
        if (op === 'test') { if (!c[hf]) return send(res, 400, { error: '還沒設定 Webhook' }); const r = await dcSend(`🔔 **額外進場｜${XNM[sys]}** 測試訊息：之後關注的幣出現${XNM[sys]}訊號，會傳到這個頻道`, { webhook: dec(c[hf]), ownName: true }, true); return r === false ? send(res, 400, { error: '傳送失敗，請確認網址' }) : send(res, 200, { ok: true }); }
        return send(res, 400, { error: '不認得的操作' });
      }
      if (u.pathname === '/api/sim') {                    // 🧪 模擬盤：切換、存入／提出模擬資金、重置
        if (!meU || !(admin || trialSim(meU))) return send(res, 403, { error: '只有管理員、擁有者和試用中的帳號可以用模擬盤' });
        const op = String(b.op || '');
        if (op === 'mode' && trialSim(meU) && !b.sim) return send(res, 400, { error: '試用期間只能用模擬盤，付費後就可以切換到實盤' });
        if (op === 'mode') { meU.sim = !!b.sim; dirty = true; if (meU.sim) ctx(meU.uid + '~sim'); log('切換模擬盤', meU.uid, meU.sim ? '模擬盤' : '實盤'); return send(res, 200, { ok: true, sim: meU.sim }); }
        if (!simOn) return send(res, 400, { error: '要先切到模擬盤' });
        const S = X.A.bx, a = simAcct(S);
        if (op === 'fund') {
          const amt = Math.round(+b.amount * 100) / 100;
          if (!Number.isFinite(amt) || !amt) return send(res, 400, { error: '請輸入金額' });
          if (amt > 0 && S.bal + amt > 1e7) return send(res, 400, { error: '模擬資金最多 1000 萬 U' });
          if (amt < 0 && -amt > Math.max(0, a.avail) + 1e-9) return send(res, 400, { error: `最多只能提出可用的 ${Math.max(0, a.avail).toFixed(2)}U（持倉用掉的保證金不能提）` });
          S.bal += amt; dirty = true; touchLT(X); return send(res, 200, { ok: true, bal: S.bal });
        }
        if (op === 'reset') {
          if (ltOpenTrades(X).length || S.pos.length) return send(res, 400, { error: '模擬盤還有持倉，請先平倉再重置' });
          const L = X.A.lt; Object.assign(S, { bal: 0, pos: [], hist: [], ord: [] }); X.A.ltTrades = []; Object.assign(L, { on: false, sp: false, budget: 0, spBudget: 0, startCap: 0, startAt: 0, wd: 0, spWd: 0, spStartAt: 0, dayHit: '', spDayHit: '' });
          X.LT.pause = null; dirty = true; touchLT(X); return send(res, 200, { ok: true });
        }
        return send(res, 400, { error: '不認得的操作' });
      }
      if (u.pathname === '/api/chartcfg') {              // 🕯 K 線圖設定跨裝置同步（同一個帳號：設定、指標、繪圖、Pine 腳本）
        const uid = (me ? me.uid : ownerUid()).replace(/~sim$/, ''), C = ST.charts || (ST.charts = {});
        if (String(b.op || 'get') === 'set') { const data = b.data && typeof b.data === 'object' ? b.data : {}, raw = JSON.stringify(data); if (raw.length > 4e6) return send(res, 413, { error: '圖表資料太大（超過 4MB），請換小一點的桌布圖片' });
          C[uid] = { at: Date.now(), dev: String(b.dev || '').slice(0, 40), data }; dirty = true; return send(res, 200, { ok: true, at: C[uid].at }); }
        const c = C[uid]; if (b.since && c && c.at <= +b.since) return send(res, 200, { at: c.at, same: true });
        return send(res, 200, c ? { at: c.at, dev: c.dev, data: c.data } : { at: 0 });
      }
      // 🧩 型態雷達：追蹤中、最近結束、統計（只顯示，不下單）
      if (u.pathname === '/api/pat') return send(res, 200, patView(b.nh));
      if (u.pathname === '/api/chartlock') {             // 🔒 K 線圖／Ultron AI 暫時鎖住：輸入密碼才能打開（擁有者設定密碼；which＝'ultron' 是 Ultron AI 的鎖，密碼分開）
        const LK = b.which === 'ultron' ? 'ultLock' : 'chartLock';
        const L = ST[LK] || (ST[LK] = { on: true, salt: '', hash: '' }), op = String(b.op || 'status'), ip = ipOf(req);
        if (b.which === 'ultron' && op !== 'set') return send(res, 200, { ok: true, on: false, hasPw: !!L.hash, owner: !!owner });   // 🔓 2026-12-26 擁有者要求：Ultron AI／型態雷達開放給所有用戶（舊版網頁問鎖的狀態也回「沒鎖」）
        if (op === 'status') return send(res, 200, { on: !!L.on, hasPw: !!L.hash, owner: !!owner });
        if (op === 'unlock') { if (!L.on) return send(res, 200, { ok: true }); if (!L.hash) return send(res, 400, { error: '擁有者還沒設定解鎖密碼' }); if (locked(ip)) return send(res, 429, { error: '錯太多次了，請稍後再試' });
          if (!pwOk(L, String(b.pw || ''))) { failed(ip); return send(res, 401, { error: '密碼不對' }); } return send(res, 200, { ok: true }); }
        if (!owner) return send(res, 403, { error: '只有擁有者可以設定圖表鎖' });
        if (op === 'set') { if (b.pw != null) { const pw = String(b.pw); if (pw.length < 4) return send(res, 400, { error: '密碼至少 4 個字' }); Object.assign(L, hashPw(pw)); } if (typeof b.on === 'boolean') L.on = b.on; dirty = true; return send(res, 200, { ok: true, on: L.on, hasPw: !!L.hash }); }
        return send(res, 400, { error: '不認得的操作' });
      }
      if (u.pathname === '/api/gold') {                  // 🥇 黃金策略：只有擁有者＋密碼解鎖（全站閘門已擋非擁有者）
        if (!owner) return send(res, 403, { error: '只有擁有者可以用' });
        const g = goldInit(), L = ST.goldLock || (ST.goldLock = { on: true, salt: '', hash: '' }), op = String(b.op || 'status'), ip = ipOf(req), uk = me ? me.uid : 'o';
        const unlocked = () => !L.on || !L.hash || !!GOLD.unlock[uk];
        if (op === 'unlock') {
          if (!L.on || !L.hash) return send(res, 200, { ok: true });
          if (locked(ip)) return send(res, 429, { error: '錯太多次了，請稍後再試' });
          if (!pwOk(L, String(b.pw || ''))) { failed(ip); return send(res, 401, { error: '密碼不對' }); }
          GOLD.unlock[uk] = 1; return send(res, 200, { ok: true });
        }
        if (op === 'lockstatus') return send(res, 200, { on: !!L.on, hasPw: !!L.hash, unlocked: unlocked() });
        if (op === 'setpw') { if (b.pw != null) { const pw = String(b.pw); if (pw.length < 4) return send(res, 400, { error: '密碼至少 4 個字' }); Object.assign(L, hashPw(pw)); } if (typeof b.on === 'boolean') L.on = b.on; dirty = true; return send(res, 200, { ok: true, on: L.on, hasPw: !!L.hash }); }
        if (L.on && L.hash && !unlocked()) return send(res, 403, { error: '還沒解鎖黃金策略', locked: true, hasPw: !!L.hash });
        if (op === 'status') return send(res, 200, goldView());
        if (op === 'set') {
          if (b.pct !== undefined) g.pct = Math.max(0.1, Math.min(15, +b.pct || 1.5));
          if (b.swingL !== undefined) g.swingL = Math.max(1, Math.min(6, Math.round(+b.swingL || 2)));
          if (b.on !== undefined) g.on = !!b.on;
          dirty = true; return send(res, 200, goldView());
        }
        if (op === 'reset') { g.trades = []; g.setups = []; dirty = true; return send(res, 200, goldView()); }
        return send(res, 400, { error: '不認得的操作' });
      }
      if (u.pathname === '/api/srx') {                   // 🔮 仙人指路：解鎖、自己的資金/風控設定；擁有者設密碼、排除名單、掃描範圍
        const S = srxInit(), Xu = X, uid = X.uid, C = Xu.A.lt, op = String(b.op || 'get'), ip = ipOf(req), hasPw = !!(S.pass && S.pass.hash);   // ⚠️ 用這次請求的 X（模擬盤模式會是 uid~sim）：設定要寫到正確的帳號，不能寫到實盤
        if (op === 'unlock') {
          if (srxUnlocked(uid)) return send(res, 200, { ok: true });
          if (!hasPw) return send(res, 400, { error: '擁有者還沒設定仙人指路的解鎖密碼' });
          if (locked(ip)) return send(res, 429, { error: '錯太多次了，請稍後再試' });
          if (!pwOk(S.pass, String(b.pw || ''))) { failed(ip); return send(res, 401, { error: '密碼不對' }); }
          S.unlock[String(uid).replace(/~sim$/, '')] = 1; dirty = true; return send(res, 200, { ok: true, srx: srxView(Xu, !!owner) });
        }
        if (!srxUnlocked(uid)) return send(res, 403, { error: '還沒解鎖仙人指路', locked: true, hasPw });
        if (op === 'get') return send(res, 200, srxView(Xu, !!owner));
        if (op === 'wait') {                             // ⏳ 等待中的訊號：圖表＋預計進場／止損／止盈
          const sym = String(b.sym || '').toUpperCase(), cfg = b.cfg === 'A' ? 'A' : 'B', cs = S.st && S.st[sym] && S.st[sym][cfg];
          if (!/^[A-Z0-9]{2,20}$/.test(sym)) return send(res, 400, { error: '參數不對' });
          if (!cs || !cs.dir || cs.done) return send(res, 200, { gone: true });
          if (!csRate('srxw:' + uid, 40)) return send(res, 429, { error: '請求太頻繁，請稍等一下' });
          try { return send(res, 200, await srxWaitInfo(sym, cfg, cs, srxSlmOf(C))); } catch (e) { return send(res, 502, { error: e.message }); }
        }
        if (op === 'set') {                              // 自己的資金與風控
          if (b.on !== undefined) C.srxOn = !!b.on;
          if (b.max !== undefined) C.srxMax = (b.max === null || b.max === '') ? null : Math.max(0, +b.max || 0);
          if (b.unit !== undefined) C.srxUnit = b.unit === 'pct' ? 'pct' : 'U';
          if (b.cap !== undefined) C.srxCap = Math.max(0, +b.cap || 0);
          if (b.maxOpen !== undefined) C.srxMaxOpen = Math.max(0, Math.min(50, Math.round(+b.maxOpen || 0)));
          if (b.tpCut !== undefined) C.srxTpCut = (b.tpCut === null || b.tpCut === '') ? null : Math.max(0, Math.min(100, Math.round(+b.tpCut || 0)));
          if (b.a !== undefined) C.srxA = !!b.a;
          if (b.b !== undefined) C.srxB = !!b.b;
          if (b.slm !== undefined) C.srxSlm = b.slm === 'k8' ? 'k8' : '06';   // 🔮 止損：守 0.6／K8 影線（只影響之後新開的單）
          if (b.hold !== undefined) C.srxHold = (b.hold === null || b.hold === '') ? null : Math.max(1, Math.min(2000, Math.round(+b.hold || 0)));
          if (C.srxOn && !(C.srxMax > 0)) { C.srxOn = false; touchLT(Xu); return send(res, 400, { error: '要先設定「每筆最多虧多少」才能開啟', srx: srxView(Xu, !!owner) }); }
          if (C.srxOn && C.srxA === false && C.srxB === false) { C.srxOn = false; touchLT(Xu); return send(res, 400, { error: 'Config A／B 至少要開一個才能啟用', srx: srxView(Xu, !!owner) }); }
          touchLT(Xu); dirty = true; return send(res, 200, { ok: true, srx: srxView(Xu, !!owner) });
        }
        if (!owner) return send(res, 403, { error: '這個設定只有擁有者可以改' });
        if (op === 'setpw') { const pw = String(b.pw || ''); if (pw.length < 4) return send(res, 400, { error: '密碼至少 4 個字' }); S.pass = hashPw(pw); dirty = true; return send(res, 200, { ok: true, hasPw: true }); }
        if (op === 'excl') {
          if (Array.isArray(b.excl)) S.excl = [...new Set(b.excl.map(x => String(x).toUpperCase().replace(/[^A-Z0-9]/g, '').replace(/USDT$/, '')).filter(Boolean))].slice(0, 200);
          if (b.uniN !== undefined) S.uniN = Math.max(1, Math.min(300, Math.round(+b.uniN || 60)));
          if (b.minQv !== undefined) S.minQv = Math.max(0, +b.minQv || 0);
          if (b.bxOnly !== undefined) S.bxOnly = !!b.bxOnly;   // ➕ 加入只在 Bitunix 上架的幣
          dirty = true; return send(res, 200, { ok: true, admin: srxAdminView(S) });
        }
        if (op === 'reset') { S.unlock = {}; dirty = true; return send(res, 200, { ok: true }); }   // 讓所有人重新輸入密碼
        return send(res, 400, { error: '不認得的操作' });
      }
      if (u.pathname === '/api/bill') {                  // 💳 自己的方案：查狀態、算價格、開付款單、自己認領、查付款
        const usr = me || ST.users.find(x => x.uid === ownerUid()), B = BL(), op = String(b.op || 'me');
        if (op === 'quote') { const q = billPrice(b.code, b.m); if (b.code && !q.code) return send(res, 400, { error: '邀請碼不對' }); return send(res, 200, q); }
        if (op === 'order') {
          if (!B.on) return send(res, 400, { error: '目前沒有開放收費' }); if (!B.addr) return send(res, 400, { error: '擁有者還沒設定收款地址' });
          if (billFree(usr.uid)) return send(res, 400, { error: '你是免費帳號，不用付費' });
          { const le = legalCheck(B, b); if (le === 'TERMS_CHANGED') return send(res, 409, { error: '服務條款剛更新了，請重新閱讀並勾選後再產生付款單', termsChanged: true }); if (le) return send(res, 400, { error: le }); }
          if (b.code && !billPrice(b.code, b.m).code) return send(res, 400, { error: '邀請碼不對' });
          const rto = String(b.refundTo || '').trim(); if (!TRON_RE.test(rto)) return send(res, 400, { error: '請填退款地址（USDT TRC20，T 開頭、34 個英數字）：從交易所付款的話，要填你在交易所的「充值地址」' }); if (rto === B.addr) return send(res, 400, { error: '退款地址不能填我們的收款地址：請填你自己的錢包地址，或你在交易所的充值地址' }); const rv = rfVia(b); if (!rv) return send(res, 400, { error: '請選退款地址是「錢包」還是「交易所」，並填是哪一個錢包／哪一家交易所' });
          usr.refundTo = rto; Object.assign(usr, rv);   // 記住，下次續費自動帶入
          usr.termsAt = Date.now(); usr.termsVer = B.termsVer; const o = billOrder(usr.uid, b.code, b.m); o.refundTo = rto; Object.assign(o, rv); o.agreeAt = usr.termsAt; o.termsVer = B.termsVer; o.acks = LEGAL.acks.length; return send(res, 200, { order: o });
        }
        if (op === 'cancel') { const o = B.orders.find(x => x.id === String(b.id) && x.uid === usr.uid && x.status === 'pending'); if (o) { o.status = 'cancel'; dirty = true; } return send(res, 200, { ok: true }); }
        if (op === 'cancelReq') {                        // ↩️ 付款後 7 天內申請解約退款（服務條款第 6 條）
          const o = B.orders.find(x => x.id === String(b.id || '') && x.uid === usr.uid); if (!o || o.status !== 'paid') return send(res, 404, { error: '找不到這筆付款' });
          if (Date.now() - (o.paidAt || o.at) > 7 * DAYMS) return send(res, 400, { error: '已經超過付款後 7 天，請看服務條款第 7 條，或寄信聯絡我們' });
          const to = String(b.to || '').trim(); if (to && !TRON_RE.test(to)) return send(res, 400, { error: '退款地址格式不對：TRON 地址是 T 開頭、34 個英數字' }); if (to && to === B.addr) return send(res, 400, { error: '退款地址不能填我們的收款地址' });
          const e = billCancel(o, 'user', 0, to); if (e) return send(res, 400, { error: e });
          log('申請 7 天內退款', usr.uid, o.amount, to ? '指定地址' : '原付款錢包'); return send(res, 200, { ok: true, msg: `已收到退款申請，${o.amount} USDT 會在 15 天內全額退回到 ${to || o.refundTo || o.from}${to || o.refundTo ? '' : '（你當初付款的錢包）'}。退款完成後，這筆付款的使用期間會取消。` });
        }
        if (op === 'refundTo') {                           // ↩️ 退款完成前，用戶可以改退款地址（例如當初從交易所提領付款，要退到自己的交易所充值地址）
          const r = B.refunds.find(x => x.id === String(b.id || '') && x.uid === usr.uid && x.status === 'todo'); if (!r) return send(res, 404, { error: '找不到這筆待退款（可能已經退款完成了）' });
          const to = String(b.to || '').trim(); if (!TRON_RE.test(to)) return send(res, 400, { error: '地址格式不對：TRON 地址是 T 開頭、34 個英數字' }); if (to === B.addr) return send(res, 400, { error: '退款地址不能填我們的收款地址' });
          r.to = to === r.from ? undefined : to; r.toAt = Date.now(); { const rv = rfVia(b); r.toKind = rv ? rv.refundKind : undefined; r.toVia = rv ? rv.refundVia : undefined; } dirty = true;
          dcX(ctx(ownerUid()), `↩️ **退款地址改了**：${usr.uid} 的 ${r.amount} USDT → ${rToTxt(r)}`); log('改退款地址', usr.uid, r.id);
          return send(res, 200, { ok: true, to: rTo(r) });
        }
        if (op === 'claim') {
          const tx = String(b.tx || '').trim().toLowerCase().replace(/^.*transaction\//, '').replace(/[^0-9a-f]/g, '');
          if (!/^[0-9a-f]{64}$/.test(tx)) return send(res, 400, { error: '交易編號應該是 64 個英數字（可以直接貼 Tronscan 的連結）' });
          if (!mailAllow('claim:' + usr.uid, 10)) return send(res, 429, { error: '查太多次了，請一小時後再試' });
          try { const r = await billClaim(usr, tx); return send(res, r.error ? 400 : 200, r); } catch (e) { return send(res, 502, { error: '查詢區塊鏈失敗，請稍後再試' }); }
        }
        if (op === 'poll' && Date.now() - B.scan.at > 20000) await billScan(false).catch(() => {});
        const st = billState(usr);
        return send(res, 200, { on: B.on, price: B.price, days: B.days, addr: B.addr, orderHours: B.orderHours, plans: B.plans.map(p => ({ ...p, price: billPrice('', p.m).price })), terms: B.terms, termsAt: usr.termsAt || 0, termsVerMine: usr.termsVer || '', ...legalOut(B),
          state: { ...st, paidUntil: usr.paidUntil || 0, trialEnd: usr.trialEnd || 0 }, refundTo: usr.refundTo || '', refundKind: usr.refundKind || '', refundVia: usr.refundVia || '', orders: B.orders.filter(o => o.uid === usr.uid).slice(0, 20).map(o => { const { newAcct, otok, ...r } = o; return r; }), refunds: B.refunds.filter(r => r.uid === usr.uid).slice(0, 20),
          scan: { at: B.scan.at, err: B.scan.err ? '查詢區塊鏈失敗，稍後會再試' : '' }, owner: !!owner });
      }
      if (u.pathname === '/api/bill/admin') {            // 💳 繳費後台（擁有者）
        if (!owner) return send(res, 403, { error: '只有擁有者可以用繳費後台' });
        const B = BL(), op = String(b.op || 'get'), now = Date.now();
        if (op === 'set') {
          const v = b.cfg || {};
          if (v.addr !== undefined) { const a = String(v.addr).trim(); if (a && !/^T[1-9A-HJ-NP-Za-km-z]{33}$/.test(a)) return send(res, 400, { error: '這不是 TRON（TRC20）地址，應該是 T 開頭、34 個字' }); B.addr = a; }
          if (v.price !== undefined) { const x = +v.price; if (!(x > 0 && x <= 100000)) return send(res, 400, { error: '月費要大於 0' }); B.price = Math.round(x * 100) / 100; }
          if (Array.isArray(v.plans)) { const P = v.plans.map(p => ({ m: Math.round(+p.m), pct: Math.max(0, Math.min(90, Math.round(+p.pct * 10) / 10 || 0)) })).filter(p => [1, 3, 6, 12].includes(p.m)); if (!P.some(p => p.m === 1)) P.unshift({ m: 1, pct: 0 }); B.plans = [...new Map(P.map(p => [p.m, p])).values()].sort((a, c) => a.m - c.m); }
          if (typeof v.terms === 'string') { const t = v.terms.slice(0, 20000) || DEF_TERMS; if (t !== B.terms) { const d = new Date(Date.now() + 8 * HOUR).toISOString().slice(0, 10); let ver = d, k = 2; while ((B.termsHist || []).some(h => h.ver === ver)) ver = `${d}-${k++}`; B.terms = t; B.termsVer = ver; (B.termsHist = B.termsHist || []).push({ ver, at: Date.now(), text: t }); } }   // 改條款＝新版本，舊版留著
          for (const k of ['delDays', 'graceDays']) if (v[k] !== undefined) { const x = Math.round(+v[k]); if (!(x >= 0 && x <= 365)) return send(res, 400, { error: '天數要在 0～365' }); B[k] = x; }
          if (typeof v.on === 'boolean' && v.on !== B.on) {
            if (v.on && !B.addr) return send(res, 400, { error: '請先設定收款地址，再打開收費' });
            B.on = v.on; if (v.on) {                    // 打開收費：還沒有付款紀錄的人給寬限期
              B.onAt = now;
              for (const usr of ST.users) if (!billFree(usr.uid) && !(usr.paidUntil > now) && !(usr.trialEnd > now)) { usr.paidUntil = now + B.graceDays * DAYMS; if (ST.accts[usr.uid]) dcX(ctx(usr.uid), `💳 **網站開始收月費**：每月 ${B.price} USDT（${SP_ONLY ? '🗡 特級交易' : '含一般交易＋特級交易'}）。你有 ${B.graceDays} 天寬限期，到 ${tw(usr.paidUntil)} 前到「☰ 選單 → 💳 方案與繳費」付款，交易就不會中斷。`); }
            }
          }
          dirty = true; return send(res, 200, { ok: true });
        }
        if (op === 'codes') {
          const L = (Array.isArray(b.codes) ? b.codes : []).map(c => ({ code: String(c.code || '').trim().toUpperCase().replace(/[^A-Z0-9_-]/g, '').slice(0, 20), pct: Math.max(0, Math.min(100, Math.round(+c.pct * 10) / 10 || 0)), note: String(c.note || '').slice(0, 60), on: c.on !== false, n: +c.n || 0 })).filter(c => c.code);
          if (new Set(L.map(c => c.code)).size !== L.length) return send(res, 400, { error: '邀請碼不能重複' });
          for (const c of L) { const o = B.codes.find(x => x.code === c.code); if (o) c.n = o.n || 0; } B.codes = L; dirty = true; return send(res, 200, { ok: true });
        }
        if (op === 'free') { B.free = [...new Set((Array.isArray(b.free) ? b.free : []).map(x => String(x).trim()).filter(x => /^\d{4,20}$/.test(x)))]; for (const uid of B.free) { const usr = ST.users.find(x => x.uid === uid); if (usr) usr.billLock = false; } dirty = true; return send(res, 200, { ok: true }); }
        if (op === 'days') { const usr = ST.users.find(x => x.uid === String(b.uid)); if (!usr) return send(res, 404, { error: '找不到帳號' }); const d = Math.round(+b.days); if (!d || Math.abs(d) > 3650) return send(res, 400, { error: '天數不對' }); usr.paidUntil = Math.max(now, usr.paidUntil || 0) + d * DAYMS; usr.billLock = usr.paidUntil <= now; usr.billRem = ''; dirty = true; dcX(ctx(ownerUid()), `💳 手動調整 ${usr.uid} 的方案 ${d > 0 ? '+' : ''}${d} 天，到期 ${tw(usr.paidUntil)}`); return send(res, 200, { ok: true }); }
        if (op === 'pay') { const o = B.orders.find(x => x.id === String(b.id)); if (!o || o.status === 'paid') return send(res, 400, { error: '找不到這張單，或已經付過了' }); billApply(o, String(b.tx || ''), 'manual'); return send(res, 200, { ok: true }); }
        if (op === 'assign') { const m = B.unmatched.find(x => x.tx === String(b.tx)); const usr = ST.users.find(x => x.uid === String(b.uid)); if (!m || !usr) return send(res, 404, { error: '找不到這筆轉帳或帳號' }); const o = { id: crypto.randomBytes(6).toString('hex'), uid: usr.uid, addr: m.addr || B.addr, m: 1, base: B.price, pct: 0, code: '', micro: Math.round(+m.amount * 1e6), amount: m.amount, at: m.at, exp: m.at, status: 'pending', days: Math.max(1, Math.round(+b.days || B.days)) }; B.orders.unshift(o); billApply(o, m.tx, 'manual', m.from); B.unmatched = B.unmatched.filter(x => x !== m); return send(res, 200, { ok: true }); }
        if (op === 'dismiss') { B.unmatched = B.unmatched.filter(x => x.tx !== String(b.tx)); dirty = true; return send(res, 200, { ok: true }); }
        if (op === 'refund') { const m = B.unmatched.find(x => x.tx === String(b.tx)); if (!m) return send(res, 404, { error: '找不到這筆轉帳' }); billRefund({ tx: m.tx, from: m.from, amount: m.amount, uid: String(b.uid || ''), addr: m.addr || B.addr, at: m.at, why: '擁有者決定退款' }); B.unmatched = B.unmatched.filter(x => x !== m); return send(res, 200, { ok: true }); }
        if (op === 'refundTo') { const r = B.refunds.find(x => x.id === String(b.id) && x.status === 'todo'); if (!r) return send(res, 404, { error: '找不到這筆待退款' }); const to = String(b.to || '').trim(); if (!TRON_RE.test(to)) return send(res, 400, { error: '地址格式不對：TRON 地址是 T 開頭、34 個英數字' }); if (to === B.addr) return send(res, 400, { error: '退款地址不能填我們的收款地址' }); r.to = to === r.from ? undefined : to; r.toAt = Date.now(); { const rv = rfVia(b); r.toKind = rv ? rv.refundKind : undefined; r.toVia = rv ? rv.refundVia : undefined; } dirty = true; return send(res, 200, { ok: true }); }   // 👑 擁有者幫用戶改退款地址
        if (op === 'cancelPaid') { const to = String(b.to || '').trim(); if (to && !TRON_RE.test(to)) return send(res, 400, { error: '退款地址格式不對' }); const o = B.orders.find(x => x.id === String(b.id || '')); const e = billCancel(o, 'owner', +b.amount || 0, to); if (e) return send(res, 400, { error: e }); log('擁有者辦理退款', o.uid, b.amount || o.amount); return send(res, 200, { ok: true }); }
        if (op === 'refundDone') { const r = B.refunds.find(x => x.id === String(b.id) && x.status === 'todo'); if (!r) return send(res, 404, { error: '找不到這筆待退款' }); billRefundDone(r, String(b.tx || '').trim(), 'manual'); return send(res, 200, { ok: true }); }
        if (op === 'refundSkip') { const r = B.refunds.find(x => x.id === String(b.id) && x.status === 'todo'); if (!r) return send(res, 404, { error: '找不到這筆待退款' }); r.status = 'skip'; r.doneAt = Date.now(); r.note = String(b.note || '').slice(0, 100); dirty = true; return send(res, 200, { ok: true }); }
        if (op === 'scan') { await billScan(true); }
        const users = ST.users.map(x => { const st = billState(x), paid = B.orders.filter(o => o.uid === x.uid && o.status === 'paid'); return { uid: x.uid, role: x.role, owner: x.uid === ownerUid(), free: billFree(x.uid), st: st.st, paidUntil: x.paidUntil || 0, trialEnd: x.trialEnd || 0, total: +paid.reduce((a, o) => a + +o.amount, 0).toFixed(4), n: paid.length }; });
        const who = uid => { const usr = ST.users.find(x => x.uid === uid), o = B.orders.find(x => x.uid === uid && x.newAcct), g = (B.gone || []).find(x => x.uid === uid); return { email: usr && usr.bind ? usr.bind.email : o ? o.newAcct.email : g ? g.email : '', phone: usr && usr.bind ? usr.bind.phone : o ? o.newAcct.phone : '' }; };
        const ledger = [];                               // 📒 收款紀錄：每一筆收到的錢（開通的、退回的），附付款錢包、退款、聯絡資料
        for (const o of B.orders.filter(x => x.status === 'paid')) { const rf = B.refunds.filter(r => r.orderId === o.id || (o.tx && r.tx === o.tx)); ledger.push({ type: 'paid', at: o.paidAt || o.at, uid: o.uid, from: o.from || '', amount: o.amount, m: o.m || 1, code: o.code || '', pct: o.pct || 0, how: o.how || '', tx: o.tx || '', isNew: !!o.newAcct, refunds: rf.map(r => ({ amount: r.amount, to: rTo(r), status: r.status, outTx: r.outTx || '', why: r.why || '' })), ...who(o.uid) }); }
        for (const r of B.refunds.filter(x => !B.orders.some(o => o.status === 'paid' && (o.id === x.orderId || (o.tx && o.tx === x.tx))))) ledger.push({ type: 'refund', at: r.at, uid: r.uid || '', from: r.from, amount: r.amount, m: 0, code: '', pct: 0, how: '', tx: r.tx, isNew: false, refunds: [{ amount: r.amount, to: rTo(r), status: r.status, outTx: r.outTx || '', why: r.why || '' }], ...(r.uid ? who(r.uid) : { email: '', phone: '' }) });
        ledger.sort((x, y) => y.at - x.at);
        let baks = []; try { baks = fs.readdirSync(BAK_DIR).filter(f => f.startsWith('state-')).sort().reverse().slice(0, 5); } catch (e) {}
        return send(res, 200, { cfg: { on: B.on, onAt: B.onAt, price: B.price, days: B.days, addr: B.addr, delDays: B.delDays, graceDays: B.graceDays, orderHours: B.orderHours, plans: B.plans, terms: B.terms, termsVer: B.termsVer, termsN: (B.termsHist || []).length, tgKey: !!process.env.TRONGRID_KEY, mail: mailOn(), baks }, codes: B.codes, free: B.free, users, ledger, orders: B.orders.slice(0, 200).map(o => { const { newAcct, otok, ...r } = o; return { ...r, isNew: !!newAcct, email: newAcct ? maskMail(newAcct.email) : '' }; }), unmatched: B.unmatched, refunds: B.refunds.slice(0, 200), gone: (B.gone || []).slice(0, 100), scan: B.scan,
          income: { all: +B.orders.filter(o => o.status === 'paid').reduce((a, o) => a + +o.amount, 0).toFixed(2), m30: +B.orders.filter(o => o.status === 'paid' && now - o.paidAt < 30 * DAYMS).reduce((a, o) => a + +o.amount, 0).toFixed(2) } });
      }
      if (u.pathname === '/api/trial') {                 // 🧪 後台：試用申請（擁有者、管理員）
        const op = String(b.op || 'list'), r = ST.trials.find(x => x.id === String(b.id || '')), by = me ? me.uid : ownerUid();
        if (op === 'list') return send(res, 200, { days: TRIAL_DAYS, list: ST.trials.map(x => ({ ...trialOut(x), dups: trialDups(x) })) });
        if (!r) return send(res, 404, { error: '找不到這筆申請' });
        if (op === 'approve') {
          if (r.status !== 'pending') return send(res, 400, { error: '這筆申請不是「等開通」狀態' });
          const err = trialActivate(r, by); if (err) return send(res, 400, { error: err });
          return send(res, 200, { ok: true });
        }
        if (op === 'reject') { if (r.status !== 'pending') return send(res, 400, { error: '只能拒絕「等開通」的申請' }); Object.assign(r, { status: 'rejected', note: String(b.note || '').slice(0, 200), endedAt: Date.now(), approvedBy: by }); dirty = true; return send(res, 200, { ok: true }); }
        if (op === 'extend') { if (r.status !== 'active') return send(res, 400, { error: '只能延長試用中的帳號' }); const d = Math.max(1, Math.min(30, Math.round(+b.days || 7))); r.expireAt += d * 24 * HOUR; r.ext = (r.ext || 0) + d; const usr = ST.users.find(x => x.uid === r.uid); if (usr) usr.trialEnd = r.expireAt; dirty = true; return send(res, 200, { ok: true }); }
        if (op === 'end') { if (r.status !== 'active') return send(res, 400, { error: '只能結束試用中的帳號' }); r.expireAt = Date.now(); r.note = `提早結束（${by}）`; dirty = true; return send(res, 200, { ok: true, msg: '一分鐘內會停止交易、平倉，平完刪除帳號' }); }
        return send(res, 400, { error: '不認得的操作' });
      }
      if (u.pathname === '/api/users') {               // 後台：新增帳號／改密碼／改權限
        if (!validUid(b.uid)) return send(res, 400, { error: 'UID 應該是 4～20 位數字' });
        let usr = ST.users.find(x => x.uid === String(b.uid));
        const isNew = !usr, self = !!(me && usr && usr.uid === me.uid);
        if (usr && usr.uid === ownerUid() && !owner) return send(res, 403, { error: '不能修改擁有者帳號' });
        if (!isNew && b.password && !self && !owner) return send(res, 403, { error: '只有擁有者可以改別人的密碼（灰色管理員只能幫新帳號設定密碼）' });
        if (b.role && usr && usr.uid === ownerUid() && b.role !== 'admin') return send(res, 400, { error: '擁有者帳號一定是管理員；要換擁有者請用「轉讓擁有者」' });
        if (!usr) { if (!validPw(b.password)) return send(res, 400, { error: '新帳號要設定密碼，至少 8 個字' }); usr = { uid: String(b.uid), role: 'viewer', created: Date.now() }; ST.users.push(usr); }
        if (b.password) { if (!validPw(b.password)) return send(res, 400, { error: '密碼至少 8 個字' }); Object.assign(usr, hashPw(b.password)); ST.sessions = ST.sessions.filter(s => s.uid !== usr.uid || (me && s.uid === me.uid)); }
        if (b.unbind) { delete usr.bind; ST.sessions = ST.sessions.filter(s => s.uid !== usr.uid); }   // 重設綁定：對方下次登入要重新綁定
        if (b.role === 'admin' || b.role === 'viewer') {
          if (b.role === 'viewer' && usr.uid === ownerUid()) return send(res, 400, { error: '擁有者帳號一定是管理員' });
          if (b.role === 'viewer' && usr.role === 'admin' && ST.users.filter(x => x.role === 'admin').length <= 1) return send(res, 400, { error: '至少要留一個管理員' });
          usr.role = b.role;
        }
        if (typeof b.note === 'string') {                // 📝 備註：只有管理員看得到；擁有者的備註只有擁有者能改（上面已經擋了）
          usr.note = b.note.normalize('NFC').replace(/[\u0000-\u001f]/g, ' ').trim().slice(0, 200);
          usr.noteAt = Date.now(); usr.noteBy = me ? me.uid : '管理金鑰';
        }
        if (typeof b.via === 'string') {                 // 👑 擁有者指定／更改邀請人（擁有者可以改，不受「綁過不能改」限制；管理員不行）
          if (!owner) return send(res, 403, { error: '只有擁有者可以指定邀請人' });
          const vid = b.via.trim();
          if (vid && !REF().refs.some(x => x.id === vid)) return send(res, 400, { error: '找不到這個邀請人' });
          usr.ref = usr.ref || { st: 'ok', at: Date.now(), by: '擁有者指定' };
          usr.ref.via = vid; usr.ref.viaAt = Date.now(); usr.ref.viaBy = me ? me.uid : '管理金鑰';
          log('擁有者指定邀請人', usr.uid, '→', vid || '（清除）');
        }
        dirty = true; return send(res, 200, { ok: true });
      }
      if (u.pathname === '/api/bind') {
        if (!me) return send(res, 400, { error: '用管理金鑰登入不需要綁定' });
        if (!needBind(me)) return send(res, 400, { error: '這個帳號已經綁定過了，要更換請找管理員重設' });
        const phone = normPhone(b.phone);
        if (!phone) return send(res, 400, { error: '手機號碼格式不對（台灣手機請填 09 開頭的 10 碼，其他國家請加 + 和國碼）' });
        const cid = gClient(); let email = '', google = false;
        if (cid) {
          if (!b.credential) return send(res, 400, { error: '請按「使用 Google 帳號登入」驗證信箱' });
          email = await googleEmail(String(b.credential), cid); google = true;
          if (!email) return send(res, 400, { error: 'Google 驗證失敗，請重新按一次 Google 按鈕' });
        } else {
          email = String(b.email || '').trim().toLowerCase();
          if (!/^[a-z0-9.+_-]{1,64}@(gmail|googlemail)\.com$/.test(email)) return send(res, 400, { error: '請輸入 Google 信箱（@gmail.com）' });
        }
        const dup = ST.users.find(x => x !== me && x.bind && (x.bind.email === email || x.bind.phone === phone));
        if (dup) return send(res, 400, { error: dup.bind.email === email ? '這個 Google 信箱已經綁定別的帳號了' : '這支手機號碼已經綁定別的帳號了' });
        me.bind = { email, phone, google, at: Date.now() }; dirty = true;
        log('帳號綁定', me.uid, email, google ? '（Google 驗證）' : '（手動輸入）');
        return send(res, 200, { ok: true, bind: bindOut(me) });
      }
      if (u.pathname === '/api/btcstat') {             // 📈 擁有者：統計 BTC 急漲急跌（背景跑，大約 1～2 分鐘）
        if (BSTAT.busy) return send(res, 400, { error: '還在統計中' });
        btcStat(Math.min(180, Math.max(7, +b.days || 90)));
        return send(res, 200, { ok: true });
      }
      if (u.pathname === '/api/users/lt') {            // 👑 擁有者在帳號管理後台：幫某個帳號開始／暫停自動交易
        const usr = ST.users.find(x => x.uid === String(b.uid || '')); if (!usr) return send(res, 404, { error: '找不到這個帳號' });
        if (typeof b.on !== 'boolean' && typeof b.sp !== 'boolean' && typeof b.srx !== 'boolean') return send(res, 400, { error: '要指定開始或暫停' });
        const XA = ctx(usr.uid);
        if (typeof b.srx === 'boolean') {               // 🔮 幫他開始／暫停仙人指路（檢查跟他自己在仙人指路設定按開啟一樣）
          const C = XA.A.lt;
          if (b.srx) {
            if (!srxUnlocked(usr.uid)) return send(res, 400, { error: `${usr.uid}：還沒開通仙人指路（要先輸入解鎖密碼）` });
            if (!hasKey(XA)) return send(res, 400, { error: `${usr.uid}：還沒設定 Bitunix API，不能開始交易` });
            if (!(C.srxMax > 0)) return send(res, 400, { error: `${usr.uid}：還沒設定仙人指路的「每筆最多虧」，要先設定才能開始` });
            if (C.srxA === false && C.srxB === false) return send(res, 400, { error: `${usr.uid}：仙人指路的 Config A／B 都關著，至少要開一個` });
          }
          if (!!C.srxOn !== b.srx) {
            C.srxOn = b.srx; touchLT(XA); dirty = true;
            dcX(XA, b.srx ? '🔮 **仙人指路已開始**（擁有者幫你開啟）' : '⏸ **仙人指路已暫停**（擁有者幫你暫停，已開的單照常管理）'); log(b.srx ? '擁有者幫帳號開始仙人指路' : '擁有者幫帳號暫停仙人指路', usr.uid);
          }
          return send(res, 200, { ok: true, srx: !!C.srxOn });
        }
        if (typeof b.sp === 'boolean') {                // 🗡 幫他開始／暫停特級交易（檢查跟他自己按開始一樣）
          const C = XA.A.lt;
          if (b.sp) { const err = spStartErr(XA); if (err) return send(res, 400, { error: `${usr.uid}：${err}` }); }
          C.spAllOff = false; C.rsSp = false;
          if (C.sp !== b.sp) {
            C.sp = b.sp; XA.LT.pause = b.sp ? null : { t: Date.now(), why: '擁有者幫你暫停特級交易' }; touchLT(XA);
            dcX(XA, b.sp ? '🗡 **特級交易已開始**（擁有者幫你開啟）' : '⏸ **特級交易已暫停**（擁有者幫你暫停，已開的單照常管理）'); log(b.sp ? '擁有者幫帳號開始特級交易' : '擁有者幫帳號暫停特級交易', usr.uid);
          }
          return send(res, 200, { ok: true, sp: C.sp });
        }
        if (SP_ONLY && b.on) return send(res, 400, { error: '這個版本只有 🗡 特級交易，沒有一般交易' });
        if (b.on && !hasKey(XA)) return send(res, 400, { error: `${usr.uid} 還沒設定 Bitunix API，不能開始交易` });
        XA.A.lt.allOff = false;
        if (XA.A.lt.on !== b.on) { XA.A.lt.on = b.on; if (!b.on) XA.LT.pause = { t: Date.now(), why: '擁有者幫你暫停' }; touchLT(XA); dcX(XA, b.on ? '▶️ **自動交易已開始**（擁有者幫你開啟）' : '⏸ **自動交易已暫停**（擁有者幫你暫停，已開的單照常管理）'); log(b.on ? '擁有者幫帳號開始交易' : '擁有者幫帳號暫停交易', usr.uid); }
        return send(res, 200, { ok: true, on: XA.A.lt.on });
      }
      if (u.pathname === '/api/lt/all') {             // 👑 擁有者：一鍵全部暫停／開始。「全部開始」只恢復被「全部暫停」停掉的帳號，在那之前就暫停的維持暫停
        if (typeof b.on !== 'boolean') return send(res, 400, { error: '要指定開始或暫停' });
        if (SP_ONLY && !b.sp && b.on) return send(res, 400, { error: '這個版本只有 🗡 特級交易，沒有一般交易' });
        const sp = !!b.sp, ON = sp ? 'sp' : 'on', MARK = sp ? 'spAllOff' : 'allOff', NM = sp ? '🗡 特級交易' : '自動交易';
        let n = 0, skip = 0, keep = 0;
        for (const XA of allX()) {
          const L = XA.A.lt;
          if (!b.on) {                                   // 全部暫停：只停有在跑的，並記下「是被擁有者一鍵暫停的」
            if (!L[ON]) continue;
            L[ON] = false; L[MARK] = true; XA.LT.pause = { t: Date.now(), why: `擁有者一鍵全部暫停${sp ? '特級交易' : ''}` }; touchLT(XA); n++;
            dcX(XA, `⏸ **${NM}已暫停**（擁有者一鍵暫停，已開的單照常管理）`);
            continue;
          }
          if (L[ON]) continue;
          if (!hasKey(XA) || (sp && !toolOkUid(XA.uid))) { if (L[MARK]) { L[MARK] = false; touchLT(XA); } skip++; continue; }   // 沒有 API（或沒有特級權限）：跳過
          if (!L[MARK]) { keep++; continue; }            // 在一鍵暫停之前就已經暫停：維持暫停
          L[ON] = true; L[MARK] = false; touchLT(XA); n++;
          dcX(XA, `▶️ **${NM}已恢復**（擁有者一鍵恢復）`);
        }
        log(b.on ? `一鍵恢復${sp ? '特級交易' : ''}` : `一鍵全部暫停${sp ? '特級交易' : ''}`, n, '個帳號', b.on ? `維持暫停 ${keep}` : '');
        return send(res, 200, { ok: true, n, skip, keep });
      }
      if (u.pathname === '/api/owner/transfer') {      // 👑 轉讓擁有者：一定要用 Google 驗證「擁有者綁定的信箱」才能轉
        const cid = gClient(), O = ST.users.find(x => x.uid === ownerUid());
        if (!me || !O || me.uid !== O.uid) return send(res, 403, { error: '只有擁有者本人登入才能轉讓' });
        const to = ST.users.find(x => x.uid === String(b.uid || ''));
        if (!to) return send(res, 404, { error: '找不到要轉讓的帳號' });
        if (to.uid === O.uid) return send(res, 400, { error: '已經是擁有者了' });
        if (needBind(to)) return send(res, 400, { error: '對方還沒綁定 Google 信箱和手機，請他先登入完成綁定' });
        if (!O.bind || !O.bind.email) return send(res, 400, { error: '你自己還沒綁定信箱' });
        let email = '';
        if (cid && b.credential) {                      // 有 Google 用戶端 ID：用 Google 按鈕驗證
          email = await googleEmail(String(b.credential), cid);
          if (!email) return send(res, 400, { error: 'Google 驗證失敗，請重新按 Google 按鈕' });
          if (email !== O.bind.email) return send(res, 400, { error: `要用擁有者綁定的信箱（${O.bind.email}）驗證，你剛剛選的是 ${email}` });
        } else {                                        // 沒有：寄驗證碼到擁有者綁定的信箱
          if (!mailOn()) return send(res, 400, { error: '要先設定寄信功能（或 Google 用戶端 ID），轉讓一定要驗證你的信箱' });
          if (!b.code) {
            if (!mailAllow('uid:' + O.uid, 3)) return send(res, 429, { error: '寄太多次了，請一小時後再試' });
            try { const pre = await mailCode(O, 'xfer', { to: to.uid }); return send(res, 200, { needCode: true, pre, email: maskMail(O.bind.email) }); }
            catch (e) { return send(res, 500, { error: '驗證碼寄不出去：' + e.message }); }
          }
          const r = codeCheck(b.pre, b.code, 'xfer');
          if (r.err) return send(res, 400, { error: r.err });
          if (r.c.uid !== O.uid || r.c.to !== to.uid) return send(res, 400, { error: '驗證碼跟要轉讓的帳號對不上，請重新來一次' });
          email = O.bind.email;
        }
        ST.owner = to.uid; to.role = 'admin'; dirty = true;      // 原本的擁有者變成灰色管理員
        log('擁有者轉讓', O.uid, '→', to.uid);
        dcX(ctx(O.uid), `👑 **擁有者已轉讓**：${O.uid} → **${to.uid}**（用 ${email} 驗證）。你現在是管理員。`);
        dcX(ctx(to.uid), `👑 **你現在是這台伺服器的擁有者**（由 ${O.uid} 轉讓）。`);
        return send(res, 200, { ok: true, owner: to.uid });
      }
      if (u.pathname === '/api/users/delete') {
        const usr = ST.users.find(x => x.uid === String(b.uid)); if (!usr) return send(res, 404, { error: '找不到這個帳號' });
        if (usr.uid === ownerUid()) return send(res, 400, { error: '擁有者帳號不能刪除' });
        if (usr.role === 'admin' && ST.users.filter(x => x.role === 'admin').length <= 1) return send(res, 400, { error: '至少要留一個管理員' });
        const UA = ST.accts[usr.uid], nOpen = UA ? UA.ltTrades.filter(t => t.status === 'open').length : 0;
        if (nOpen) return send(res, 400, { error: `這個帳號還有 ${nOpen} 筆自動單持倉，刪掉的話就沒有人管理了。請對方先平倉，或先讓他按「暫停交易」並等持倉結束` });
        trialRemove(usr.uid); log('管理員刪除帳號', usr.uid);   // 他的金鑰、紀錄、Webhook、特級權限、額外進場設定一起刪掉
        return send(res, 200, { ok: true });
      }
      if (u.pathname === '/api/users/kick') {
        if (String(b.uid) === ownerUid() && !owner) return send(res, 403, { error: '不能讓擁有者登出' });
        ST.sessions = ST.sessions.filter(s => s.uid !== String(b.uid)); dirty = true; return send(res, 200, { ok: true });
      }
      if (u.pathname === '/api/settings') {
        if (b.set) {
          const was = ST.set.btcF; Object.assign(ST.set, pick(b.set, Object.keys(DEF_SET)));
          ST.set.btcF = ST.set.btcF ? 1 : 0; if (!['24h', 'day', '4h'].includes(ST.set.btcMode)) ST.set.btcMode = '24h';
          ST.set.btcWith = Math.min(5, Math.max(1, Math.round(+ST.set.btcWith) || 2)); ST.set.btcAgainst = Math.min(5, Math.max(1, Math.round(+ST.set.btcAgainst) || 4));
          if (was !== ST.set.btcF) touchBT();
          ST.set.zSum = Math.min(20, Math.max(1, Math.round((+ST.set.zSum || 5) * 10) / 10)); ST.set.zBar = Math.min(20, Math.max(1, Math.round((+ST.set.zBar || 5) * 10) / 10));
        }
        if (b.trade) Object.assign(ST.trade, pick(b.trade, Object.keys(DEF_TRADE)));
        if (b.eq) Object.assign(ST.eq, pick(b.eq, Object.keys(DEF_EQ)));
        if (b.rep) { const r = pick(b.rep, ['cap', 'btN']); if (r.cap > 0) ST.rep.cap = +r.cap; if (r.btN >= 0) ST.rep.btN = +r.btN; }
        dirty = true; CACHE.clear();
        if (b.trade) { markSettledNotified(); touchCards(); }   // 改了浮盈／槓桿，結果會重算；已結單的不要再發一次通知
        return send(res, 200, { ok: true, set: ST.set, trade: ST.trade, eq: ST.eq, rep: ST.rep });
      }
      if (u.pathname === '/api/announce') {             // 📢 擁有者：發更新通知給所有帳號（網站跳出公告＋每個人的 Discord，可以選擇也寄 Email）
        const title = String(b.title || '').trim().slice(0, 80), text = String(b.text || '').trim().slice(0, 1800);
        if (!title || !text) return send(res, 400, { error: '標題和內容都要填' });
        if (ST.notice && Date.now() - ST.notice.t < 60000) return send(res, 429, { error: '剛剛才發過，請 1 分鐘後再發' });
        ST.notice = { id: 'n' + Date.now().toString(36), t: Date.now(), title, text }; dirty = true;
        const hooks = new Set(); for (const XA of allX()) { const N = XA.A.notify; if (N && N.webhook && N.enabled !== false) hooks.add(N.webhook); }
        dcAll(`📢 **QEVRAX 更新通知：${mdEsc(title)}**\n${mdEsc(text)}\n-# ${tw(Date.now())}（台北）・詳細內容請到網站查看 ${SITE}`, N => N.enabled !== false);
        let mails = 0;
        if (b.email && mailOn()) {                       // 一封一封慢慢寄，避免被 Gmail 擋
          const to = [...new Set(ST.users.map(x => x.bind && x.bind.email).filter(Boolean))]; mails = to.length;
          (async () => { for (const m of to) { await sendMail(m, `QEVRAX 更新通知：${title}`, `${text}\n\n—— QEVRAX\n${SITE}`).catch(e => log('更新通知寄信失敗', maskMail(m), e.message)); await sleep(1500); } })();
        }
        log('發更新通知', title, `Discord ${hooks.size} 個頻道`, `Email ${mails} 封`);
        return send(res, 200, { ok: true, dc: hooks.size, mail: mails, mailOff: !!b.email && !mailOn(), users: ST.users.length });
      }
      if (u.pathname === '/api/ai-summary') {           // 🧠 擁有者專用：把歷史單統計丟給 Claude 寫白話總結（金鑰在伺服器，不外流）
        const stats = String(b.stats || '').trim().slice(0, 12000);
        if (!stats) return send(res, 400, { error: '沒有統計資料可以分析' });
        if (!csRate('ai:' + X.uid, 6)) return send(res, 429, { error: 'AI 請求太頻繁，請稍等一下再按' });
        try { const text = await aiSummary(stats); log('AI 歷史單總結', X.uid); return send(res, 200, { text }); }
        catch (e) { return send(res, 502, { error: e.message }); }
      }
      if (u.pathname === '/api/monthly') {              // 📅 擁有者專用：每月自動結算分析的開關＋報告（run＝立即產生本月到目前為止）
        const M = mMon();
        if (typeof b.on === 'boolean') { M.on = b.on; dirty = true; log('每月自動結算', b.on ? '開' : '關'); }
        if (b.run) { const cur = mYM(Date.now()); try { await monthlyRun(cur.y, cur.m, true); } catch (e) { return send(res, 502, { error: e.message }); } }
        return send(res, 200, { ok: true, monthly: { on: M.on !== false, reports: M.reports || [] } });
      }
      if (SP_ONLY && ['/api/backtest', '/api/report/history', '/api/report/settle'].includes(u.pathname)) return send(res, 400, { error: '這個版本只有 🗡 特級交易，沒有 CVD 回測、結算' });
      if (u.pathname === '/api/backtest') { backtest(Math.max(0, +b.n || 0)); return send(res, 200, { ok: true }); }
      if (u.pathname === '/api/backtest/stop') { BTP.stop = true; return send(res, 200, { ok: true }); }
      if (u.pathname === '/api/cards/delete') { ST.cards = ST.cards.filter(c => c.id !== b.id); touchCards(); return send(res, 200, { ok: true }); }
      if (u.pathname === '/api/import') return send(res, 200, { ok: true, ...importData(b) });
      if (u.pathname === '/api/check') return send(res, 200, { ok: true });
      if (u.pathname === '/api/bitunix') {
        const C = X.A.bx, BX = X.BX;
        if (X.sim && (b.clear || b.key || b.secret)) return send(res, 400, { error: '模擬盤不用 Bitunix API。要設定 API 請先切回實盤' });
        if (b.clear) {
          if (ltOpenTrades(X).length) return send(res, 400, { error: `還有 ${ltOpenTrades(X).length} 筆自動單持倉，刪掉金鑰就沒辦法管理了，請先平倉` });
          Object.assign(C, DEF_BX); if (X.A.flow) Object.assign(X.A.flow, { b: null, pend: null, h: {}, day: null }); X.A.lt.on = false; X.A.lt.sp = false; X.LT.pause = { t: Date.now(), why: '刪除了 Bitunix API' }; BX.pos = []; BX.acct = null; BX.seeded = false; touchLT(X); return send(res, 200, { ok: true });
        }
        if (typeof b.key === 'string' && b.key.trim() && typeof b.secret === 'string' && b.secret.trim()) {
          const cfg = { ...C, key: b.key.trim(), secret: b.secret.trim() };
          try { await bxGet('/api/v1/futures/position/get_pending_positions', {}, cfg); }        // 先試一次，金鑰對了才存
          catch (e) { return send(res, 400, { error: e.message + '。請確認金鑰、密鑰沒有複製錯，而且 API 有綁定這台伺服器的 IP' }); }
          const other = Object.entries(ST.accts).find(([id, A]) => id !== X.uid && !A.bx.sim && A.bx.key === cfg.key);
          if (other) return send(res, 400, { error: '這組 API 已經有別的帳號在用了。同一個 Bitunix 帳戶只能給一個人自動交易，不然會互相下單、互相平倉' });
          const changed = C.key !== cfg.key;
          if (changed && ltOpenTrades(X).length) return send(res, 400, { error: `還有 ${ltOpenTrades(X).length} 筆自動單持倉，換金鑰就沒辦法管理了，請先平倉` });
          C.key = cfg.key; C.secret = cfg.secret; if (X.A.flow) Object.assign(X.A.flow, { b: null, pend: null, h: {}, day: null }); BX.seeded = false;   // 換金鑰（可能是別的帳戶）：資金對帳重新開始
          BX.pos = []; BX.acct = null;
          if (changed) { X.A.lt.on = false; X.A.lt.sp = false; X.LT.pause = { t: Date.now(), why: '換了 Bitunix API 金鑰' }; X.A.lt.startCap = 0; X.A.lt.startAt = Date.now(); X.LT.lev = {}; touchLT(X); }   // 換帳號：先暫停，統計等讀到新帳戶的資金再開始
        }
        for (const k of ['notify', 'liq']) if (typeof b[k] === 'boolean') C[k] = b[k];
        if (+b.liqPct > 0) C.liqPct = +b.liqPct;
        dirty = true; bxPollOne(X).catch(e => log('讀持倉失敗', X.uid, e.message));
        return send(res, 200, { ok: true });
      }
      if (u.pathname === '/api/lt/config') {
        const C = X.A.lt;
        if ((b.on === true || b.sp === true) && me && refLocked(me.uid)) return send(res, 403, { error: refLockMsg(me.uid), needRef: true });
        if ((b.on === true || b.sp === true) && me && billLocked(me.uid)) return send(res, 402, { error: '方案已到期，請到「☰ 選單 → 💳 方案與繳費」續費後再開始交易', needPay: true });
        if (SP_ONLY && (b.on === true || b.budget !== undefined)) return send(res, 400, { error: '這個版本只有 🗡 特級交易，沒有一般交易' });
        if (typeof b.on === 'boolean') {
          if (b.on && !hasKey(X)) return send(res, 400, { error: '請先設定你自己的 Bitunix API 金鑰（要開交易權限）' });
          if (b.on && !(C.budget > 0)) return send(res, 400, { error: '請先到「☰ 選單 → 設定 → 我的交易設定」填「合約投入資金」，再開始交易' });
          if (b.on) { const ov = ltOver(X); if (ov) return send(res, 400, { error: `資金分配超過：${ov}。請先到「☰ 選單 → 設定」調低投入資金（或調高合約總資金），再開始交易` }); }
          if (b.on && C.budget > 0) { const B = ltBudEq(X); if (B.eq <= 0) { const pnl = B.eq - (C.startCap - (C.wd || 0)); return send(res, 400, { error: `一般交易的目前資金是 ${B.eq.toFixed(2)}U（投入 ${C.budget}U 之後虧掉了），開始了也會馬上暫停。請到「☰ 選單 → 設定」重新輸入投入資金，一般交易就會從那個金額重新開始` }); } }
          C.on = b.on; C.allOff = false; C.rsOn = false; if (!b.on) X.LT.pause = { t: Date.now(), why: '你按了暫停' }; else if (X.LT.pause && !/特級/.test(X.LT.pause.why)) X.LT.pause = null;   // 自己按開始：一般交易的暫停原因清掉 dcX(X, b.on ? '▶️ **自動交易已開始**' : '⏸ **自動交易已暫停**（已開的單照常管理）');
        }
        if (typeof b.sp === 'boolean') {                 // 🗡 特級交易：只有特級咒具權限的人能開
          if (b.sp && !toolOkUid(X.uid)) return send(res, 403, { error: '特級交易要先解鎖特級咒具' });
          if (b.sp && !hasKey(X)) return send(res, 400, { error: '請先設定你自己的 Bitunix API 金鑰（要開交易權限）' });
          if (b.sp && (!(C.spBudget > 0) || C.spOut)) return send(res, 400, { error: C.spOut ? '特級交易的資金已經全部收回了：請先到「☰ 選單 → 設定 → 💰 資金與交易設定」重新填投入資金並儲存，再開始特級交易' : '請先到「☰ 選單 → 設定 → 💰 資金與交易設定」填「投入資金」，再開始特級交易' });
          if (b.sp) { const ov = ltOver(X); if (ov) return send(res, 400, { error: `資金分配超過：${ov}。請先到「☰ 選單 → 設定」調低投入資金（或調高合約總資金），再開始特級交易` }); }
          if (b.sp && C.spBudget > 0) { const B = ltSpEq(X); if (B.eq <= 0) { const pnl = B.eq - (C.spBudget - (C.spWd || 0)); const man = ltManShare(X, true); return send(res, 400, { error: `特級交易的目前資金是 ${B.eq.toFixed(2)}U（投入 ${C.spBudget}U${man < 0 ? `，含手動單虧損分攤 ${man.toFixed(2)}U` : ''}），開始了也會馬上暫停。要從投入資金重新開始嗎？特級交易會從投入資金重新算`, needRestart: true }); } }
          C.spAllOff = false; C.rsSp = false;
          if (C.sp !== b.sp) { C.sp = b.sp; if (!b.sp) X.LT.pause = { t: Date.now(), why: '你按了暫停特級交易' }; else if (X.LT.pause && /特級/.test(X.LT.pause.why)) X.LT.pause = null; dcX(X, b.sp ? `🗡 **特級交易已開始**：特級咒具的 🧱 FVG／OB 回踩進場會${X.sim ? '用模擬資金下單' : '用你的 Bitunix 帳戶真實下單'}\n每筆 ${C.spMargin}U・${C.spLev}x・止損＝4H／1H FVG／OB 的低點（做空＝高點）・止盈 1:1・持有 ${Math.round(C.spHold / 24 * 10) / 10} 天${C.spBudget > 0 ? `・投入 ${C.spBudget}U` : ''}${C.spDayLoss > 0 ? `・單日虧損上限 ${C.spDayLoss}U` : ''}` : '⏸ **特級交易已暫停**（已開的單照常管理）'); }
        }
        if (+b.margin > 0) C.margin = +b.margin;
        if (+b.lev >= 1 && +b.lev <= 125) C.lev = Math.round(+b.lev);
        if (+b.maxOpen >= 0) C.maxOpen = Math.round(+b.maxOpen);
        if (+b.dayLoss >= 0) C.dayLoss = +b.dayLoss;
        if (b.allocTol !== undefined) { const v = +b.allocTol; if (!(v >= 0 && v <= 100000)) return send(res, 400, { error: '容許差額要是 0 以上的數字' }); C.allocTol = Math.round(v * 100) / 100; }
        if (b.budget !== undefined && !(+b.budget > 0)) return send(res, 400, { error: '投入資金要填大於 0 的數字' });
        if (b.pool !== undefined) {                      // 💰 合約總資金：一般、特級分配的上限（0＝整個帳戶）
          const v = +b.pool || 0, a = bxEquity(X), used = (b.budget !== undefined ? +b.budget || 0 : C.budget || 0) + (toolOkUid(X.uid) ? C.spBudget || 0 : 0);   // 同一次一起改投入資金的話，用新的金額算
          if (v < 0) return send(res, 400, { error: '合約總資金不能是負的' });
          if (v > 0 && !(a > 0)) return send(res, 400, { error: X.sim ? '模擬帳戶目前沒有資金，請先存入模擬資金' : '還沒讀到合約帳戶的資金，請等 10 秒再試' });
          if (v > a + 0.009) return send(res, 400, { error: `合約總資金不能超過${X.sim ? '模擬帳戶' : '合約帳戶'}目前的 ${a.toFixed(2)}U` });
          if (v > 0 && used > v + 0.009) return send(res, 400, { error: `一般＋特級已經分配了 ${+used.toFixed(2)}U，合約總資金不能比這個少（請先調低投入資金）` });
          C.pool = Math.round(v * 100) / 100;
        }
        if (b.budget !== undefined && (+b.budget !== C.budget || C.wd > 0 || b.restart)) {   // 金額一樣、也沒有收回過就不用動（避免存其他設定時把收回的紀錄洗掉）
          if (!hasKey(X)) return send(res, 400, { error: '請先設定 Bitunix API，才知道合約帳戶有多少資金' });
          const err = ltAllocCheck(X, +b.budget, C.spBudget || 0); if (err) return send(res, 400, { error: err });
          C.budget = +b.budget; C.startCap = C.budget; C.startAt = C.startAt || Date.now(); C.budAt = Date.now(); C.wd = 0;   // 一般交易從這個金額重新開始（之前的盈虧不再扣著，統計和資金曲線照常）
        }
        if (b.sp_set) {                                 // 🗡 特級交易自己的設定（只有有權限的人能改）
          if (!toolOkUid(X.uid)) return send(res, 403, { error: '特級交易要先解鎖特級咒具' });
          const v = b.sp_set, num0 = k => (v[k] === undefined || v[k] === '' ? undefined : +v[k]);
          const lev = num0('lev'), m = num0('margin'), bud = num0('budget'), dl = num0('dayLoss'), tp = num0('tp'), st = num0('step'), sl = num0('sl'), hd = num0('hold'), ml = num0('maxLoss'), tc = num0('tpCut'), dn = num0('dayN'), rc = num0('recN');
          if (rc !== undefined) {                         // 🔧 建議單數（擁有者設定，所有用戶的建議都照這個）
            if (X.uid !== ownerUid()) return send(res, 403, { error: '只有擁有者可以改建議單數' });
            if (!(Number.isInteger(rc) && rc >= 1 && rc <= 20)) return send(res, 400, { error: '建議單數要是 1～20 的整數' });
            ST.set.spRecN = rc; dirty = true;
          }
          if (dn !== undefined && !(Number.isInteger(dn) && dn >= 1 && dn <= 20)) return send(res, 400, { error: '當日最多虧幾單要是 1～20 的整數' });
          if (m !== undefined && m < 1) return send(res, 400, { error: '特級交易的每筆保證金最少 1U（太小的話很多幣會因為交易所的最小下單量開不了單）' });
          if (tc !== undefined && !(tc >= 0 && tc <= 100)) return send(res, 400, { error: '到 1:1 先平的比例要在 0～100 % 之間（100＝全平、0＝不固定止盈全部讓套保跟）' });
          if (ml !== undefined && !(ml === 0 || (ml >= 20 && ml <= 1000))) return send(res, 400, { error: '單筆最大虧損要在 20～1000 % 之間（填 0＝不限制）' });
          if (lev !== undefined && !(lev >= 1 && lev <= 125)) return send(res, 400, { error: '特級交易的槓桿要在 1～125 倍之間' });
          if (m !== undefined && !(m > 0)) return send(res, 400, { error: '特級交易的每筆保證金要大於 0' });
          if (dl !== undefined && !(dl >= 0)) return send(res, 400, { error: '特級交易的單日虧損上限不能是負的' });
          if (tp !== undefined && !(tp >= 10 && tp <= 1000)) return send(res, 400, { error: '特級交易的開始鎖利要在 10～1000 % 之間' });
          if (st !== undefined && !(st >= 0 && st <= 1000)) return send(res, 400, { error: '特級交易的鎖利線上調要在 0～1000 % 之間' });
          if (sl !== undefined && !(sl >= 10 && sl <= 1000)) return send(res, 400, { error: '特級交易的停損要在 10～1000 % 之間' });
          if (hd !== undefined && !(hd >= 1 && hd <= 720)) return send(res, 400, { error: '特級交易的持有時間要在 1 小時～30 天之間' });
          if (bud !== undefined && !(bud > 0)) return send(res, 400, { error: '特級交易的投入資金要填大於 0 的數字' });
          if (bud !== undefined) {                        // 網頁只在你改過投入資金時才送
            const old = +C.spBudget || 0, eq0 = ltSpEq(X).eq, broke = old > 0 && eq0 <= 0, fresh = !(old > 0) || v.restart || broke || C.spOut;   // spOut＝按過「收回全部資金」：重新填＝從這個金額重新開始
            const after = fresh ? bud : eq0 + bud - old;   // 改完之後特級交易的資金
            if (!fresh && after < 0.01) return send(res, 400, { error: `特級交易目前的資金是 ${eq0.toFixed(2)}U，投入資金最多只能減少 ${Math.max(0, eq0).toFixed(2)}U（最少要填 ${Math.max(0.01, old - eq0 + 0.01).toFixed(2)}U）；要全部拿回請按「💸 收回全部資金」` });
            if (SP_ONLY) {                                 // 🗡 改完之後的特級資金不能比合約帳戶多太多（容許差額固定 10U：設定頁已經沒有這個欄位）
              const a = bxEquity(X), tol = 10;
              if (!(a > 0)) return send(res, 400, { error: X.sim ? '模擬帳戶目前沒有資金，請先到「☰ 選單 → 設定 → 交易模式」存入模擬資金' : !hasKey(X) ? '請先設定 Bitunix API 金鑰，才能設定投入資金' : !X.BX.acct ? '還沒讀到合約帳戶的資金，請確認 Bitunix API 已設定，等 10 秒再試' : '你的 Bitunix 合約帳戶目前是 0U：請先把 USDT 劃轉到「合約帳戶」，再回來設定投入資金（其他欄位可以先設定）' });
              if (after > a + tol + 0.009) { const mx = Math.max(0, fresh ? a + tol : old + (a + tol - eq0)); return send(res, 400, { error: `合約帳戶只有 ${a.toFixed(2)}U，${fresh ? `投入資金 ${bud}U 太多了` : `改成 ${bud}U 之後特級交易的資金會是 ${after.toFixed(2)}U，比帳戶多`}；投入資金最多只能填 ${Math.floor(mx * 100) / 100}U` }); }
            } else { const err = ltAllocCheck(X, C.budget || 0, bud); if (err) return send(res, 400, { error: err }); }
            if (fresh) { C.spBudAt = Date.now(); C.spWd = 0; C.spDeps = []; C.spV5 = true; C.spOut = false; X.LT.spDayPnl = 0; log('特級交易重新開始', X.uid, bud, v.restart ? '按重新開始' : C.spOut ? '收回全部後重新投入' : broke ? '資金虧完後重設' : '第一次設定'); }   // 第一次設定、按「重新開始」、或資金已經虧完：從這個金額重新開始（之前的盈虧、手動單分攤都不算）
            else if (bud !== old) { (C.spDeps = C.spDeps || []).push({ t: Date.now(), amt: +(bud - old).toFixed(2) }); if (C.spDeps.length > 100) C.spDeps.shift(); }   // 💰 之後改投入資金＝加碼／減碼：之前的特級盈虧照算（500U 賺到 713U，再加 500U → 1213U）
            C.spBudget = bud;
          }
          { const B2 = bud !== undefined ? bud : C.spOut ? 0 : +C.spBudget || 0, M2 = m !== undefined ? m : +C.spMargin || 0;   // 每筆保證金比投入資金還多：一筆都開不了 → 擋下來
            if (B2 > 0 && M2 * 1.2 > B2) return send(res, 400, { error: `每筆保證金 ${M2}U 太大了：投入資金只有 ${B2}U，這樣一筆都開不了（每筆要留 1.2 倍的空間）。建議設成投入資金的 1/100，大約 ${Math.max(0.1, Math.round(B2 / 100 * 10) / 10)}U` }); }
          const slChanged = sl !== undefined && sl !== C.spSl;
          if (lev !== undefined) C.spLev = Math.round(lev); if (m !== undefined) C.spMargin = m; if (dl !== undefined) C.spDayLoss = dl;
          if (tp !== undefined) C.spTp = tp; if (st !== undefined) C.spStep = st; if (sl !== undefined) C.spSl = sl; if (hd !== undefined) C.spHold = hd; if (ml !== undefined) C.spMaxL = ml; if (tc !== undefined) C.spTpCut = tc;
          if (dn !== undefined) C.spDayN = dn;
          { const pct = C.spMaxL == null ? 400 : +C.spMaxL, mg = +C.spMargin || 0;   // 💰 單日虧損上限＝每筆保證金 × 單筆最大虧損 % × 當日最多虧幾單（單筆最大虧損設成不限制時，照網頁送來的 U 數）
            if (C.spDayN > 0 && pct > 0 && mg > 0) C.spDayLoss = Math.round(mg * pct / 100 * C.spDayN * 100) / 100; }
          if (slChanged) setTimeout(() => ltSyncSL(X, 'sp').catch(e => log('改特級止損失敗', X.uid, e.message)), 500);
        }
        if (typeof b.btcF === 'boolean') {               // 🧭 自己要不要用 BTC 方向過濾
          C.btcF = b.btcF ? 1 : 0;
          if (X.uid === ownerUid() && ST.set.btcF !== C.btcF) { ST.set.btcF = C.btcF; touchBT(); }   // 擁有者的選擇也用在共用的結算報告
          dcX(X, b.btcF ? '🧭 **BTC 方向過濾已開啟**：順勢、逆勢的異常項數不夠就不下單' : '🧭 **BTC 方向過濾已關閉**：所有訊號都會下單');
        }
        let rule = false;                                // 個人的出場規則
        if (b.sl !== undefined) { const v = +b.sl; if (!(v >= 10 && v <= 1000)) return send(res, 400, { error: '浮虧 % 要在 10～1000 之間' }); if (C.sl !== v) setTimeout(() => ltSyncSL(X, 'n').catch(e => log('改止損失敗', X.uid, e.message)), 500); C.sl = v; rule = true; }
        if (b.tp !== undefined) { const v = +b.tp; if (!(v >= 10 && v <= 1000)) return send(res, 400, { error: '開始鎖利要在 10～1000 % 之間' }); C.tp = v; rule = true; }   // 浮盈達到幾 % 開始鎖利
        if (b.step !== undefined) { const v = +b.step; if (!(v >= 0 && v <= 1000)) return send(res, 400, { error: '鎖利線上調要在 0～1000 之間' }); C.step = v; rule = true; }
        if (b.hold !== undefined) { const v = +b.hold; if (!(v >= 1 && v <= 720)) return send(res, 400, { error: '持有時間要在 1 小時～30 天之間' }); C.hold = v; rule = true; }
        if (+b.lev >= 1 && +b.lev <= 125) rule = true;
        if (rule && X.uid === ownerUid()) {             // 擁有者的設定也拿來當「訊號模擬、回測、Discord 訊號通知」的共用規則
          Object.assign(ST.trade, { tp: C.tp || ST.trade.tp, sl: C.sl, step: C.step, hold: C.hold, lev: C.lev });
          CACHE.clear(); markSettledNotified(); touchCards();
        }
        if (b.reset) { const e = bxEquity(X); C.startAt = Date.now(); C.startCap = C.budget > 0 ? C.budget : e > 0 ? Math.round(e * 100) / 100 : 0; }   // 統計從現在重新累積（投入資金、目前資金不受影響）
        touchLT(X); return send(res, 200, { ok: true, cfg: C });
      }
      if (u.pathname === '/api/lt/testOpen' && process.env.LT_TEST === '1') { await ltFlipOpen(X, { id: 'test', sym: b.sym, dir: b.dir || 1, abN: b.abN || 2, last: 1, btcPass: b.btcPass, btcNeed: 4, src: b.src, ttype: b.ttype, tpair: b.tpair }); return send(res, 200, { ok: true, msg: X.LT.msg }); }
      if (u.pathname === '/api/lt/close') {
        const pct = Math.min(1, Math.max(0.01, +b.pct || 1));
        try { const r = await ltClosePos(X, String(b.positionId), pct, 'manual'); setTimeout(() => bxPollOne(X), 1500); return send(res, 200, { ok: true, r }); }
        catch (e) { return send(res, 400, { error: e.message }); }
      }
      if ((u.pathname === '/api/tool' || u.pathname === '/api/xent') && me && billLocked(me.uid)) return send(res, 402, { error: '方案已到期，請到「☰ 選單 → 💳 方案與繳費」續費', needPay: true });
      if (u.pathname === '/api/tool') {                // 🗡 特級咒具：擁有者直接能用；其他人要輸入擁有者設的密碼
        const T = ST.tool, op = String(b.op || 'get');
        if (op === 'unlock') {
          if (toolOk(me, owner)) return send(res, 200, { ok: true });
          if (!T.pw) return send(res, 400, { error: '擁有者還沒設定密碼' });
          const ip = (req.headers['x-forwarded-for'] || req.socket.remoteAddress || '').split(',')[0].trim();
          if (!pwOk(T.pw, String(b.pw || ''))) { failed(ip); return send(res, 400, { error: '密碼不對' }); }
          if (me && !T.grants.includes(me.uid)) T.grants.push(me.uid);
          dirty = true; log('特級咒具解鎖', me ? me.uid : ''); return send(res, 200, { ok: true });
        }
        if (!toolOk(me, owner)) return send(res, 403, { error: '特級咒具還沒解鎖', locked: true, hasPw: !!T.pw });
        if (op === 'get') return send(res, 200, { owner, v: TOOLV, px: Object.fromEntries(Object.entries(T.px || {}).map(([k, v]) => [k, { ...v, c: PX.map[k] || v.c }])), bt: T.bt || null, btRun: { run: TBT.run, done: TBT.done, total: TBT.total, msg: TBT.msg }, sw: T.sweep || null, swRun: { run: TSW.run, done: TSW.done, total: TSW.total, msg: TSW.msg }, cards: Object.values(T.cards).sort((a, b) => b.touchAt - a.touchAt), hist: T.hist.slice(0, 300), wait: Object.entries(T.wait).flatMap(([k, L]) => L.map(z => ({ sym: k.split('|')[0], pair: k.split('|')[1], ...z }))), set: T.set, scan: T.scan, hook: me && T.hooks[me.uid] ? '已設定' : '', hookLast: (() => { try { return me && T.hooks[me.uid] ? dcStat(dec(T.hooks[me.uid])) : null; } catch (e) { return null; } })(), hasPw: !!T.pw, grants: owner ? T.grants : undefined });
        if (op === 'hook') {
          if (!me) return send(res, 400, { error: '用管理金鑰登入不能設定' });
          const w = String(b.webhook || '').replace(/\s+/g, '');
          if (w && !/^https:\/\/(?:(?:canary|ptb)\.)?(?:discord|discordapp)\.com\/api\/webhooks\/\d+\/[\w-]+$/.test(w)) return send(res, 400, { error: '網址格式不對，應該是 https://discord.com/api/webhooks/ 開頭' });
          T.hooks[me.uid] = w ? enc(w) : ''; dirty = true; return send(res, 200, { ok: true });
        }
        if (op === 'test') {
          let h = ''; try { h = me ? dec(T.hooks[me.uid] || '') : ''; } catch (e) {}
          if (!h) return send(res, 400, { error: '還沒設定 Webhook' });
          const ok = await dcSend('🗡 **特級咒具**：通知設定成功，之後有進場訊號會傳到這裡。', { webhook: h }, true), st = dcStat(h);
          return ok ? send(res, 200, { ok: true }) : send(res, 400, { error: `傳送失敗：${(st && st.err) || '原因不明'}` });
        }
        if (!owner) return send(res, 403, { error: '只有擁有者可以改' });
        if (op === 'sweep') {                            // 🎯 停損 × 進場 最佳化（在背景跑）
          if (TBT.run || TSW.run) return send(res, 400, { error: '回測或最佳化進行中，請稍等' });
          TSW.run = true; TSW.msg = '準備中…';
          toolSweep(X, b).catch(e => { TSW.msg = '最佳化失敗：' + e.message; log('最佳化失敗', e.message); }).finally(() => { TSW.run = false; });
          return send(res, 200, { ok: true });
        }
        if (op === 'bt') {                               // 🗡 特級咒具回測（在背景跑，幾分鐘）
          if (TBT.run || TSW.run) return send(res, 400, { error: '回測進行中，請稍等' });
          TBT.run = true; TBT.msg = '準備中…';
          toolBacktest(X, b).catch(e => { TBT.msg = '回測失敗：' + e.message; log('特級咒具回測失敗', e.message); }).finally(() => { TBT.run = false; });
          return send(res, 200, { ok: true });
        }
        if (op === 'clearHist') { T.hist = []; T.cleared = Date.now(); dirty = true; TOOLV++; return send(res, 200, { ok: true }); }
        if (op === 'pw') {
          if (!validPw(b.pw)) return send(res, 400, { error: '密碼至少 8 個字' });
          T.pw = hashPw(String(b.pw)); const n0 = T.grants.length, old = T.grants; T.grants = []; dirty = true; log('特級咒具改密碼');
          for (const uid of old) { const XA = ctx(uid); if (XA.A.lt.sp) { XA.A.lt.sp = false; XA.LT.pause = { t: Date.now(), why: '特級咒具的密碼改了，要重新輸入新密碼' }; touchLT(XA); dcX(XA, '⏸ **特級交易已暫停**：特級咒具的密碼改了，要重新輸入新密碼才能再開（已開的單照常管理）'); } }
          return send(res, 200, { ok: true, revoked: n0 });
        }
        if (op === 'set') {
          const x = b.set || {}, vmin = Math.max(0, +x.vmin || 0), vmax = +x.vmax > 0 ? +x.vmax : T.set.vmax;
          if (!(vmax > vmin)) return send(res, 400, { error: '數值上限要比下限大' });
          T.set = { n: Math.max(1, Math.min(30, Math.round(+x.n || T.set.n))), h4: x.h4 !== false, h1: x.h1 !== false, vmin, vmax };
          dirty = true; return send(res, 200, { ok: true, set: T.set });
        }
        return send(res, 400, { error: '不認得的操作' });
      }
      if (u.pathname === '/api/flow') {                // 💵 資金進出紀錄
        if (X.sim) return send(res, 400, { error: '模擬盤沒有入金、轉出，這個功能只看實盤' });
        if (!hasKey(X)) return send(res, 400, { error: '要先設定 Bitunix API 才能對帳' });
        const op = String(b.op || 'get'), F = X.A.flow;
        if (op === 'del') { const t = +b.t; if (!F || !F.list.some(r => r.t === t)) return send(res, 404, { error: '找不到這筆紀錄' }); F.list = F.list.filter(r => r.t !== t); dirty = true; return send(res, 200, { ok: true, ...flowOut(X) }); }   // 判斷錯的可以刪掉
        return send(res, 200, flowOut(X));
      }
      if (u.pathname === '/api/lt/audit') {            // 🔎 手動對帳（設定頁的按鈕）
        if (X.auditing) return send(res, 400, { error: '正在對帳中，請等一下' });
        if (!hasKey(X)) return send(res, 400, { error: '要先設定 Bitunix API' });
        if (Date.now() - (X.A.lt.spAudAt || 0) < 60000) return send(res, 400, { error: '剛剛才對過帳，請 1 分鐘後再試' });
        const R = await ltAudit(X, true); if (!R) return send(res, 400, { error: '對帳沒有完成，請稍後再試' });
        const msg = ltAuditMsg(X, R); dcX(X, msg); return send(res, 200, { ok: true, ...R, msg: msg.replace(/\*\*/g, '') });
      }
      if (u.pathname === '/api/lt/withdraw') {         // 💸 收回資金：一般、特級分開；只改「目前」的金額，盈虧率、資金曲線不變
        const sp = b.kind === 'sp', C = X.A.lt;
        if (sp && !toolOkUid(X.uid)) return send(res, 403, { error: '特級交易要先解鎖特級咒具' });
        if (!(sp ? C.spBudget > 0 : C.budget > 0)) return send(res, 400, { error: `${sp ? '特級交易' : '一般交易'}沒有設定投入資金，沒有可以收回的` });
        const B = sp ? ltSpEq(X) : ltBotEq(X), cur = Math.floor(B.eq * 100) / 100;
        if (!(cur > 0)) return send(res, 400, { error: '目前沒有可以收回的資金' });
        if (sp && C.spOut) return send(res, 400, { error: '特級交易的資金已經全部收回了；要再交易，請重新填投入資金並儲存' });
        const amt = sp || b.amount === undefined || b.amount === '' || b.amount === null ? B.eq : Math.min(+b.amount, B.eq);   // 🗡 特級：一律全部收回（部分收回＝把投入資金改小）；一般：留空＝全部
        if (sp) C.spOut = true;
        if (!(amt > 0)) return send(res, 400, { error: '收回的金額要大於 0' });
        if (sp) C.spWd = (C.spWd || 0) + amt; else C.wd = (C.wd || 0) + amt;
        const left = cur - amt, all = left < 0.01;
        if (all) { if (sp) C.sp = false; else C.on = false; X.LT.pause = { t: Date.now(), why: `${sp ? '特級交易' : '一般交易'}收回資金` }; }
        touchLT(X); log('收回資金', X.uid, sp ? '特級' : '一般', amt);
        dcX(X, `💸 **${sp ? '🗡 特級交易' : '一般交易'}收回資金 ${amt.toFixed(2)}U**：目前剩 ${Math.max(0, left).toFixed(2)}U${all ? `，${sp ? '特級交易' : '自動交易'}已暫停` : ''}${B.used > 0 ? `\n-# 還有持倉（保證金 ${B.used.toFixed(2)}U），之後的盈虧會繼續算進「目前」` : ''}`);
        return send(res, 200, { ok: true, amt, left: Math.max(0, left) });
      }
      if (u.pathname === '/api/pk') {                  // 🙂 Face ID：opt＝拿註冊用的挑戰碼、reg＝這台裝置啟用、list＝已啟用的裝置、del＝移除
        if (!me) return send(res, 400, { error: '要用自己的帳號登入' });
        const op = String(b.op || 'list'), O = pkOrigin(req);
        if (op === 'list') return send(res, 200, { list: pkOut(me) });
        if (op === 'del') { me.pk = (me.pk || []).filter(k => k.id !== String(b.id || '')); dirty = true; log('移除 Face ID', me.uid); return send(res, 200, { list: pkOut(me) }); }
        if (!O) return send(res, 400, { error: '這個網址不能用 Face ID（要 https）' });
        if (op === 'opt') {
          if ((me.pk || []).length >= 10) return send(res, 400, { error: '最多 10 台裝置，請先移除不用的' });
          const c = pkChallenge('reg', me.uid, O.rp);
          return send(res, 200, { cid: c.id, challenge: c.ch, rp: { id: O.rp, name: 'QEVRAX' }, user: { id: b64u(me.uid), name: me.uid, displayName: `QEVRAX ${me.uid}` }, exclude: (me.pk || []).filter(k => k.rp === O.rp).map(k => k.id) });
        }
        if (op === 'reg') {
          const P = PKC.get(String(b.cid || '')); PKC.delete(String(b.cid || ''));
          try {
            if (!P || P.uid !== me.uid) throw new Error('驗證逾時，請再按一次');
            const cdj = unb64u(b.cdj), ad = unb64u(b.ad), pub = unb64u(b.pub), alg = +b.alg, id = String(b.id || '');
            const { cnt } = pkCheck(P, O, 'reg', cdj, ad, O.rp);
            if (!(ad[32] & 64) || ad.length < 55) throw new Error('裝置沒有回傳通行密鑰');
            const L = ad.readUInt16BE(53), cid = ad.subarray(55, 55 + L);
            if (!id || b64u(cid) !== id) throw new Error('通行密鑰編號對不上');
            if (alg !== -7 && alg !== -257) throw new Error('這台裝置的通行密鑰格式不支援');
            const kp = crypto.createPublicKey({ key: pub, format: 'der', type: 'spki' });
            if ((alg === -7) !== (kp.asymmetricKeyType === 'ec')) throw new Error('通行密鑰格式對不上');
            if (ST.users.some(x => (x.pk || []).some(k => k.id === id))) throw new Error('這把通行密鑰已經綁定過了');
            me.pk = (me.pk || []).concat({ id, pub: b64u(pub), alg, cnt, rp: O.rp, nm: pkDev(req.headers['user-agent']), at: Date.now(), last: 0 }); dirty = true;
            log('啟用 Face ID', me.uid, pkDev(req.headers['user-agent']));
            return send(res, 200, { ok: true, list: pkOut(me) });
          } catch (e) { return send(res, 400, { error: e.message }); }
        }
        return send(res, 400, { error: '不支援的操作' });
      }
      if (u.pathname === '/api/widget/key') {           // 📱 小工具金鑰：get＝看目前的、new＝重新產生（舊的立刻失效）、del＝刪掉
        if (!me) return send(res, 400, { error: '要用自己的帳號登入' });
        const op = String(b.op || 'get');
        if (op === 'new') { me.wk = crypto.randomBytes(24).toString('hex'); dirty = true; }
        if (op === 'del') { delete me.wk; dirty = true; }
        return send(res, 200, { key: me.wk || '' });
      }
      if (u.pathname === '/api/me/delete') {           // 🗑 刪除自己的帳號：要輸入密碼＋打「刪除帳號」；擁有者不能刪；還有特級持倉不能刪（刪了就沒人管）
        if (!me) return send(res, 400, { error: '要用自己的帳號登入' });
        const ip = ipOf(req); if (locked(ip)) return send(res, 429, { error: '錯太多次，請 15 分鐘後再試' });
        if (me.uid === ownerUid()) return send(res, 400, { error: '擁有者帳號不能刪除。要不再使用，請先到「👑 轉讓擁有者」把網站交給別人' });
        if (me.role === 'admin' && ST.users.filter(x => x.role === 'admin').length <= 1) return send(res, 400, { error: '你是唯一的管理員，不能刪除' });
        if (String(b.confirm || '').trim() !== '刪除帳號') return send(res, 400, { error: '請在確認欄打「刪除帳號」四個字' });
        if (!pwOk(me, String(b.password || ''))) { failed(ip); return send(res, 400, { error: '密碼不對' }); }
        const UA = ST.accts[me.uid], nOpen = UA ? UA.ltTrades.filter(t => t.status === 'open').length : 0;
        if (nOpen) return send(res, 400, { error: `你還有 ${nOpen} 筆特級交易的持倉，刪掉帳號就沒有人幫你管理止損、止盈了。請先按「⏸ 暫停特級交易」，到持倉區把它們平倉（或等它們出場），再刪除帳號` });
        const X = ctx(me.uid); await dcX(X, `🗑 **你的 QEVRAX 帳號（UID ${me.uid}）已經刪除**：登入、Bitunix API 金鑰、交易紀錄、Discord 設定都已清除。建議也到 Bitunix 把這組 API 刪掉。`);
        log('用戶自己刪除帳號', me.uid); trialRemove(me.uid);
        return send(res, 200, { ok: true });
      }
      if (u.pathname === '/api/me/password') {         // 🔑 改自己的密碼：要先輸入目前的密碼；改完其他裝置登出，這台保持登入
        if (!me) return send(res, 400, { error: '用管理金鑰登入不能改密碼' });
        const ip = (req.headers['x-forwarded-for'] || req.socket.remoteAddress || '').split(',')[0].trim();
        if (!pwOk(me, String(b.old || ''))) { failed(ip); return send(res, 400, { error: '目前的密碼不對' }); }
        if (!validPw(b.password)) return send(res, 400, { error: '新密碼至少 8 個字' });
        { const w = pwWeak(b.password, me.uid); if (w) return send(res, 400, { error: w }); }
        if (String(b.password) === String(b.old)) return send(res, 400, { error: '新密碼跟目前的一樣' });
        Object.assign(me, hashPw(b.password));
        const m0 = String(req.headers.authorization || '').match(/^Bearer\s+([0-9a-f]{64})$/i), keep = m0 ? tokHash(m0[1]) : '';
        const n0 = ST.sessions.length; ST.sessions = ST.sessions.filter(x => x.uid !== me.uid || x.h === keep); dirty = true;
        log('改自己的密碼', me.uid); dcX(ctx(me.uid), `🔑 **你的密碼已經更改**${n0 - ST.sessions.length ? `，其他 ${n0 - ST.sessions.length} 個裝置已登出` : ''}。如果不是你本人，請馬上聯絡擁有者。`);
        return send(res, 200, { ok: true, out: n0 - ST.sessions.length });
      }
      if (u.pathname === '/api/lt/adopt') {            // 🤖 把一筆手動單改成自動單：之後照「那個帳號自己」的規則管理（鎖利、停損、到期、一鍵平倉），交易所也補掛止損
        if (SP_ONLY) return send(res, 400, { error: '這個版本只有 🗡 特級交易，手動單不能改成一般自動單' });
        let XA = X;                                      // 👑 擁有者可以在帳號管理後台幫別人改（對方的 Discord 會收到通知）
        if (b.uid && String(b.uid) !== X.uid) {
          if (!owner) return send(res, 403, { error: '只有擁有者可以幫別人改成自動單' });
          const usr = ST.users.find(x => x.uid === String(b.uid)); if (!usr) return send(res, 404, { error: '找不到這個帳號' });
          XA = ctx(usr.uid);
        }
        if (!hasKey(XA)) return send(res, 400, { error: '還沒設定 Bitunix API' });
        await bxPollOne(XA);
        const p = XA.BX.pos.find(x => x.id === String(b.positionId || ''));
        if (!p) return send(res, 404, { error: '交易所上找不到這筆倉位，可能已經平倉了' });
        if (ltOpenTrades(XA).some(t => t.positionId === p.id)) return send(res, 400, { error: '這筆已經是自動單了' });
        if (ltOpenTrades(XA).some(t => t.sym === p.sym)) return send(res, 400, { error: `${p.sym} 已經有一筆自動單，同一個幣只能有一筆` });
        const C = XA.A.lt, px = PX.map[p.sym] || p.entry, roe = p.dir * (px / p.entry - 1) * C.lev * 100;   // 規則一樣用「設定的槓桿」換算
        const t = {
          id: 'lt-adopt-' + Date.now(), sym: p.sym, dir: p.dir, card: '', abN: 0, et: p.ctime > 0 ? p.ctime : Date.now(), lev: p.lev,
          entry: p.entry, qty: p.qty, qty0: p.qty, margin: p.margin, m0: p.margin || C.margin, positionId: p.id, orderId: '', status: 'open', ruleLev: C.lev,
          realized: p.rpnl || 0, fee: p.fee || 0, funding: p.funding || 0, closes: [], locked: false, fav: Math.max(0, roe), adv: Math.min(0, roe), exSL: false, adopted: Date.now(), prec: 0, minQty: 0
        };
        const pr = await ltPair(p.sym).catch(() => null); if (pr) { t.prec = +pr.basePrecision || 0; t.minQty = +pr.minTradeVolume || 0; }
        XA.A.ltTrades.unshift(t); touchLT(XA);
        log('手動單改成自動單', XA.uid, p.sym, XA !== X ? '（擁有者 ' + X.uid + ' 幫他改）' : '');
        const T = TT(XA), k = rk(t, C.lev);
        dcX(XA, `🤖 **手動單改成自動單** ${p.dir > 0 ? '🟢 做多' : '🔴 做空'} **${mdEsc(p.sym)}**（${p.lev}x）\n開倉價 ${fpx(p.entry)}・數量 ${p.qty}\n之後照你的規則管理${XA !== X ? `（擁有者 ${X.uid} 幫你改的）` : ''}：浮盈 **+${pctK(T.tp, k)}%** 開始鎖利、浮虧 **−${pctK(T.sl, k)}%** 停損、持有 ${T.hold} 小時到期`);
        setTimeout(() => ltSyncSL(XA).catch(e => log('補掛止損失敗', XA.uid, e.message)), 500);   // 交易所補掛止損
        return send(res, 200, { ok: true });
      }
      if (u.pathname === '/api/lt/closeAll') {
        // 只平自動下單的倉位：手動開的單（含「符合訊號」）一律不動
        if (!hasKey(X)) return send(res, 400, { error: '還沒設定 Bitunix API 金鑰' });
        if (b.pause) { X.A.lt.on = false; X.A.lt.sp = false; X.LT.pause = { t: Date.now(), why: '一鍵平倉時選擇暫停' }; }
        let pos = X.BX.pos;
        try { pos = bxMapPos(await bxGet('/api/v1/futures/position/get_pending_positions', {}, X.A.bx)); } catch (e) {}   // 先重新讀一次，剛開的自動單也平得到
        const open = ltOpenTrades(X), ids = new Set(open.map(t => t.positionId).filter(Boolean));
        const mine = pos.filter(p => ids.has(p.id) || open.some(t => !t.positionId && t.sym === p.sym && t.dir === p.dir && Math.abs((p.ctime || 0) - t.et) < 2 * 60000 && Math.abs(p.qty - (t.qty0 || t.qty)) <= Math.max(1e-9, (t.qty0 || t.qty) * 1e-6)));
        for (const t of open) { t.pendReason = 'all'; t.pendAt = Date.now(); }
        let ok = 0; const fails = [];
        for (const p of mine) {
          try { await fullClose(X, p, true); ok++; } catch (e2) { fails.push(`${p.sym}（${e2.message}）`); }
          await sleep(300);
        }
        const nMan = pos.length - mine.length;
        touchLT(X); setTimeout(() => bxPollOne(X), 1500);
        dcX(X, `🛑 **一鍵平倉（自動單）**：成功 ${ok} 筆${fails.length ? `，失敗 ${fails.length} 筆：${mdEsc(fails.join('、'))}` : ''}${nMan ? `；手動單 ${nMan} 筆沒有動` : ''}${b.pause ? '，並暫停自動交易' : ''}`);
        if (fails.length) return send(res, 400, { error: `平倉成功 ${ok} 筆，失敗 ${fails.length} 筆：${fails.join('、')}` });
        return send(res, 200, { ok: true, n: ok });
      }
      if (u.pathname === '/api/report/history') { if (REP.busy) return send(res, 409, { error: '正在結算中，請稍等' }); historyReports(Math.min(26, Math.max(1, +b.periods || 15))); return send(res, 200, { ok: true }); }
      if (u.pathname === '/api/report/settle') { if (REP.busy) return send(res, 409, { error: '正在結算中，請稍等' }); settle(true); return send(res, 200, { ok: true }); }
      if (u.pathname === '/api/notify') {
        const N = X.A.notify;                          // 每個帳號自己的 Discord，自己決定開不開
        if (typeof b.webhook === 'string' && b.webhook.trim()) {
          const url = b.webhook.trim().replace(/\?.*$/, '');
          if (!DC_OK(url)) return send(res, 400, { error: 'Webhook 網址格式不對，應該是 https://discord.com/api/webhooks/ 開頭' });
          const r = await fetch(url, { signal: AbortSignal.timeout(15000) }).catch(() => null);   // 先確認這個 Webhook 真的存在
          const j = r ? await r.json().catch(() => ({})) : {};
          if (!r || !r.ok) return send(res, 400, { error: 'Discord 找不到這個 Webhook，可能被刪掉了或網址複製不完整' });
          N.webhook = url; N.name = j.name || 'Webhook';
        }
        for (const k of ['enabled', 'entry', 'exit', 'pat']) if (typeof b[k] === 'boolean') N[k] = b[k];
        if (b.clear) Object.assign(N, DEF_NOTIFY);
        dirty = true;
        return send(res, 200, { ok: true, name: N.name });
      }
      if (u.pathname === '/api/aws') {                 // 💰 AWS 帳單提醒：開關、主機建立日（auto＝自動偵測）
        const A = ST.aws;
        if (typeof b.on === 'boolean') { A.on = b.on; if (b.on) delete A.sent.hello; }
        if (b.created === 'auto') { A.auto = true; A.created = awsDetect() || A.created; }
        else if (b.created !== undefined) {
          const t = +b.created;
          if (!(t > Date.UTC(2020, 0, 1) && t <= Date.now() + DAY)) return send(res, 400, { error: '日期不對' });
          A.auto = false; A.created = t;
        }
        if (b.created !== undefined) { for (const k of Object.keys(A.sent)) if (k.startsWith('free-')) delete A.sent[k]; delete A.sent.hello; }   // 改了日期：免費期提醒重新算
        if (b.price !== undefined) { const v = +b.price; if (!(v > 0 && v < 1000)) return send(res, 400, { error: '金額不對' }); A.price = v; }
        dirty = true; clearTimeout(AWS_T); AWS_T = setTimeout(awsTick, 8000);   // 連續改好幾次只發一則確認
        return send(res, 200, { ok: true, ...awsNext() });
      }
      if (u.pathname === '/api/notify/test') {
        if (!X.A.notify.webhook) return send(res, 400, { error: '還沒儲存 Webhook 網址' });
        const ok = await dcSend('🔔 **合約量化進場**：通知測試成功！之後每次有新訊號進場、結單，都會傳到這個頻道。', X.A.notify, true);
        const st = dcStat(X.A.notify.webhook);
        return ok ? send(res, 200, { ok: true }) : send(res, 400, { error: `傳送失敗：${(st && st.err) || '原因不明'}` });
      }
    }
    send(res, 404, { error: 'not found' });
  } catch (e) { send(res, 500, { error: e.message }); }
}).listen(PORT, HOST, () => log(`伺服器啟動：http://${HOST}:${PORT}（${ADMIN_KEY ? '已設定' : '沒有設定'}管理金鑰）`));

/* ---------------- 主迴圈 ---------------- */
(async () => {
  try { await getJSON(BF + '/fapi/v1/ping'); log('幣安連線正常'); }
  catch (e) { log('連不到幣安：', e.message); }
  for (;;) {
    if (!BTP.run && !SP_ONLY) await scan();             // 🗡 特級專用版不掃 CVD 異常
    else if (SP_ONLY) { try { await btcRefresh(); SCAN.btc = btcNow(); } catch (e) {} }   // 作戰室「情報」還是要看 BTC 方向
    await sleep(Math.max(3, ST.set.everyS || 10) * 1000);
  }
})();
setInterval(trackAll, 60000); setTimeout(trackAll, 5000);
setInterval(pollPx, 3000);
