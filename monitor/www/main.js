// The main page (index.html, data-view="main") and the Finished page (done.html, data-view="done") share this
// script: the main page shows work in progress and the machine, the Finished page what has ended.
const VIEW = document.body.dataset.view || 'main';
const LIVE_STATES = ['running', 'waiting', 'paused'];
const isLive = s => LIVE_STATES.includes(s.state);
const $id = id => document.getElementById(id);
// where a section or card lives: anchors to it work from either page
const hrefFor = (live, anchor) => (live === (VIEW === 'main') ? '' : live ? '/' : '/page/done.html') + '#' + anchor;

// Keep what is on screen in place across a redraw. The page rebuilds its cards every 15-30 s; when a card
// above the reader changes height (or the element the browser anchored to is replaced, and phones do no
// anchoring at all) everything below jumps. So: before the redraw, find the element at the top of the
// viewport, remember the nearest ancestor with an id and the child-index path from it, and its position;
// afterwards, find the same path again and scroll by however far it moved.
function keepScroll(fn){
  if (window.scrollY < 4) { fn(); return; }        // at the top: nothing to keep
  const y = 60, x = Math.min(window.innerWidth / 2, 400);
  let el = document.elementFromPoint(x, y), path = [];
  while (el && el !== document.body && !el.id) { const p = el.parentElement; if (!p) break; path.unshift([...p.children].indexOf(el)); el = p; }
  if (!el || !el.id || el === document.body) { fn(); return; }
  const id = el.id, target = () => { let e = $id(id); for (const i of path) { if (!e || !e.children[i]) break; e = e.children[i]; } return e; };
  const before = target().getBoundingClientRect().top;
  fn();
  const fix = () => { const t = target(); if (t) { const d = t.getBoundingClientRect().top - before; if (Math.abs(d) >= 1) window.scrollBy(0, d); } };
  fix();
  // uPlot sizes a new chart in a microtask, after fn() returns: measure again just before the frame is painted
  requestAnimationFrame(fix);
}

const TZ = 'Europe/Berlin', tzName = t => new Intl.DateTimeFormat('en-GB',{timeZone:'Europe/Berlin',timeZoneName:'short'}).formatToParts(new Date(t*1000)).find(x=>x.type==='timeZoneName').value.replace('GMT+1','CET').replace('GMT+2','CEST');
const fmtT = t => new Date(t*1000).toLocaleTimeString('de-DE',{timeZone:TZ,hour:'2-digit',minute:'2-digit'});
const fmtDay = t => new Date(t*1000).toLocaleDateString('en-CA',{timeZone:TZ});
const fmtAt = t => (fmtDay(t)===fmtDay(Date.now()/1000) ? '' : fmtDay(t)+' ') + fmtT(t) + ' ' + tzName(t);
const fmtSpan = (a, b) => b - a < 60 ? fmtAt(a) : fmtDay(a)!==fmtDay(b) ? fmtAt(a) + ' – ' + fmtAt(b)
  : (fmtDay(a)===fmtDay(Date.now()/1000) ? '' : fmtDay(a)+' ') + fmtT(a) + '–' + fmtT(b) + ' ' + tzName(b);
const esc = s => String(s??'').replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const ago = s => s<90 ? `${s} s ago` : s<5400 ? `${Math.round(s/60)} min ago` : `${(s/3600).toFixed(1)} h ago`;
const fmtWd = t => new Date(t*1000).toLocaleDateString('en-GB',{timeZone:TZ,weekday:'short'});
const xTicks = (u, splits) => { const span = u.scales.x.max - u.scales.x.min;
  return splits.map(v => span > 18*3600 ? fmtWd(v) + ' ' + fmtT(v) : fmtT(v)); };
const lastIdx = u => u.data[0].length - 1;
const css = v => getComputedStyle(document.documentElement).getPropertyValue(v).trim();
const RANGES = [['30 min',1800],['1 h',3600],['3 h',10800],['12 h',43200],['48 h',172800]];
const store = {get(k,d){ try { return localStorage.getItem(k) ?? d; } catch(e) { return d; } }, set(k,v){ try { localStorage.setItem(k,v); } catch(e) {} }};
let range = +store.get('monitor.range', 3600);
let view = null;            // {min, max} while zoomed in by dragging; null: follow the range
const selected = {};        // section id -> phase shown in its chart
let last = null, charts = {}, chartKey = '';

// ---- range buttons ----
const rbox = $id('ranges') || document.createElement('div');
rbox.innerHTML = RANGES.map(([l,s]) => `<button data-s="${s}" aria-pressed="${s===range}">${l}</button>`).join('');
rbox.onclick = e => { const b = e.target.closest('button'); if (!b) return;
  range = +b.dataset.s; store.set('monitor.range', range); view = null;
  rbox.querySelectorAll('button').forEach(x => x.setAttribute('aria-pressed', x===b)); applyView(); };
if ($id('zoomed')) $id('zoomed').onclick = () => { view = null; applyView(); };

function applyView(){
  const now = last ? last.updated : Date.now()/1000;
  const [min, max] = view ? [view.min, view.max] : [now - range, now];
  for (const u of Object.values(charts)) u.setScale('x', {min, max});
  if ($id('zoomed')) $id('zoomed').hidden = !view;
}

// ---- charts ----
function baseOpts(el, height, series, yRange, fmt){
  return {
    width: Math.max(260, el.clientWidth), height,
    tzDate: ts => uPlot.tzDate(new Date(ts*1e3), TZ),
    cursor: {y: false, sync: {key: 'sys', setSeries: false}, drag: {x: true, y: false, setScale: false}, points: {size: 6}},
    select: {show: true},
    legend: {live: true},
    scales: {x: {time: true}, y: {range: yRange}},
    axes: [
      {stroke: css('--text-muted'), grid: {stroke: css('--grid'), width: 1}, ticks: {stroke: css('--grid')}, font: '11px system-ui', values: xTicks, space: 60},
      {stroke: css('--text-muted'), grid: {stroke: css('--grid'), width: 1}, ticks: {show: false}, font: '11px system-ui', size: 46,
       values: (u, vals) => vals.map(v => fmt(v))},
    ],
    series: [{value: (u, v, si, idx) => idx == null ? 'latest' : fmtAt(v)}, ...series],
    hooks: {
      setSelect: [u => { if (u.select.width < 4) return;
        const min = u.posToVal(u.select.left, 'x'), max = u.posToVal(u.select.left + u.select.width, 'x');
        u.setSelect({left: 0, top: 0, width: 0, height: 0}, false);
        view = {min, max}; applyView(); }],
      ready: [u => u.over.addEventListener('dblclick', () => { view = null; applyView(); })],
    },
  };
}

// stacked areas: series are drawn top first, each filled down to zero, so lower ones paint over
function stacked(el, height, x, groups, raw, labelOf, colorOf, fmt, unit, yRange){
  const cum = []; let acc = x.map(() => 0);
  for (const g of groups) { acc = acc.map((a, i) => raw[g][i] == null ? null : (a ?? 0) + raw[g][i]); cum.push(acc); }
  const order = groups.map((g, i) => i).reverse();
  const series = order.map(i => ({label: labelOf(groups[i]), stroke: css(colorOf(groups[i])), fill: css(colorOf(groups[i])), width: 1,
    // u._raw: upsert reuses a chart and only swaps its data, so the legend must not keep the first build's values
    value: (u, v, si, idx) => { const j = idx ?? lastIdx(u), r = (u._raw || raw)[groups[i]][j]; return r == null ? '—' : fmt(r) + ' ' + unit; }}));
  const data = [x, ...order.map(i => cum[i])];
  return {opts: baseOpts(el, height, series, yRange, fmt), data, raw};
}

function lines(el, height, x, defs, fmt, unit, yRange){
  const series = defs.map(d => ({label: d.label, stroke: css(d.color), width: 2,
    value: (u, v, si, idx) => { const r = idx == null ? u.data[si][lastIdx(u)] : v; return r == null ? '—' : fmt(r) + unit; }}));
  return {opts: baseOpts(el, height, series, yRange, fmt), data: [x, ...defs.map(d => d.ys)]};
}

function upsert(id, built){
  const el = document.getElementById(id);
  if (charts[id] && charts[id]._key === built.key) { charts[id]._raw = built.raw; charts[id].setData(built.data, false); return; }
  if (charts[id]) charts[id].destroy();
  el.innerHTML = '';
  charts[id] = new uPlot(built.opts, built.data, el);
  charts[id]._key = built.key;
  charts[id]._raw = built.raw;
}


function drawSystem(sy){
  if (!$id('c-mem')) return;
  const M = sy.machine || [], lastRow = M.length ? M[M.length-1] : null;
  // fixed categories (monitor.CATS): where a process lives, not which section claims it
  const CAT_COLOR = {lean: '--series-1', queue: '--series-2', claude: '--series-4', rest: '--rest'};
  const groups = ['lean', 'queue', 'claude', 'rest'];
  const labelOf = g => sy.labels[g] || g;
  const colorOf = g => CAT_COLOR[g] || '--rest';
  const key = groups.join('|') + '|' + Object.keys(sy.labels).map(k => sy.labels[k]).join('|') + '|' + document.documentElement.clientWidth + '|' + matchMedia('(prefers-color-scheme: dark)').matches;
  if (key !== chartKey) { for (const u of Object.values(charts)) u.destroy(); charts = {}; chartKey = key; }
  const x = M.map(r => r.t), memTotal = lastRow ? lastRow.total : 64, cores = sy.cores_total || 32;
  const memRaw = {}, cpuRaw = {};
  for (const g of groups) { memRaw[g] = M.map(r => r.mem[g] ?? 0); cpuRaw[g] = M.map(r => r.cpu ? (r.cpu[g] ?? 0) : null); }
  const H = 220;
  let b = stacked(document.getElementById('c-mem'), H, x, groups, memRaw, labelOf, colorOf, v => v.toFixed(1), 'GiB', [0, memTotal]); b.key = key; upsert('c-mem', b);
  // CPU: scaled to what is visible, so a core or two of use is not lost against 32
  b = stacked(document.getElementById('c-cpu'), H, x, groups, cpuRaw, labelOf, colorOf, v => v.toFixed(1), 'cores',
              (u, mn, mx) => [0, Math.min(cores, Math.max(1, Math.ceil((mx || 0) * 1.15)))]); b.key = key; upsert('c-cpu', b);
  // swap: recorded since 2026-10-30, so older rows have none; scale to the swap size
  const swapTotal = sy.swap_total_gib || (lastRow && lastRow.swap_total) || 1;
  b = lines(document.getElementById('c-swap'), H, x, [{label: 'swap used', color: '--series-5', ys: M.map(r => r.swap ?? null)}], v => v.toFixed(1), ' GiB',
            [0, swapTotal]); b.key = key; upsert('c-swap', b);
  b = lines(document.getElementById('c-load'), H, x, [{label: 'load', color: '--series-1', ys: M.map(r => r.load1)}], v => v.toFixed(1), '',
            (u, mn, mx) => [0, Math.max(1, Math.ceil((mx || 0) * 1.15))]); b.key = key; upsert('c-load', b);
  // GPU (since 2026-12-20): busy % = mean of 1 s readings over each 30 s sample, plus that sample's peak;
  // memory = VRAM carve-out + GTT (system RAM mapped for the APU's GPU)
  if ($id('c-gpu')){
    const gr = M.map(r => r.gpu || null), lg = lastRow && lastRow.gpu;
    b = lines($id('c-gpu'), H, x, [
          {label: 'busy (30 s mean)', color: '--series-1', ys: gr.map(g => g && g.busy != null ? g.busy : null)},
          {label: 'peak (1 s)', color: '--series-3', ys: gr.map(g => g && g.busy_max != null ? g.busy_max : null)}],
          v => v.toFixed(0), '%', [0, 100]); b.key = key; upsert('c-gpu', b);
    const gtot = (lg && lg.mem_total) || 64;
    b = lines($id('c-gpumem'), H, x, [{label: 'GPU memory', color: '--series-4', ys: gr.map(g => g && g.mem != null ? g.mem : null)}],
          v => v.toFixed(1), ' GiB', (u, mn, mx) => [0, Math.min(gtot, Math.max(1, Math.ceil((mx || 0) * 1.15)))]); b.key = key; upsert('c-gpumem', b);
    $id('s-gpu').textContent = lg && lg.busy != null ? `now ${lg.busy.toFixed(0)}% (peak ${lg.busy_max}% in the last 30 s) · history starts 20 Dec` : 'no GPU reading';
    $id('s-gpumem').textContent = lg && lg.mem != null ? `now ${lg.mem.toFixed(1)} of ${gtot} GiB the GPU can map (VRAM carve-out + GTT in system RAM; scale fits the visible range)` : 'no GPU reading';
  }
  // network (net.py, since 2026-12-31): pings every 5 s, traffic of the default interface, Wi-Fi signal and rates
  if ($id('c-ping')){
    const nr = M.map(r => r.net || {}), ln = (lastRow && lastRow.net) || {}, col = f => nr.map(n => f(n) ?? null);
    const up = floor => (u, mn, mx) => [0, Math.max(floor, Math.ceil((mx || 0) * 1.15))];
    const put = (id, defs, fmt, unit, range) => { const c = lines($id(id), H, x, defs, fmt, unit, range); c.key = key; upsert(id, c); };
    const ms = p => !p ? '—' : p.ms == null ? 'no reply' : `${p.ms.toFixed(0)} ms${p.loss ? ` (${p.loss}% lost)` : ''}`;
    put('c-ping', [{label: 'router', color: '--series-1', ys: col(n => n.router && n.router.ms)},
      {label: 'internet', color: '--series-2', ys: col(n => n.inet && n.inet.ms)},
      {label: 'router, worst', color: '--series-3', ys: col(n => n.router && n.router.max)}], v => v.toFixed(0), ' ms', up(50));
    $id('s-ping').textContent = `now router ${ms(ln.router)}, internet ${ms(ln.inet)} · median of a ping every 5 s · router slow: our Wi-Fi or network; only the internet slow: the provider`;
    put('c-net', [{label: 'received', color: '--series-1', ys: col(n => n.rx)}, {label: 'sent', color: '--series-2', ys: col(n => n.tx)}],
      v => v.toFixed(1), ' Mbit/s', up(5));
    $id('s-net').textContent = ln.rx == null ? 'no reading yet' : `now ${ln.rx.toFixed(1)} Mbit/s received, ${ln.tx.toFixed(1)} sent on ${ln.dev} (what is used, not what is possible)`;
    const wifi = nr.some(n => n.signal != null);
    document.querySelectorAll('.wifi').forEach(e => { e.hidden = !wifi; });
    if (wifi) {
      put('c-signal', [{label: 'signal', color: '--series-1', ys: col(n => n.signal)}], v => v.toFixed(0), ' dBm', [-90, -30]);
      $id('s-signal').textContent = ln.signal == null ? 'not on Wi-Fi now' : `now ${ln.signal} dBm at ${ln.freq < 3000 ? '2.4' : ln.freq < 5925 ? '5' : '6'} GHz · higher is better; below about −75 the link gets slow`;
      put('c-link', [{label: 'receive', color: '--series-1', ys: col(n => n.rx_link)}, {label: 'send', color: '--series-2', ys: col(n => n.tx_link)}],
        v => v.toFixed(0), ' Mbit/s', up(50));
      $id('s-link').textContent = ln.rx_link == null ? 'no reading' : `now ${ln.rx_link} Mbit/s receive, ${ln.tx_link ?? '—'} send · the radio's negotiated rate; real downloads are well below it`;
    }
  }
  const P = sy.psi || [], lp = P.length ? P[P.length-1] : null;
  b = lines(document.getElementById('c-psi'), H, P.map(r => r[0]), [
        {label: 'memory (full)', color: '--series-4', ys: P.map(r => r[3])},
        {label: 'I/O (full)', color: '--series-2', ys: P.map(r => r[5])},
        {label: 'CPU (some)', color: '--series-1', ys: P.map(r => r[1])}], v => v.toFixed(1), '%',
        (u, mn, mx) => [0, Math.max(5, Math.ceil((mx || 0) * 1.15))]); b.key = key; upsert('c-psi', b);
  applyView();
  if (lp) document.getElementById('s-psi').textContent = `Share of time tasks waited (10 s average). "Full": every task waited, which is what makes the box freeze; the banner fires at memory 5%, I/O 20%. Now: memory ${lp[3].toFixed(1)}%, I/O ${lp[5].toFixed(1)}%, CPU ${lp[1].toFixed(1)}%`;
  if (lastRow){
    const used = Object.values(lastRow.mem).reduce((a,b)=>a+b,0);
    const swap = sy.swap_total_gib ? ` · swap ${(sy.swap_total_gib - sy.swap_free_gib).toFixed(1)} of ${sy.swap_total_gib} GiB used` : '';
    document.getElementById('s-mem').textContent = `now ${used.toFixed(1)} of ${memTotal} GiB in use · ${sy.free_gib} GiB available${swap}`;
    if (lastRow.cpu) document.getElementById('s-cpu').textContent = `now ${Object.values(lastRow.cpu).reduce((a,b)=>a+b,0).toFixed(1)} of ${cores} cores busy (scale fits the visible range)`;
    document.getElementById('s-swap').textContent = sy.swap_total_gib
      ? `now ${(sy.swap_total_gib - sy.swap_free_gib).toFixed(1)} of ${sy.swap_total_gib} GiB used (Lean spills here when RAM fills; history starts 30 Oct)` : 'no swap configured';
    document.getElementById('s-load').textContent = `now ${lastRow.load1.toFixed(2)} on ${cores} cores`;
  }
  const L = sy.lean || [];
  document.getElementById('lean').innerHTML = L.length ? `<p class="chart-sub">${L.filter(r=>/^lean\b/.test(r.what)).length} Lean, ${L.filter(r=>/^lake\b/.test(r.what)).length} lake</p>` + procTable(L, true) : '<p class="empty">No Lean running.</p>';
}

// ---- disk: hourly category rows (monitor.disk_scan), its own range (days, not the system charts' hours) ----
const DISK_GROUPS = ['lean_build', 'lean_lib', 'jobs', 'sources', 'cache', 'rest'];
const DISK_COLOR = {lean_build: '--series-1', lean_lib: '--series-3', jobs: '--series-2', sources: '--series-4', cache: '--disk-5', rest: '--rest'};
const DISK_RANGES = [['2 days',172800],['7 days',604800],['30 days',2592000]];
let diskRange = +store.get('monitor.diskRange', 604800), diskView = null, diskChart = null, diskKey = '';
const dbox = $id('disk-ranges') || document.createElement('div');
dbox.innerHTML = DISK_RANGES.map(([l,s]) => `<button data-s="${s}" aria-pressed="${s===diskRange}">${l}</button>`).join('');
dbox.onclick = e => { const b = e.target.closest('button'); if (!b) return;
  diskRange = +b.dataset.s; store.set('monitor.diskRange', diskRange); diskView = null;
  dbox.querySelectorAll('button').forEach(x => x.setAttribute('aria-pressed', x===b)); diskApply(); };
if ($id('disk-zoomed')) $id('disk-zoomed').onclick = () => { diskView = null; diskApply(); };
function diskApply(){
  if (!diskChart) return;
  const now = last ? last.updated : Date.now()/1000;
  diskChart.setScale('x', diskView || {min: now - diskRange, max: now});
  document.getElementById('disk-zoomed').hidden = !diskView;
}
const fmtDate = t => new Date(t*1000).toLocaleDateString('en-GB',{timeZone:TZ,weekday:'short',day:'numeric',month:'short'});
const diskTicks = (u, splits) => (u.scales.x.max - u.scales.x.min) > 3*86400 ? splits.map(fmtDate) : xTicks(u, splits);
const gib = v => v == null ? '—' : v.toFixed(1) + ' GiB';
const delta = v => v == null ? '—' : (v >= 0.05 ? '+' : v <= -0.05 ? '−' : '±') + Math.abs(v).toFixed(1) + ' GiB';

function drawDisk(d){
  if (!$id('c-disk')) return;
  const R = (d && d.rows) || [], now = d && d.now, labels = (d && d.labels) || {};
  const sub = document.getElementById('disk-sub'), lastR = R.length ? R[R.length-1] : null;
  sub.textContent = (now ? `now ${now.used.toFixed(1)} of ${now.total.toFixed(0)} GiB used · ${now.free.toFixed(1)} GiB free` : 'no reading')
    + (lastR ? ` · categories last measured ${fmtAt(lastR.t)}${lastR.secs != null ? ` (took ${lastR.secs} s)` : ''}` : ' · first category measurement pending (hourly, about 15 s)');
  const el = document.getElementById('c-disk');
  if (!R.length) { el.innerHTML = '<p class="empty">No measurement yet.</p>'; document.getElementById('disk-table').innerHTML = ''; return; }
  const x = R.map(r => r.t), raw = {};
  for (const g of DISK_GROUPS) raw[g] = R.map(r => r.cats[g] ?? null);
  const total = (now && now.total) || lastR.total;
  const b = stacked(el, 240, x, DISK_GROUPS, raw, g => labels[g] || g, g => DISK_COLOR[g], v => v.toFixed(0), 'GiB', [0, total]);
  // its own zoom and no cursor sync: the system charts' range is hours, this one days
  delete b.opts.cursor.sync;
  b.opts.axes[0].values = diskTicks;
  b.opts.axes[0].space = 100;          // a day apart at 7 days, so a date is not printed twice
  b.opts.hooks = {
    setSelect: [u => { if (u.select.width < 4) return;
      diskView = {min: u.posToVal(u.select.left, 'x'), max: u.posToVal(u.select.left + u.select.width, 'x')};
      u.setSelect({left: 0, top: 0, width: 0, height: 0}, false); diskApply(); }],
    ready: [u => u.over.addEventListener('dblclick', () => { diskView = null; diskApply(); })]};
  b.opts.series[0].value = (u, v, si, idx) => idx == null ? 'latest' : fmtAt(v);
  const key = document.documentElement.clientWidth + '|' + matchMedia('(prefers-color-scheme: dark)').matches + '|' + DISK_GROUPS.map(g => labels[g]).join('|');
  if (diskChart && diskKey === key) { diskChart._raw = b.raw; diskChart.setData(b.data, false); }
  else { if (diskChart) diskChart.destroy(); el.innerHTML = ''; diskChart = new uPlot(b.opts, b.data, el); diskKey = key; diskChart._raw = b.raw; }
  diskApply();
  // the table: every category now and its change over a day and a week (also the chart's text view)
  const ago = s => { const t = lastR.t - s; const r = R.find(r => r.t >= t - 1800); return r && r.t <= t + 1800 ? r : null; };
  const d1 = ago(86400), d7 = ago(7*86400);
  const row = (name, sw, v, a, b) => `<span>${sw}${esc(name)}</span><span class="r">${gib(v)}</span><span class="r">${a}</span><span class="r">${b}</span>`;
  const sw = g => `<i class="sw" style="background:var(${DISK_COLOR[g]})"></i>`;
  document.getElementById('disk-table').innerHTML =
    '<span class="h">Category (last measurement)</span><span class="h r">Size</span><span class="h r">Change, 24 h</span><span class="h r">Change, 7 days</span>' +
    DISK_GROUPS.slice().reverse().map(g => row(labels[g] || g, sw(g), lastR.cats[g],
      d1 ? delta(lastR.cats[g] - (d1.cats[g] ?? 0)) : '—', d7 ? delta(lastR.cats[g] - (d7.cats[g] ?? 0)) : '—')).join('') +
    `<span class="tot">In use</span><span class="r tot">${gib(lastR.used)}</span><span class="r tot">${d1 ? delta(lastR.used - d1.used) : '—'}</span><span class="r tot">${d7 ? delta(lastR.used - d7.used) : '—'}</span>`;
}

// redraw for a new width only: phones fire resize when the address bar shows or hides while scrolling
let lastWidth = document.documentElement.clientWidth;
const redrawAll = () => { if (last) keepScroll(() => { chartKey = ''; drawSystem(last.system); drawDisk(last.system.disk); drawSections(last.sections || []); if (typeof drawQuota === 'function') drawQuota(); }); };
window.addEventListener('resize', () => { clearTimeout(window._rz); window._rz = setTimeout(() => {
  const w = document.documentElement.clientWidth; if (w === lastWidth) return; lastWidth = w; redrawAll(); }, 200); });
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', redrawAll);

// ---- page ----
// a part whose data this machine does not have (monitor.py features) is hidden, not shown empty
const has = f => !last || !last.features || last.features[f] !== false;
const showFeatures = () => document.querySelectorAll('[data-needs]').forEach(e => { e.style.display = has(e.dataset.needs) ? '' : 'none'; });
async function load(){
  let s; try { s = await (await fetch('/status.json?'+Date.now())).json(); } catch(e) { return; }
  if (!s.updated) return;
  last = s;
  keepScroll(() => {
    showFeatures();
    $id('h1').textContent = (s.host||'machine') + (VIEW === 'done' ? ' monitor: finished work' : VIEW === 'section' ? (GROUP ? ' monitor: one agent' : ' monitor: one section') : VIEW === 'system' ? ' monitor: system' : ' monitor');
    if (VIEW !== 'section') $id('upd').textContent = 'Updated ' + fmtAt(s.updated) + ' · refreshes every 30 s';
    const al = $id('alarm');
    al.hidden = !s.alerts.length;
    $id('favicon').href = s.alerts.length ? '/favicon-alarm.svg' : '/favicon.svg';
    al.innerHTML = s.alerts.length ? `<b>${esc(s.host||'machine')} needs attention</b><ul>${s.alerts.map(a=>`<li>${esc(a)}</li>`).join('')}</ul>` : '';
    const pr = $id('problems'), P = s.problems || [];
    if (pr) { pr.hidden = !P.length; pr.textContent = P.length ? 'Section files the page could not read: ' + P.join('; ') : ''; }
    const C = s.cleared || [];
    if ($id('cleared-box')) {
      $id('cleared-box').hidden = !C.length;
      $id('cleared').innerHTML = C.map(e => `<li><span class="when">${esc(fmtSpan(e.first, e.last))}</span> · ${e.what==='machine'?'':esc(e.what)+': '}${esc(e.text)}${e.what!=='machine' && e.n>1 ? ` · ${e.n} checks` : ''}</li>`).join('');
    }
    drawSystem(s.system);
    drawDisk(s.system.disk);
    drawSections(s.sections||[]);
    if (typeof drawQuota === 'function') drawQuota();
    if (typeof drawGlance === 'function') { drawGlance(); drawNeeds(); }
    if (typeof drawFinishedLinks === 'function') drawFinishedLinks();
  });
}

function procTable(rows, withCwd){
  if (!rows.length) return '';
  return '<div class="run"><span class="h">Process</span><span class="h r">CPU</span><span class="h r" title="Private memory (Pss_Anon)">Own memory</span><span class="h r sh" title="Memory-mapped files such as .olean (Pss_File): shared page cache">+ shared files</span><span class="h r">Running for</span>' +
    rows.map(r => `<span>${esc(r.what)}</span><span class="r">${r.cores==null?'':(r.cores*100).toFixed(0)+'%'}</span><span class="r">${r.own_gib.toFixed(1)} GiB</span><span class="r sh">${r.shared_gib.toFixed(1)} GiB</span><span class="r">${r.age_min<90?r.age_min.toFixed(0)+' min':(r.age_min/60).toFixed(1)+' h'}</span>` +
      (withCwd && r.cwd ? `<span class="c">pid ${r.pid} in ${esc(r.cwd)}</span>` : '')).join('') + '</div>';
}

const secCharts = {}, secZoom = {};   // a progress chart keeps its zoom across refreshes
// Card types (section.py kind_of): who writes the card's state, so how far to trust "running". The icon sits in the
// card's upper-right corner; drawKinds writes the legend.
const KINDS = {
  agent: ['Agent', 'a headless Claude; state from its launcher', '<rect x="3" y="6" width="12" height="9" rx="2"/><path d="M9 6V3M6.5 10v1.5M11.5 10v1.5"/>'],
  carve: ['Carve', 'a carve pipeline; state from its driver', '<path d="M6.3 11.2 14 3M11.7 11.2 4 3"/><circle cx="5" cy="13" r="2.2"/><circle cx="13" cy="13" r="2.2"/>'],
  job: ['Job', 'a plain process; state from systemd', '<rect x="2" y="3" width="14" height="12" rx="2"/><path d="m5 7 2.5 2L5 11M9.5 11.5H13"/>'],
  script: ['Script', 'a service, timer or tool; state from its last update', '<circle cx="9" cy="9" r="6.5"/><path d="M9 5v4l2.8 1.8"/>'],
  report: ['Report', 'written by a Claude; as true as its last update', '<path d="M3 15l.8-3.4L12 3.4l2.6 2.6-8.2 8.2zM10.3 5.1l2.6 2.6"/>'],
};
const kindSvg = k => `<svg viewBox="0 0 18 18" width="18" height="18" aria-hidden="true">${KINDS[k][2]}</svg>`;
const kindIcon = k => KINDS[k] ? `<span class="kind" role="img" aria-label="${KINDS[k][0]} card" title="${KINDS[k][0]}: ${KINDS[k][1]}">${kindSvg(k)}</span>` : '';
{ const el = $id('kinds'); if (el) el.innerHTML = 'Card types: ' + Object.keys(KINDS).map(k => `<span>${kindSvg(k)}<b>${KINDS[k][0]}</b> ${KINDS[k][1]}</span>`).join(''); }

// The single-section page (/page/section.html?id=<section id>, data-view="section") shows one card on its own.
const SEC_ID = VIEW === 'section' ? new URLSearchParams(location.search).get('id') : null;
// /page/section.html?agent=<name>: one agent's group on its own, the same quiet way (2026-12-02, dbenbenn: "on its
// own" for each group rather than for the cards in it)
const GROUP = VIEW === 'section' && !SEC_ID ? new URLSearchParams(location.search).get('agent') : null;
const SOLO = !!(SEC_ID || GROUP);
const groupHref = n => '/page/section.html?agent=' + encodeURIComponent(n);
const secHref = id => '/page/section.html?id=' + encodeURIComponent(id);
if (SEC_ID) { const ph = store.get('monitor.secPhase.' + SEC_ID, null); if (ph) selected[SEC_ID] = ph; }   // its chart's phase, remembered
// A card is built once and then updated in place, slot by slot: a slot's HTML is replaced only when it differs,
// an empty slot is hidden, and the chart gets new data instead of being rebuilt. So a refresh changes only the
// pixels whose content changed (dbenbenn 2026-11-17: watching one carve's card, any other change draws the eye).
const SLOTS = ['head', 'meta', 'note', 'alerts', 'warns', 'job', 'phases', 'running', 'chartbox', 'tail'];
function setSlot(el, html){ if (el._html === html) return; el._html = html; el.innerHTML = html; el.hidden = !html; }
function sectionCard(s){
  let card = $id('sec-' + s.id);
  if (card) return card;
  card = document.createElement('section');
  card.className = 'card'; card.id = 'sec-' + s.id; card.setAttribute('aria-labelledby', 'h-' + s.id);
  card.innerHTML = SLOTS.map(k => `<div class="slot-${k}" hidden></div>`).join('');
  card.querySelector('.slot-phases').onclick = e => { const el = e.target.closest('.ph'); if (!el) return;
    selected[s.id] = el.dataset.name; if (SEC_ID) store.set('monitor.secPhase.' + SEC_ID, el.dataset.name); keepScroll(() => drawSections(last.sections)); };
  if (VIEW === 'section') {   // the process table changes every 30 s: folded, the open state remembered
    const r = card.querySelector('.slot-running');
    r.innerHTML = '<details class="runbox"><summary></summary><div></div></details>'; r._html = null;
    const d = r.firstChild; d.open = store.get('monitor.secRunOpen', '0') === '1';
    d.ontoggle = () => store.set('monitor.secRunOpen', d.open ? '1' : '0');
  }
  return card;
}
// The shown agent a section belongs to (agents.js groups): a carve it works on (its card's carve rows, or the
// carve dir under its own dir), its own section (<agent>), its wrapper's (headless-<agent>), or one whose owner
// is its queue worker. Main page: the running agents; Finished page: the ones that ended.
function sectionOwner(s, A){
  if (!A) return null;
  for (const a of A) {
    const carve = s.id.startsWith('carve-') && ((a.phases && a.phases.dirs.some(d => d.section === s.id)) || (s.agent && s.agent.name === a.name));
    const own = s.id === a.name || s.id === 'headless-' + a.name || (s.owner || '').startsWith('queue worker ' + a.name + ',') || s.owner === 'queue worker ' + a.name;
    // what it created: a report, or a job, which may outlive it (monitor.py parent_name)
    const child = !!s.parent && s.parent.name === a.name;
    if (carve || own || child) return {name: a.name, carve, job: child && !!s.job};
  }
  return null;
}
const agentsOf = which => typeof agentsData !== 'undefined' && agentsData ? (which === 'group'
  ? [...agentsData.running, ...agentsData.recent].filter(a => a.name === GROUP) : agentsData[which]) : null;
// whether a section is drawn on the main page: live, or belonging to a running agent (its failed carve, say)
// The proof queue has a line under the agents' tiles instead of a card (agents.js queueLine); its card is on its own page.
const linedUp = s => s.id === 'oai-queue' && isLive(s) && typeof agentsData !== 'undefined' && !!(agentsData && agentsData.queue && agentsData.queue.counts);
const secLink = s => linedUp(s) ? secHref(s.id) : hrefFor(secOnMain(s), 'h-' + s.id);
const secOnMain = s => isLive(s) || !!sectionOwner(s, agentsOf('running'));

function drawSections(all){
  const box = $id('sections');
  if (!box) return;
  const secs = SEC_ID ? all.filter(s => s.id === SEC_ID) : GROUP ? all.filter(s => sectionOwner(s, agentsOf('group')))
    : all.filter(s => secOnMain(s) === (VIEW === 'main') && !linedUp(s));
  const keep = new Set(secs.map(s => 'sec-' + s.id));
  for (const c of [...document.querySelectorAll('section.card[id^="sec-"]')]) if (!keep.has(c.id)) {
    const k = c.id.slice(4); if (secCharts[k]) { secCharts[k].destroy(); delete secCharts[k]; delete secZoom[k]; }
    c.remove();
  }
  // where each card goes: its agent's group (open: a live carve or job, or anything with an alert or STALE; folded:
  // the rest, so on the Finished page every finished carve), else the sections list. A job that failed or was
  // stopped while its agent runs reads "waiting" (monitor.py handled_by) but nothing runs: folded (dbenbenn
  // 2026-12-25: q685-r12-s had over 50 such cards open)
  const A = SEC_ID ? null : agentsOf(GROUP ? 'group' : VIEW === 'main' ? 'running' : 'recent');
  const place = new Map(), folded = new Map(), grouped = new Set();
  for (const s of secs) {
    const o = sectionOwner(s, A), g = o && $id('grp-' + o.name);
    if (g) grouped.add(s.id);
    const open = o && (((o.carve || (o.job && !s.handled_by)) && isLive(s)) || (s.alerts || []).length || s.stale);
    const target = !g ? box : g.querySelector(open ? '.agsecs' : '.agfoldbox');
    if (g && !open) { if (!folded.has(g)) folded.set(g, []); folded.get(g).push(s); }
    if (!place.has(target)) place.set(target, []);
    place.get(target).push(s);
  }
  for (const g of document.querySelectorAll('.aggroup')) {
    const f = folded.get(g) || [], d = g.querySelector('.agfold');
    d.hidden = !f.length;
    const dead = f.filter(s => s.job && s.handled_by).length;
    const sum = f.length ? `${f.length === 1 ? 'Its other section' : `Its ${f.length} other sections`}${dead ? ` (${dead} failed or stopped job${dead === 1 ? '' : 's'})` : ''}: ` + f.map(s => {
      const p = (s.phases || [])[0]; return `${carveView(s).title}${p ? ` (${p.name} ${countOf(p)})` : ''}`; }).join(' · ') : '';
    if (d.firstChild.textContent !== sum) d.firstChild.textContent = sum;
  }
  const loose = place.get(box) || [];
  const empty = $id('sec-empty');
  if (GROUP) { if (empty) empty.remove(); }
  else if (!loose.length) {
    const msg = SEC_ID ? `No section <code>${esc(SEC_ID)}</code> right now: it ended more than a day ago or never existed. <a href="/">The whole monitor</a>`
      : secs.length ? 'Every section here belongs to a headless agent and is shown under it above.'
      : VIEW === 'main' ? 'No work in progress has a section right now.' : 'Nothing has finished in the last 24 hours.';
    if (!empty) box.insertAdjacentHTML('afterbegin', `<section class="card" id="sec-empty"><p class="empty"></p></section>`);
    const p = $id('sec-empty').querySelector('p'); if (p.innerHTML !== msg) p.innerHTML = msg;
  } else if (empty) empty.remove();
  if (!secs.length) return;
  for (const [target, list] of place) list.forEach((s, i) => {
    const card = sectionCard(s);
    if (target.children[i] !== card) target.insertBefore(card, target.children[i] || null);
  });
  secs.forEach(s => {
    const card = sectionCard(s);
    const slot = k => card.querySelector('.slot-' + k);
    const ph = s.phases||[];
    const cv = carveView(s);
    const G = (s.goals || []).filter(g => g.url);   // the prove2.me goals a carve works towards (monitor: carve_goals)
    const goals = G.length ? `goal${G.length > 1 ? 's' : ''} ` + G.map(g => `<a href="${esc(g.url)}" title="${esc(g.name)} on prove2.me"><code>${esc(g.name)}</code></a>`).join(', ') : '';
    // the section's id, as hand-offs, logs and section.py name it, so ^F finds the card (dbenbenn 2026-12-22)
    const sid = `<code title="The section's id">${esc(s.id)}</code>`;
    const meta = [sid, goals, cv.worker, cv.owner ?? (s.owner?esc(s.owner):''), madeBy(s), s.note_old ? `this note is ${fmtDur(s.age_secs)} old; its agent was active ${ago(Math.max(0, Math.round(last.updated - s.parent.active)))}` : SOLO || s.job ? '' : 'updated '+ago(s.age_secs), s.step_log ? `<a href="${esc(s.step_log.url)}" target="_blank" rel="noopener" title="The log of the step the carve stopped at">${esc(s.step_log.step)} log</a>` : '', ...(s.links||[]).map(l=>`<a href="${esc(l.url)}">${esc(cv.relabel(l))}</a>`)].filter(Boolean).join(' · ');
    setSlot(slot('head'), `<h2 id="h-${esc(s.id)}">${kindIcon(s.kind)}${esc(cv.title)}${stateBadge(s)}${s.no_process ? `<span class="st stale" title="None of the processes this section declares is running (noticed ${esc(fmtAt(s.no_process))}): it may have died without saying so">NO PROCESS</span>` : ''}${s.silent ? `<span class="st stale" title="Nothing in its log since ${esc(fmtAt(s.silent))}">SILENT</span>` : ''}${s.stale?`<span class="st stale" title="No update for ${Math.round(s.age_secs/60)} min: has its producer stopped?">STALE</span>`:''}${SOLO || grouped.has(s.id) ? '' : `<a class="solo" href="${secHref(s.id)}" title="This section on a page of its own, where only its progress moves">on its own ↗</a>`}</h2>`);
    setSlot(slot('meta'), meta ? `<p class="meta">${meta}</p>` : '');
    setSlot(slot('note'), s.note ? `<p class="chart-sub">${esc(s.note)}</p>` : '');
    setSlot(slot('alerts'), (s.alerts||[]).length ? `<ul class="salerts">${s.alerts.map(a=>`<li>${esc(a)}</li>`).join('')}</ul>` : '');
    setSlot(slot('warns'), s.retired ? retiredHtml(s.retired) : s.superseded ? `<div class="swarns"><p>Superseded: ${esc(s.superseded.why)}${s.superseded.agent ? ` · <a href="/page/agent.html?name=${encodeURIComponent(s.superseded.agent)}">its log</a>` : ''}${s.superseded.by?` · <a href="${SEC_ID ? secHref(s.superseded.by) : '#sec-'+esc(s.superseded.by)}">its section</a> · <a href="/page/agent.html?name=${encodeURIComponent(s.superseded.by)}">its log</a>`:''}</p>${(s.warnings||[]).length?`<ul>${s.warnings.map(a=>`<li>${esc(a)}</li>`).join('')}</ul>`:''}</div>` : '');
    setSlot(slot('job'), s.job ? jobFacts(s) : '');
    setSlot(slot('tail'), s.job ? jobTail(s.job) : '');
    setSlot(slot('phases'), !ph.length ? '' : `<div class="phases">${ph.map(p => phaseRow(s, p)).join('')}</div>`);
    const R = s.running || [];
    if (VIEW === 'section') {
      const r = slot('running'), d = r.firstChild; r.hidden = !R.length;
      const sum = `Running now: ${R.length} process${R.length === 1 ? '' : 'es'}`;
      if (d.firstChild.textContent !== sum) d.firstChild.textContent = sum;
      setSlot(d.lastChild, procTable(R, false)); d.lastChild.hidden = false;
    } else setSlot(slot('running'), R.length ? '<h3 style="margin-top:10px">Running now</h3>' + procTable(R, false) : '');
    sectionChart(s, slot('chartbox'));
  });
  // the served title starts with the hostname (monitor.py host_title)
  const own = SEC_ID ? carveView(secs[0]).title : GROUP;
  if (own) document.title = document.title.split(' · ')[0] + ' · ' + own;
}

// A carve's section is written by its driver, named after the batch whose job dir holds the carve. A retry
// batch resumes an earlier batch's carve, so the page titles it by its module and names the batch working on
// it now (from agents.json: a running agent whose card lists this section).
function carveView(s){
  const plain = {title: s.title, worker: '', owner: null, relabel: l => l.label};
  if (!s.id.startsWith('carve-')) return plain;
  const m = /^(?:(\S+) carve |Carve )(\S+): (.+)$/.exec(s.title);
  if (!m) return plain;
  const [, starter, dir, mod] = m;
  const A = typeof agentsData !== 'undefined' && agentsData ? agentsData.running : [];
  const now = A.filter(a => a.phases && a.phases.dirs.some(d => d.section === s.id)).map(a => a.name);
  const link = n => `<a href="/page/agent.html?name=${encodeURIComponent(n)}" title="The agent's log">${esc(n)}</a>`;
  // the agent whose dir holds the carve (monitor: carve_agent), also once it has ended
  const ag = s.agent && !now.includes(s.agent.name) ? `run by ${link(s.agent.name)} (${esc(s.agent.state || '?')}${s.agent.ended ? ' ' + esc(fmtAt(s.agent.ended)) : ''}) · ` : '';
  return {
    title: `Carve of ${mod}`,
    worker: (now.length ? `worked by ${now.map(link).join(', ')} · ` : '') + ag + `in <code>${esc(dir)}</code>` +
            (starter && !now.includes(starter) ? `, started by ${esc(starter)}` : ''),
    owner: esc((s.owner || '').replace(/^queue worker \S+, /, '')),
    relabel: l => l.label === 'worker log' && starter ? `log of ${starter}` + (now.includes(starter) ? '' : ' (started the carve)') : l.label,
  };
}

// Job cards (jobs.py): a process in its own systemd unit, whose state the monitor reads from systemd.
const fmtDur = s => s < 90 ? `${Math.round(s)} s` : s < 5400 ? `${Math.round(s/60)} min` : s < 172800 ? `${(s/3600).toFixed(1)} h` : `${(s/86400).toFixed(1)} days`;
function stateBadge(s){
  const j = s.job, r = s.retired;
  if (r) return `<span class="st paused" title="Its last update said ${esc(r.was)}; nobody is left to change it">LEFT BEHIND</span>`;
  if (j && j.result === 'stopped') return '<span class="st paused">STOPPED</span>';
  if (j && !j.ended && j.now && !j.now.known) return '<span class="st waiting" title="The monitor could not confirm with systemd that the job runs">UNCONFIRMED</span>';
  return `<span class="st ${s.state}">${s.state.toUpperCase()}</span>`;
}
function retiredHtml(r){
  const next = [r.handoff ? `hand-off <a href="/#t-handoffs">${esc(r.handoff)}</a>` : '', r.section ? `<a href="${secHref(r.section)}">${esc(r.section)}</a>` : '',
    r.agent ? `<a href="${groupHref(r.agent)}">${esc(r.agent)}</a>` : ''].filter(Boolean);
  return `<div class="swarns"><p>Left behind: ${esc(r.why)}, and this is its last update, from when it was ${esc(r.was)}.${next.length ? ` The work went on in ${next.join(' · ')}` : ''}</p></div>`;
}
function madeBy(s){
  if (!s.job) return s.parent && s.parent.name !== s.id && s.kind !== 'agent' && !(s.owner || '').includes(s.parent.name) ? `by <a href="/page/agent.html?name=${encodeURIComponent(s.parent.name)}">${esc(s.parent.name)}</a>` : '';
  const by = s.job.by || {};
  return by.agent ? `started by <a href="/page/agent.html?name=${encodeURIComponent(by.agent)}">${esc(by.agent)}</a>` : by.session ? `started by Claude session ${esc(by.session)}` : '';
}
function jobFacts(s){
  const j = s.job, n = j.now || {}, end = j.ended || (last && last.updated) || Date.now()/1000;
  const facts = j.ended
    ? [`${esc(fmtSpan(j.started, j.ended))}, ${fmtDur(j.ended - j.started)}`, esc(j.words), j.cpu_secs != null ? `${fmtDur(j.cpu_secs)} of CPU time` : '']
    : [`since ${esc(fmtAt(j.started))}, ${fmtDur(end - j.started)}`, n.pid ? `pid ${n.pid}` : '', n.cores != null ? `${n.cores.toFixed(1)} cores` : '', n.gib != null ? `${n.gib.toFixed(2)} GiB` : ''];
  return `<p class="jobfacts">${facts.filter(Boolean).join(' · ')}</p><p class="jobcmd" title="in ${esc(j.cwd)}"><code>${esc(j.command)}</code></p>`;
}
function jobTail(j){
  const part = (path, lines) => `<h3>${esc(path.split('/').pop())}<span class="jobpath">${esc(path)}</span></h3>` +
    (lines.length ? `<pre class="jobtail">${lines.map(esc).join('\n')}</pre>` : '<p class="chart-sub">Nothing written yet.</p>');
  return (j.out !== j.log && (j.out_tail || []).length ? part(j.out, j.out_tail) : '') + part(j.log, j.tail || []);
}

// "12 / 30", "12" for a job's counter without a total, "12 / ~30" with an estimated one
const countOf = p => p.done.toLocaleString() + (p.total || p.estimated == null ? ` / ${p.estimated ? '~' : ''}${p.total.toLocaleString()}` : '');

function phaseRow(s, p){
  const open = !p.total && p.estimated != null, over = p.estimated && p.done >= p.total;
  const pct = p.total ? Math.min(100, 100*p.done/p.total) : 0;
  const extra = p.state==='running' && p.rate_per_min ? ` · ${s.job && p.rate_per_min >= 10 ? Math.round(p.rate_per_min).toLocaleString() : p.rate_per_min}/min${p.eta?(p.estimated ? ' · ETA about ' : ' · ETA ')+fmtAt(p.eta):''}` : '';
  return `<div class="ph${chosenPhase(s)===p.name?' sel':''}" data-name="${esc(p.name)}" title="Click to chart this phase">
    <span class="n">${esc(p.name)}${s.job ? '' : `<span class="st ${p.state}">${p.state.toUpperCase()}</span>`}</span>
    <span class="v">${countOf(p)}${open ? '' : over ? ' (past the estimate)' : ` (${pct.toFixed(0)}%${p.estimated ? ' of an estimate' : ''})`}${extra}</span>
    ${open ? '' : `<div class="bar" role="progressbar" aria-label="${esc(p.name)}" aria-valuenow="${pct.toFixed(0)}" aria-valuemin="0" aria-valuemax="100"><i style="width:${pct}%"></i></div>`}
    ${p.note?`<span class="note">${esc(p.note)}</span>`:''}</div>`;
}

function chosenPhase(s){
  const H = s.history||{}, ph = (s.phases||[]).filter(p => (H[p.name]||[]).length > 1);
  if (selected[s.id] && ph.some(p=>p.name===selected[s.id])) return selected[s.id];
  // the last running phase is the most detailed (a carve: Build (modules) rather than Steps; dbenbenn 2026-12-02)
  const p = s.job ? ph[0] : ph.filter(p=>p.state==='running').pop() || ph[ph.length-1];
  return p ? p.name : null;
}

function sectionChart(s, box){
  const name = chosenPhase(s);
  if (!name) { if (secCharts[s.id]) { secCharts[s.id].destroy(); delete secCharts[s.id]; } setSlot(box, ''); box._key = null; return; }
  const p = s.phases.find(x=>x.name===name), h = s.history[name];
  const data = [h.map(x => x[0]), h.map(x => x[1])];
  // what the built chart depends on; anything else is new data for the same chart
  const key = [name, p.total, box.clientWidth, css('--series-1'), css('--text-muted')].join('|');
  const u = secCharts[s.id];
  if (u && box._key === key && box.contains(u.root)) {
    const xs = u.data[0], zoomed = xs.length && (u.scales.x.min > xs[0] + 1 || u.scales.x.max < xs[xs.length-1] - 1);
    const sub = `${countOf(p)} · drag to zoom, double-click to reset`, el = box.querySelector('.chart-sub');
    if (el.textContent !== sub) el.textContent = sub;
    if (xs.length !== data[0].length || xs[xs.length-1] !== data[0][data[0].length-1] || u.data[1][xs.length-1] !== data[1][data[1].length-1])
      u.setData(data, !zoomed);
    return;
  }
  if (u) {
    const xs = u.data[0];
    if (xs.length && (u.scales.x.min > xs[0] + 1 || u.scales.x.max < xs[xs.length-1] - 1) && box._key && box._key.split('|')[0] === name) secZoom[s.id] = {min: u.scales.x.min, max: u.scales.x.max};
    else delete secZoom[s.id];
    u.destroy(); delete secCharts[s.id];
  }
  box._html = null; box.hidden = false;
  box.innerHTML = `<h3 style="margin-top:12px">${esc(name)}: progress over time</h3><p class="chart-sub">${countOf(p)} · drag to zoom, double-click to reset</p><div class="secchart"></div>`;
  box._key = [name, p.total, box.clientWidth, css('--series-1'), css('--text-muted')].join('|');
  const el = box.querySelector('div');
  // the key's value never gets wider than "total of total"
  el.style.setProperty('--vw', 2 * Math.max(p.total, p.done).toLocaleString().length + 5 + 'ch');
  const opts = {
    width: Math.max(260, el.clientWidth), height: 220,
    tzDate: ts => uPlot.tzDate(new Date(ts*1e3), TZ),
    cursor: {y: false, drag: {x: true, y: false}, points: {size: 6}},
    legend: {live: true},
    scales: {x: {time: true}, y: {range: p.estimated == null ? [0, p.total || 1] : (u, lo, hi) => [0, Math.max(p.total, hi || 0, 1) * (p.total >= (hi || 0) ? 1 : 1.05)]}},
    axes: [{stroke: css('--text-muted'), grid: {stroke: css('--grid'), width: 1}, ticks: {stroke: css('--grid')}, font: '11px system-ui', values: xTicks, space: 60},
           {stroke: css('--text-muted'), grid: {stroke: css('--grid'), width: 1}, ticks: {show: false}, font: '11px system-ui', size: 50}],
    series: [{value: (u, v, si, idx) => idx == null ? 'latest' : fmtAt(v)},
             {label: name, stroke: css('--series-1'), width: 2,
              value: (u, v, si, idx) => { const r = idx == null ? u.data[1][lastIdx(u)] : v; return r == null ? '—' : countOf({...p, done: r}); }}],
  };
  // a step line: the count holds until the next change
  opts.series[1].paths = uPlot.paths.stepped({align: 1});
  secCharts[s.id] = new uPlot(opts, data, el);
  if (secZoom[s.id]) secCharts[s.id].setScale('x', secZoom[s.id]);
}

// the main page's links to the Finished page: a nav entry and a line under the work in progress, with counts
function drawFinishedLinks(){
  if (VIEW !== 'main') return;
  const secs = last ? (last.sections || []).filter(s => !isLive(s)).length : 0;
  const ags = typeof agentsData !== 'undefined' && agentsData ? agentsData.recent.length : 0;
  const ms = typeof missionsData !== 'undefined' && missionsData ? (missionsData.missions || []).filter(m => m.complete).length : 0;
  const parts = [ags && `${ags} headless agent${ags > 1 ? 's' : ''}`, secs && `${secs} work section${secs > 1 ? 's' : ''}`, ms && `${ms} mission${ms > 1 ? 's' : ''}`].filter(Boolean);
  const nav = $id('nav-done'); if (nav) nav.textContent = `Finished (${ags + secs + ms})`;
  const el = $id('done-link');
  if (el) el.innerHTML = parts.length ? `<a href="/page/done.html">Finished in the last 24 h: ${parts.join(', ')} →</a>` : 'Nothing finished in the last 24 h.';
}

// The page draws its cards after fetching, so the browser's own jump to #anchor comes before the target
// exists (2026-12-02: Needs you's link to a failed carve on done.html did nothing). Every draw calls this;
// it scrolls once per hash, as soon as the target exists, unless the reader has scrolled meanwhile.
// The browser's own jump (to a target in the static HTML, e.g. #t-disk) is not the reader scrolling: compare
// only from the load event on, and jump only once the status has been drawn.
let hashDone = !location.hash, hashY = null;
window.addEventListener('load', () => { hashY = window.scrollY; });
function jumpToHash(){
  if (hashDone || !last) return;
  if (hashY != null && Math.abs(window.scrollY - hashY) > 40) { hashDone = true; return; }
  // section cards move into their agent's group once agents.json is in: wait for it
  if ($id('agents-box') && (typeof agentsData === 'undefined' || !agentsData)) return;
  const t = $id(decodeURIComponent(location.hash.slice(1)));
  if (!t) return;
  hashDone = true;
  for (let p = t.parentElement; p; p = p.parentElement) if (p.tagName === 'DETAILS') p.open = true;
  const go = () => { t.scrollIntoView({block: 'start'}); hashY = window.scrollY; };
  go(); requestAnimationFrame(go);   // again after uPlot sizes new charts
}
window.addEventListener('hashchange', () => { hashDone = false; hashY = window.scrollY; jumpToHash(); });
setInterval(jumpToHash, 500); setTimeout(() => { hashDone = true; }, 20000);
load(); setInterval(load, 30000);
