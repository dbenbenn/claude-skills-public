// Electricity (2026-12-08): the Dutch day-ahead price per quarter hour and, once the Enphase gateway is reachable,
// the house's usage. Data from /energy.json (energy.py). Draws into whatever of its elements the page has: the
// glance row on the main page (#energy-glance) or the Energy page (#c-price, #price-table). An IIFE, so its
// helpers cannot collide with main.js's globals on the main page.
(() => {
const $ = id => document.getElementById(id);
const esc = s => String(s ?? '').replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const TZ = 'Europe/Berlin';    // same clock as Amsterdam
const css = v => getComputedStyle(document.documentElement).getPropertyValue(v).trim();
const hm = t => new Date(t*1000).toLocaleTimeString('de-DE', {timeZone: TZ, hour: '2-digit', minute: '2-digit'});
const day = t => new Date(t*1000).toLocaleDateString('en-CA', {timeZone: TZ});
const wday = t => new Date(t*1000).toLocaleDateString('en-GB', {timeZone: TZ, weekday: 'short', day: 'numeric', month: 'short'});
const ct = v => v == null ? '—' : (v * 100).toFixed(1);
const store = {get(k, d){ try { return localStorage.getItem('energy-' + k) || d; } catch (e) { return d; } },
               set(k, v){ try { localStorage.setItem('energy-' + k, v); } catch (e) {} }};
const Q = 900;
// consumer = market + 21% VAT on it + energy tax incl. VAT; no supplier markup (that differs per contract)
const consumer = r => r[1] + r[2] + r[4];
const SERIES = [['--series-2', 'with tax', consumer], ['--series-1', 'market', r => r[1]]];

let D = null, charts = {}, key = '';
const RANGES = [['2d', 'Today and tomorrow'], ['7d', '7 days'], ['30d', '30 days']];
let range = store.get('range', '2d');

// local midnight of t's day: today's first quarter in the data, or step back to it
function midnight(t){ const d = day(t); let m = t - (t % Q); while (day(m - Q) === d) m -= Q; return m; }

function window_(rows, which, now){
  const end = rows.length ? rows[rows.length - 1][0] + Q : now;
  const m0 = midnight(now);
  const start = which === '7d' ? m0 - 6 * 86400 : which === '30d' ? m0 - 29 * 86400 : m0;
  return [Math.max(start, rows.length ? rows[0][0] : start), Math.max(end, now)];
}

// the vertical "now" line and a zero line when prices go negative
const nowHook = u => {
  const now = Date.now() / 1000, x = u.valToPos(now, 'x', true), c = u.ctx;
  c.save();
  if (x >= u.bbox.left && x <= u.bbox.left + u.bbox.width) {
    c.strokeStyle = css('--text-secondary'); c.lineWidth = 1.5 * devicePixelRatio; c.setLineDash([4 * devicePixelRatio, 3 * devicePixelRatio]);
    c.beginPath(); c.moveTo(x, u.bbox.top); c.lineTo(x, u.bbox.top + u.bbox.height); c.stroke();
  }
  if (u.scales.y.min < 0) {
    const y = u.valToPos(0, 'y', true);
    c.setLineDash([]); c.strokeStyle = css('--text-muted'); c.lineWidth = 1 * devicePixelRatio;
    c.beginPath(); c.moveTo(u.bbox.left, y); c.lineTo(u.bbox.left + u.bbox.width, y); c.stroke();
  }
  c.restore();
};

function keyHtml(r, t){
  const when = r ? `<span class="gkt">${esc((t && day(t) !== day(Date.now()/1000) ? wday(t) + ' ' : '') + hm(r[0]) + '–' + hm(r[0] + Q))}</span>` : '';
  return when + SERIES.map(([c, l, f]) => `<span><i style="background:var(${c})"></i>${esc(l)} <b>${r ? ct(f(r)) : '—'}</b></span>`).join('') +
    '<span>ct/kWh</span>';
}

function priceChart(id, el, keyEl, rows, height, small){
  const now = Date.now() / 1000, [x0, x1] = window_(rows, small ? '2d' : range, now);
  const vis = rows.filter(r => r[0] + Q > x0 && r[0] < x1);
  // a closing point so the last quarter's step is drawn to its end
  const pts = vis.length ? [...vis, [vis[vis.length - 1][0] + Q, ...vis[vis.length - 1].slice(1)]] : [];
  const data = [pts.map(r => r[0]), ...SERIES.map(([, , f]) => pts.map(r => f(r) * 100))];
  const ax = {stroke: css('--text-muted'), grid: {stroke: css('--grid'), width: 1}, font: small ? '10.5px system-ui' : '11.5px system-ui'};
  const opts = {
    width: Math.max(200, el.clientWidth), height,
    tzDate: ts => uPlot.tzDate(new Date(ts*1e3), TZ),
    padding: [6, 8, 0, 0],
    cursor: {y: false, points: {size: 5}, ...(small ? {drag: {x: false, y: false, setScale: false}} : {drag: {x: true, y: false}})},
    select: {show: !small},
    legend: {show: false},
    scales: {x: {time: true, range: () => [x0, x1]}, y: {range: (u, mn, mx) => [Math.min(0, Math.floor(mn)), Math.ceil(mx * 1.08)]}},
    axes: [{...ax, ticks: {stroke: css('--grid'), size: 3}, size: small ? 22 : 30, space: small ? 52 : 70,
            values: (u, sp) => sp.map(t => x1 - x0 > 2.5 * 86400 ? (hm(t) === '00:00' ? wday(t) : hm(t)) : hm(t) === '00:00' ? wday(t) : hm(t))},
           {...ax, ticks: {show: false}, size: small ? 30 : 40, gap: 3, space: 22, label: 'ct/kWh', labelSize: 13, labelGap: 0,
            labelFont: (small ? '10.5px' : '11.5px') + ' system-ui'}],
    series: [{}, ...SERIES.map(([c]) => ({stroke: css(c), width: 2, points: {show: false}, paths: uPlot.paths.stepped({align: 1})}))],
    hooks: {draw: [nowHook], setCursor: [u => {
      const i = u.cursor.idx, r = i == null ? cur(rows) : pts[Math.min(i, pts.length - 2)];
      keyEl.innerHTML = keyHtml(r, r && r[0]);
    }]},
  };
  if (charts[id]) charts[id].destroy();
  charts[id] = new uPlot(opts, data, el);
  keyEl.innerHTML = keyHtml(cur(rows), null);
}

const cur = rows => { const now = Date.now() / 1000; return rows.find(r => r[0] <= now && now < r[0] + Q) || null; };

// the cheapest and dearest quarter still ahead (today and tomorrow)
function ahead(rows){
  const now = Date.now() / 1000, fut = rows.filter(r => r[0] + Q > now);
  if (!fut.length) return null;
  let lo = fut[0], hi = fut[0];
  for (const r of fut) { if (consumer(r) < consumer(lo)) lo = r; if (consumer(r) > consumer(hi)) hi = r; }
  return {lo, hi, until: fut[fut.length - 1][0] + Q};
}
// until the usage chart is drawn (it waits for the entity list): what the recorder has, or why it has nothing
function useMsg(){
  const U = D.usage;
  if (!U || !(U.rows || []).length) return 'Not connected yet' + (U && U.error ? ': ' + U.error : ': waiting for Home Assistant access.');
  return `Recording ${Object.keys(U.entities || {}).length} solar and battery sensors from Home Assistant every minute; the chart comes next.` + (U.error ? ' Last poll failed: ' + U.error : '');
}
const when = t => (day(t) === day(Date.now()/1000) ? '' : 'tomorrow ') + hm(t);

function drawGlance(){
  const el = $('energy-glance');
  if (!el || !D) return;
  const P = D.prices || {}, rows = P.rows || [], c = cur(rows), a = ahead(rows);
  const k = [document.documentElement.clientWidth, matchMedia('(prefers-color-scheme: dark)').matches, rows.length].join('|');
  if (k !== key) {
    key = k;
    el.innerHTML = `<div class="gt gc wide" id="gt-price"><div class="gh"><a class="gl" href="/page/energy.html" title="Longer ranges and a table on the Energy page">Electricity price ›</a>
      <span class="gv" id="gv-price"></span><span class="gs" id="gs-price"></span></div><div class="gkey" id="gk-price"></div><div class="gplot" id="gc-price"></div></div>
      <div class="gt gc wide" id="gt-use"><div class="gh"><a class="gl" href="/page/energy.html#t-use">Home energy ›</a><span class="gv"></span><span class="gs"></span></div>
      <p class="e-wait" id="use-wait"></p></div>`;
    priceChart('glance', $('gc-price'), $('gk-price'), rows, 128, true);
  }
  $('gv-price').innerHTML = c ? `${ct(consumer(c))}<small> ct/kWh</small>` : '—';
  $('gs-price').textContent = a ? `low ${ct(consumer(a.lo))} ${when(a.lo[0])} · high ${ct(consumer(a.hi))} ${when(a.hi[0])}` : (P.error || '');
  $('gt-price').title = 'Day-ahead price per quarter hour, EPEX NL. "with tax" adds 21% VAT and the energy tax; no supplier markup. ' +
    (P.error ? 'Last fetch failed: ' + P.error : '');
  $('use-wait').textContent = useMsg();
}

function drawPage(){
  const el = $('c-price');
  if (!el || !D) return;
  const P = D.prices || {}, rows = P.rows || [], a = ahead(rows), c = cur(rows);
  $('price-sub').textContent = (c ? `Now ${ct(consumer(c))} ct/kWh with tax (market ${ct(c[1])}). ` : '') +
    (a ? `Known through ${wday(a.until - Q)}; cheapest ahead ${when(a.lo[0])} at ${ct(consumer(a.lo))}, dearest ${when(a.hi[0])} at ${ct(consumer(a.hi))}. ` : '') +
    (P.error ? `Last fetch failed: ${P.error}` : '');
  const seg = $('ranges');
  seg.innerHTML = RANGES.map(([v, l]) => `<button type="button" data-v="${v}" aria-pressed="${v === range}">${l}</button>`).join('');
  seg.onclick = e => { const b = e.target.closest('button'); if (!b) return; range = b.dataset.v; store.set('range', range); drawPage(); };
  priceChart('page', el, $('k-price'), rows, 300, false);
  // a table of the days: min, mean, max with tax, and the mean market price
  const byDay = {};
  for (const r of rows) (byDay[day(r[0])] ||= []).push(r);
  const days = Object.keys(byDay).sort().reverse();
  $('price-table').innerHTML = '<table class="etab"><thead><tr><th>Day</th><th>Lowest</th><th>Mean</th><th>Highest</th><th>Mean market</th></tr></thead><tbody>' +
    days.map(d => { const rs = byDay[d], v = rs.map(consumer), lo = rs[v.indexOf(Math.min(...v))], hi = rs[v.indexOf(Math.max(...v))];
      const mean = v.reduce((s, x) => s + x, 0) / v.length, mm = rs.reduce((s, r) => s + r[1], 0) / rs.length;
      return `<tr><td>${esc(wday(rs[0][0]))}</td><td>${ct(consumer(lo))} <small>${hm(lo[0])}</small></td><td>${ct(mean)}</td><td>${ct(consumer(hi))} <small>${hm(hi[0])}</small></td><td>${ct(mm)}</td></tr>`;
    }).join('') + '</tbody></table>';
  $('use-sub').textContent = useMsg();
}

async function load(){
  try { D = await (await fetch('/energy.json', {cache: 'no-store'})).json(); } catch (e) { return; }
  drawGlance(); drawPage();
}
load();
setInterval(load, 300000);
// the now line moves; redraw it every minute without refetching
setInterval(() => { for (const u of Object.values(charts)) u.redraw(false); }, 60000);
let w = document.documentElement.clientWidth;
window.addEventListener('resize', () => { clearTimeout(window._erz); window._erz = setTimeout(() => {
  const nw = document.documentElement.clientWidth; if (nw === w) return; w = nw; key = ''; drawGlance(); drawPage(); }, 200); });
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => { key = ''; drawGlance(); drawPage(); });
})();
