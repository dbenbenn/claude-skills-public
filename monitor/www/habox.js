// Home Assistant box (2026-12-12, dbenbenn, after HA's box froze 01:50-09:43 with a suspect NVMe): the box's own
// health from HA's System Monitor sensors, which the monitor keeps off-box (energy.py HA_SYS) in /energy.json's usage
// rows. Status (answering, up since), outages (stretches over 10 min without an answer), and charts of stall
// pressure, memory/swap, load and CPU temperature with the outages shaded. An IIFE beside main.js on the System page.
(() => {
const $ = id => document.getElementById(id);
if (!$('c-ha-psi')) return;
const esc = s => String(s ?? '').replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const TZ = 'Europe/Berlin';
const css = v => getComputedStyle(document.documentElement).getPropertyValue(v).trim();
const hm = t => new Date(t*1000).toLocaleTimeString('de-DE', {timeZone: TZ, hour: '2-digit', minute: '2-digit'});
const dd = t => new Date(t*1000).toLocaleDateString('en-GB', {timeZone: TZ, weekday: 'short', day: 'numeric', month: 'short'});
const day = t => new Date(t*1000).toLocaleDateString('en-CA', {timeZone: TZ});
const when = t => (day(t) === day(Date.now() / 1000) ? '' : dd(t) + ' ') + hm(t);
const dur = s => s < 3600 ? `${Math.round(s / 60)} min` : s < 2 * 86400 ? `${Math.floor(s / 3600)} h ${Math.round(s % 3600 / 60)} min` : `${Math.round(s / 86400)} days`;
const SM = 'sensor.system_monitor_';
const OUTAGE = 600, BREAK = 180;
const store = {get(k, d){ try { return localStorage.getItem('habox-' + k) || d; } catch (e) { return d; } },
               set(k, v){ try { localStorage.setItem('habox-' + k, v); } catch (e) {} }};
let U = null, range = store.get('range', '24h'), charts = {};

// w: the widest value in characters, reserved in the key so hovering does not slide it
const CH = {
  psi: {unit: '%', series: [['io_pressure_some_10s_average', 'I/O some', '--series-1'], ['io_pressure_full_10s_average', 'I/O full', '--series-1', true],
                            ['memory_pressure_some_10s_average', 'memory some', '--series-4'], ['memory_pressure_full_10s_average', 'memory full', '--series-4', true]],
        y: (u, mn, mx) => [0, Math.max(1, Math.ceil((mx || 0) * 1.15))], fmt: v => v.toFixed(2), w: 6},
  mem: {unit: '%', series: [['memory_usage', 'memory', '--series-1'], ['swap_usage', 'swap', '--series-2']], y: () => [0, 100], fmt: v => v.toFixed(0), w: 3},
  load: {unit: '', series: [['load_1_min', 'load (1 min)', '--series-3']], y: (u, mn, mx) => [0, Math.max(1, Math.ceil((mx || 0) * 1.2))], fmt: v => v.toFixed(2), w: 5},
  temp: {unit: '°C', series: [['processor_temperature', 'CPU', '--series-2']], y: (u, mn, mx) => [Math.min(30, Math.floor(mn || 30)), Math.max(70, Math.ceil(mx || 70))], fmt: v => v.toFixed(0), w: 3},
};

// stretches over OUTAGE seconds between readings (any HA reading counts as an answer), plus the one still going
function outages(rows, now){
  const out = [];
  for (let i = 1; i < rows.length; i++) if (rows[i][0] - rows[i - 1][0] > OUTAGE) out.push([rows[i - 1][0], rows[i][0]]);
  if (rows.length && now - rows[rows.length - 1][0] > OUTAGE) out.push([rows[rows.length - 1][0], null]);
  return out;
}

function draw(){
  if (!U) return;
  const rows = U.rows || [], now = Date.now() / 1000, span = range === '7d' ? 7 * 86400 : 86400, x0 = now - span;
  const out = outages(rows, now), last = rows.length ? rows[rows.length - 1] : null;
  const sysRows = rows.filter(r => Object.keys(r[1]).some(k => k.startsWith(SM)));
  const boot = [...sysRows].reverse().map(r => r[1][SM + 'uptime']).find(v => v != null);
  const open = out.length && out[out.length - 1][1] == null;
  $('ha-sub').innerHTML = (open
    ? `<b style="color:var(--alarm)">Not answering since ${esc(when(last[0]))}</b> (${dur(now - last[0])})${U.error ? ': ' + esc(U.error) : ''}.`
    : `<b style="color:var(--good)">Answering.</b>` + (boot ? ` Up since ${esc(when(boot))} (${dur(now - boot)}).` : '')) +
    (sysRows.length ? ` Health readings recorded off-box since ${esc(when(sysRows[0][0]))}, once a minute.` : ' No health readings recorded yet.');
  const recent = out.filter(o => (o[1] ?? now) > now - 7 * 86400);
  $('ha-out').innerHTML = recent.length
    ? '<b>Not answering, last 7 days:</b> ' + recent.map(([a, b]) => `${esc(when(a))}–${b ? esc(when(b)) : 'now'} (${dur((b ?? now) - a)})`).join(' · ')
    : 'No outages over 10 minutes in the last 7 days.';
  const seg = $('ha-ranges');
  seg.innerHTML = [['24h', '24 hours'], ['7d', '7 days']].map(([v, l]) => `<button type="button" data-v="${v}" aria-pressed="${v === range}">${l}</button>`).join('');
  seg.onclick = e => { const b = e.target.closest('button'); if (!b) return; range = b.dataset.v; store.set('range', range); draw(); };
  // x values with a null row in every break, so lines stop at an outage instead of bridging it
  const vis = sysRows.filter(r => r[0] >= x0), xs = [], rowsAt = [];
  vis.forEach((r, i) => { if (i && r[0] - vis[i - 1][0] > BREAK) { xs.push(vis[i - 1][0] + 60); rowsAt.push(null); } xs.push(r[0]); rowsAt.push(r[1]); });
  const shade = u => {
    const c = u.ctx; c.save(); c.fillStyle = css('--alarm'); c.globalAlpha = 0.10;
    for (const [a, b] of out) {
      const l = Math.max(u.valToPos(a, 'x', true), u.bbox.left), r = Math.min(u.valToPos(b ?? now, 'x', true), u.bbox.left + u.bbox.width);
      if (r > l) c.fillRect(l, u.bbox.top, r - l, u.bbox.height);
    }
    c.restore();
  };
  for (const [id, C] of Object.entries(CH)) {
    const el = $('c-ha-' + id), keyEl = $('k-ha-' + id);
    const data = [xs, ...C.series.map(([k]) => rowsAt.map(v => v && v[SM + k] != null ? v[SM + k] : null))];
    const key = i => {
      const j = i ?? data[0].length - 1;
      keyEl.innerHTML = (j >= 0 && data[0][j] ? `<span class="gkt">${esc(when(data[0][j]))}</span>` : '') + C.series.map(([, l, col, dash], s) => {
        const v = j >= 0 ? data[s + 1][j] : null;
        return `<span><i style="background:var(${col})${dash ? ';opacity:.55' : ''}"></i>${esc(l)} <b style="min-width:${C.w}ch">${v == null ? '—' : C.fmt(v)}</b></span>`;
      }).join('') + (C.unit ? `<span>${C.unit}</span>` : '');
    };
    const ax = {stroke: css('--text-muted'), grid: {stroke: css('--grid'), width: 1}, font: '11.5px system-ui'};
    if (charts[id]) charts[id].destroy();
    charts[id] = new uPlot({
      width: Math.max(220, el.clientWidth), height: id === 'psi' ? 200 : 150,
      tzDate: ts => uPlot.tzDate(new Date(ts*1e3), TZ), padding: [6, 8, 0, 0],
      cursor: {y: false, points: {size: 5}, sync: {key: 'habox', setSeries: false}, drag: {x: true, y: false}},
      legend: {show: false},
      scales: {x: {time: true, range: () => [x0, now]}, y: {range: C.y}},
      axes: [{...ax, ticks: {stroke: css('--grid'), size: 3}, size: 28, space: 60, values: (u, sp) => sp.map(t => hm(t) === '00:00' ? dd(t) : hm(t))},
             {...ax, ticks: {show: false}, size: 40, gap: 3, space: 24, label: C.unit, labelSize: C.unit ? 13 : 0, labelGap: 0, labelFont: '11.5px system-ui'}],
      series: [{}, ...C.series.map(([, , col, dash]) => ({stroke: css(col), width: 1.75, points: {show: false}, ...(dash ? {dash: [5, 4]} : {})}))],
      hooks: {draw: [shade], setCursor: [u => key((u.cursor.left < 0 || u.cursor.left > u.over.clientWidth) ? null : u.cursor.idx)]},
    }, data, el);
    key(null);
  }
}

async function load(){
  try { U = (await (await fetch('/energy.json', {cache: 'no-store'})).json()).usage; } catch (e) { return; }
  draw();
}
load();
setInterval(load, 60000);
let w = document.documentElement.clientWidth;
window.addEventListener('resize', () => { clearTimeout(window._harz); window._harz = setTimeout(() => {
  const nw = document.documentElement.clientWidth; if (nw === w) return; w = nw; draw(); }, 200); });
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', draw);
})();
