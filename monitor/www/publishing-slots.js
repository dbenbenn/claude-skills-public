// Publish slots (2026-12-16, dbenbenn: "I don't think I have much visibility into how much we're using these slots").
// Each split_run publisher sends at most `jobs` bundles and statements and `piece_jobs` proofs at once; the
// publish-jobs poller samples every running publisher once a minute into /publish-slots.json (claude-private
// tools/publish-jobs, sample_slots): rows [t, our jobs PENDING, COMPILING, {carve: [statements+bundles in flight,
// waiting for a slot, cap, proofs in flight, waiting, cap]}]. Per carve: two charts, in flight (area) against the
// cap (dashed) with what waits for a slot (line); above them, our publish jobs queued vs compiling on prove2.me.
// An IIFE beside publishing.js on the Publishing page.
(() => {
const $ = id => document.getElementById(id);
if (!$('slots')) return;
const esc = s => String(s ?? '').replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const TZ = 'Europe/Berlin';
const css = v => getComputedStyle(document.documentElement).getPropertyValue(v).trim();
const hm = t => new Date(t*1000).toLocaleTimeString('de-DE', {timeZone: TZ, hour: '2-digit', minute: '2-digit'});
const dd = t => new Date(t*1000).toLocaleDateString('en-GB', {timeZone: TZ, weekday: 'short', day: 'numeric', month: 'short'});
const day = t => new Date(t*1000).toLocaleDateString('en-CA', {timeZone: TZ});
const when = t => (day(t) === day(Date.now() / 1000) ? '' : dd(t) + ' ') + hm(t);
const RANGES = [['3h', '3 hours', 3 * 3600], ['24h', '24 hours', 86400], ['48h', '48 hours', 2 * 86400]];
const GAP = 180;      // s without a sample: the poller was down; lines break there
const store = {get(k, d){ try { return localStorage.getItem('pjslots-' + k) || d; } catch (e) { return d; } },
               set(k, v){ try { localStorage.setItem('pjslots-' + k, v); } catch (e) {} }};
let S = null, range = store.get('range', '3h'), charts = {};

// [label, colour var, kind]: kind 'area' (in flight), 'line' (waiting), 'cap' (dashed, the slot limit)
const PUB = [['in flight', '--series-1', 'area'], ['waiting for a slot', '--series-2', 'line'], ['slots', '--text-muted', 'cap']];
const SRV = [['compiling', '--series-1', 'line'], ['queued (pending)', '--series-4', 'line']];

function chart(id, el, keyEl, xs, cols, defs, x0, x1, note){
  const data = [xs, ...cols];
  const key = i => {
    const j = i ?? data[0].length - 1;
    keyEl.innerHTML = (j >= 0 && data[0][j] ? `<span class="gkt">${esc(when(data[0][j]))}</span>` : '') + defs.map(([l, col, kind], s) => {
      const v = j >= 0 ? data[s + 1][j] : null;
      return `<span><i class="${kind === 'cap' ? 'dash' : ''}" style="${kind === 'cap' ? 'border-color' : 'background'}:var(${col})"></i>${esc(l)} <b>${v == null ? '—' : v}</b></span>`;
    }).join('') + (note ? `<span>${esc(note)}</span>` : '');
  };
  const ax = {stroke: css('--text-muted'), grid: {stroke: css('--grid'), width: 1}, font: '11.5px system-ui'};
  const step = uPlot.paths.stepped({align: 1});
  if (charts[id]) charts[id].destroy();
  charts[id] = new uPlot({
    width: Math.max(220, el.clientWidth), height: 150,
    tzDate: ts => uPlot.tzDate(new Date(ts*1e3), TZ), padding: [6, 8, 0, 0],
    cursor: {y: false, points: {size: 5}, sync: {key: 'pjslots', setSeries: false}, drag: {x: true, y: false}},
    legend: {show: false},
    scales: {x: {time: true, range: () => [x0, x1]},
             y: {range: (u, mn, mx) => [0, Math.max(4, Math.ceil((mx || 0) * 1.08))]}},
    axes: [{...ax, ticks: {stroke: css('--grid'), size: 3}, size: 28, space: 60, values: (u, sp) => sp.map(t => hm(t) === '00:00' ? dd(t) : hm(t))},
           {...ax, ticks: {show: false}, size: 40, gap: 3, space: 24}],
    series: [{}, ...defs.map(([, col, kind]) => ({
      stroke: css(col), width: kind === 'cap' ? 1.5 : 2, paths: step, points: {show: false},
      ...(kind === 'cap' ? {dash: [5, 4]} : {}),
      ...(kind === 'area' ? {fill: css(col) + '33'} : {}),
    }))],
    hooks: {setCursor: [u => key((u.cursor.left < 0 || u.cursor.left > u.over.clientWidth) ? null : u.cursor.idx)]},
  }, data, el);
  key(null);
}

// x values with a null row inserted wherever the poller missed samples, so lines stop there instead of bridging
function series(rows, pick, n){
  const xs = [], cols = Array.from({length: n}, () => []);
  rows.forEach((r, i) => {
    if (i && r[0] - rows[i - 1][0] > GAP) { xs.push(rows[i - 1][0] + 60); cols.forEach(c => c.push(null)); }
    xs.push(r[0]);
    const v = pick(r);
    cols.forEach((c, k) => c.push(v ? v[k] : null));
  });
  return [xs, cols];
}

function draw(){
  if (!S) return;
  const host = $('slots'), now = Date.now() / 1000, span = (RANGES.find(r => r[0] === range) || RANGES[0])[2], x0 = now - span;
  const seg = $('slot-ranges');
  seg.innerHTML = RANGES.map(([v, l]) => `<button type="button" data-v="${v}" aria-pressed="${v === range}">${l}</button>`).join('');
  seg.onclick = e => { const b = e.target.closest('button'); if (!b) return; range = b.dataset.v; store.set('range', range); draw(); };
  if (S.missing) { $('slot-sub').textContent = 'No samples yet: the publish-jobs poller writes them once a minute.'; host.innerHTML = ''; return; }
  const rows = (S.rows || []).filter(r => r[0] >= x0);
  const last = (S.rows || [])[S.rows.length - 1];
  const live = last && now - last[0] < 5 * 60 ? last[3] : {};
  const seen = {};
  for (const r of rows) for (const k of Object.keys(r[3] || {})) seen[k] = r[0];
  const labels = Object.keys(seen).sort((a, b) => (b in live) - (a in live) || seen[b] - seen[a] || a.localeCompare(b));
  const busy = labels.filter(l => l in live);
  $('slot-sub').innerHTML = (last ? `Sampled once a minute; last ${esc(when(last[0]))}. ` : '') +
    (busy.length ? `${busy.length} publisher${busy.length > 1 ? 's' : ''} running now.` : 'No publisher running now.') +
    (labels.length > busy.length ? ` ${labels.length - busy.length} more ran in this range.` : '');
  // the blocks: server first, then one per carve; built once per set of labels, then the charts are redrawn
  const want = ['srv', ...labels].join('|');
  if (host.dataset.key !== want) {
    Object.values(charts).forEach(c => c.destroy()); charts = {};
    host.innerHTML = `<div class="pj-slot"><h3>Our publish jobs on prove2.me</h3>
<div class="chart"><div class="gkey" id="k-sl-srv"></div><div id="c-sl-srv"></div></div></div>` +
      labels.map((l, i) => `<div class="pj-slot"><h3 id="h-sl-${i}"></h3><div class="pj-slot-sub" id="s-sl-${i}"></div><div class="grid2">
<div class="chart"><h4>Bundles and statements</h4><div class="gkey" id="k-sl-b${i}"></div><div id="c-sl-b${i}"></div></div>
<div class="chart"><h4>Proofs</h4><div class="gkey" id="k-sl-p${i}"></div><div id="c-sl-p${i}"></div></div></div></div>`).join('');
    host.dataset.key = want;
  }
  const [sx, scol] = series(rows, r => r[1] == null ? null : [r[2], r[1]], 2);
  chart('srv', $('c-sl-srv'), $('k-sl-srv'), sx, scol, SRV, x0, now, 'every 2 min, all our bundles and statements');
  labels.forEach((l, i) => {
    const cur = live[l];
    $('h-sl-' + i).textContent = l;
    const of = (n, cap) => cap == null ? `<b>${n}</b> in flight` : `<b>${n} of ${cap}</b> slots in use`;
    const sub = cur
      ? `Running. Bundles and statements: ${of(cur[0], cur[2])}` + (cur[1] == null ? '' : `, <b>${cur[1]}</b> waiting`) +
        `. Proofs: ${of(cur[3], cur[5])}` + (cur[4] == null ? '' : `, <b>${cur[4]}</b> waiting`) + '.' +
        (cur[1] == null ? ' This publisher runs on a skill snapshot from before slot reports, so what waits for a slot is not known.' : '') +
        (cur[2] == null ? ' Its slot limits are not known either: its run config was rewritten after it started, and it keeps the limits it read then.' : '')
      : `Not running since ${esc(when(seen[l]))}.`;
    $('s-sl-' + i).innerHTML = sub;
    const [xs, b] = series(rows, r => r[3] && r[3][l] ? r[3][l].slice(0, 3) : null, 3);
    chart('b' + i, $('c-sl-b' + i), $('k-sl-b' + i), xs, b, PUB, x0, now);
    const [xp, p] = series(rows, r => r[3] && r[3][l] ? r[3][l].slice(3, 6) : null, 3);
    chart('p' + i, $('c-sl-p' + i), $('k-sl-p' + i), xp, p, PUB, x0, now);
  });
}

async function load(){
  try { S = await (await fetch('/publish-slots.json', {cache: 'no-store'})).json(); } catch (e) { return; }
  draw();
}
load();
setInterval(load, 60000);
let w = document.documentElement.clientWidth;
window.addEventListener('resize', () => { clearTimeout(window._slrz); window._slrz = setTimeout(() => {
  const nw = document.documentElement.clientWidth; if (nw === w) return; w = nw; draw(); }, 200); });
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', draw);
})();
