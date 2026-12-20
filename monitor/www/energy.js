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
let range = store.get('range', '2d'), urange = store.get('urange', '24h');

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

// small (the main page's tile): the weekday alone for another day, so the hovered key stays on one line (dbenbenn
// 2026-12-20: "Mon 21 Dec 23:00–23:15" wrapped and the chart jumped as the mouse moved)
const wd = t => new Date(t*1000).toLocaleDateString('en-GB', {timeZone: TZ, weekday: 'short'});
function keyHtml(r, t, small){
  const when = r ? `<span class="gkt">${esc((t && day(t) !== day(Date.now()/1000) ? (small ? wd(t) : wday(t)) + ' ' : '') + hm(r[0]) + '–' + hm(r[0] + Q))}</span>` : '<span class="gkt"></span>';
  return when + SERIES.map(([c, l, f]) => `<span><i style="background:var(${c})"></i>${esc(l)} <b class="vn">${r ? ct(f(r)) : '—'}</b></span>`).join('') +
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
    // shared time mark, matched by time: with the main page's glance charts, or across the Energy page's charts
    cursor: {y: false, points: {size: 5}, sync: {key: small ? 'glance' : 'energy', setSeries: false},
             ...(small ? {drag: {x: false, y: false, setScale: false}} : {drag: {x: true, y: false}})},
    select: {show: !small},
    legend: {show: false},
    scales: {x: {time: true, range: () => [x0, x1]}, y: {range: (u, mn, mx) => [Math.min(0, Math.floor(mn)), Math.ceil(mx * 1.08)]}},
    axes: [{...ax, ticks: {stroke: css('--grid'), size: 3}, size: small ? 22 : 30, space: small ? 52 : 70,
            values: (u, sp) => sp.map(t => x1 - x0 > 2.5 * 86400 ? (hm(t) === '00:00' ? wday(t) : hm(t)) : hm(t) === '00:00' ? wday(t) : hm(t))},
           {...ax, ticks: {show: false}, size: small ? 30 : 40, gap: 3, space: 22, label: 'ct/kWh', labelSize: 13, labelGap: 0,
            labelFont: (small ? '10.5px' : '11.5px') + ' system-ui'}],
    series: [{}, ...SERIES.map(([c]) => ({stroke: css(c), width: 2, points: {show: false}, paths: uPlot.paths.stepped({align: 1})}))],
    hooks: {draw: [nowHook], setCursor: [u => {
      const i = (u.cursor.left < 0 || u.cursor.left > u.over.clientWidth) ? null : u.cursor.idx, r = i == null ? cur(rows) : pts[Math.min(i, pts.length - 2)];
      keyEl.innerHTML = keyHtml(r, r && r[0], small);
    }]},
  };
  if (charts[id]) charts[id].destroy();
  charts[id] = new uPlot(opts, data, el);
  keyEl.innerHTML = keyHtml(cur(rows), null, small);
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
// ---- Home energy, from Home Assistant (energy.py usage_loop): solar, home use and battery power in kW on one
// chart (+ battery = discharging), the batteries' charge in % on its own. Entities are found by their id pattern.
// Grid (since 2026-12-17): the smart meter's P1 reading via the SlimmeLezer, + = import, - = export. Shown only once the
// meter's entities are recorded; the Envoy's own grid figures miss the batteries' trading, so they are never charted.
const PW = [['--series-5', 'solar', 'solar'], ['--series-1', 'home use', 'home'], ['--series-3', 'battery', 'batt'], ['--series-2', 'grid', 'grid']];
const kw = v => v == null ? '—' : v.toFixed(2);
function usage(){
  const U = D.usage;
  if (!U || !(U.rows || []).length) return null;
  const E = Object.keys(U.entities || {}), find = re => E.find(e => re.test(e));
  const prod = find(/_current_power_production$/), cons = find(/_current_power_consumption$/);
  const bats = E.filter(e => /_encharge_\d+_power$/.test(e)), soc = find(/^sensor\.solar_envoy_\d+_battery$/);
  const stored = find(/_available_battery_energy$/), capE = find(/_battery_capacity$/);
  const S = {x: [], solar: [], home: [], batt: [], soc: [], kwh: [], grid: []};
  const p1 = re => find(new RegExp('slimmelezer\\w*_' + re + '$')), gIn = p1('power_consumed'), gOut = p1('power_produced');
  const regs = d => ['1', '2'].map(n => p1(`energy_${d}_tariff_${n}`)), rIn = regs('consumed'), rOut = regs('produced');
  const sum = (v, es) => es.every(e => e && v[e] != null) ? es.reduce((a, e) => a + v[e], 0) : null;
  S.hasGrid = !!gIn;
  const capLast = [...U.rows].reverse().find(r => r[1][capE] != null);
  S.cap = capLast ? capLast[1][capE] : null;                 // kWh (stored from Wh)
  const resE = find(/_reserve_battery_energy$/), resLast = [...U.rows].reverse().find(r => r[1][resE] != null);
  S.reserve = resLast ? resLast[1][resE] : null;              // kWh the batteries keep back (backup reserve)
  for (const [t, v] of U.rows) {
    S.x.push(t);
    S.solar.push(v[prod] == null ? null : Math.max(0, v[prod]) / 1000);    // the Envoy reads a few W negative at night
    const b = bats.filter(e => v[e] != null);
    S.batt.push(b.length ? b.reduce((a, e) => a + v[e], 0) / 1000 : null);
    // Home use (2026-12-18): the Envoy's "consumption" is its net CT plus solar, but that CT is wired as a house-load CT
    // (it sees neither solar nor the batteries), so it counts solar twice. With the P1 meter, use the energy balance
    // grid + solar + battery out instead; rows from before the meter keep the Envoy's figure.
    const sol = v[prod] == null ? 0 : Math.max(0, v[prod]) / 1000, bt = S.batt[S.batt.length - 1];
    S.home.push(v[gIn] != null && bt != null ? (v[gIn] - (v[gOut] || 0)) / 1000 + sol + bt : v[cons] == null ? null : v[cons] / 1000);
    S.soc.push(v[soc] ?? null);
    S.grid.push(v[gIn] == null ? null : (v[gIn] - (v[gOut] || 0)) / 1000);
    // kWh stored; rows from before it was recorded (2026-12-08) fall back to charge % x capacity
    S.kwh.push(v[stored] ?? (v[soc] != null && S.cap ? v[soc] / 100 * S.cap : null));
  }
  const lastRow = U.rows[U.rows.length - 1][1];
  S.today = {use: lastRow['sensor.house_consumption_today'], solar: lastRow['sensor.solar_production_today']};
  // HA's house_consumption_today is built from the Envoy's consumption, which counts solar twice (see above): on a day the
  // meter covers from its first quarter hour, sum the minute home-use values instead (gaps over 5 min are not bridged)
  const d0 = new Date().setHours(0, 0, 0, 0) / 1000, i0 = S.x.findIndex(t => t >= d0);
  if (S.hasGrid && i0 >= 0 && S.x[i0] - d0 < 900 && U.rows[i0][1][gIn] != null) {
    let kwh = 0;
    for (let i = i0 + 1; i < S.x.length; i++) {
      const dt = S.x[i] - S.x[i - 1];
      if (dt <= 300 && S.home[i] != null && S.home[i - 1] != null) kwh += (S.home[i] + S.home[i - 1]) / 2 * dt / 3600;
    }
    S.today.use = kwh;
  }
  // today's grid import and export from the meter's registers: now minus the first reading of the day
  const first = U.rows.find(([t, v]) => day(t) === day(Date.now() / 1000) && sum(v, rIn) != null);
  if (first && sum(lastRow, rIn) != null) {
    S.today.imp = sum(lastRow, rIn) - sum(first[1], rIn);
    S.today.exp = sum(lastRow, rOut) == null ? null : sum(lastRow, rOut) - sum(first[1], rOut);
    S.today.gridFrom = first[0];
  }
  S.error = U.error; S.t = U.rows[U.rows.length - 1][0];
  return S;
}
function useMsg(){
  const U = D.usage;
  return 'Not connected yet' + (U && U.error ? ': ' + U.error : ': waiting for Home Assistant access.');
}
const zeroHook = u => {
  if (u.scales.y.min >= 0) return;
  const c = u.ctx, y = u.valToPos(0, 'y', true);
  c.save(); c.strokeStyle = css('--text-muted'); c.lineWidth = devicePixelRatio;
  c.beginPath(); c.moveTo(u.bbox.left, y); c.lineTo(u.bbox.left + u.bbox.width, y); c.stroke(); c.restore();
};
function battWord(v){ return v == null ? '—' : Math.abs(v) < 0.02 ? 'idle' : v > 0 ? `${kw(v)} out` : `${kw(-v)} in`; }
function useChart(id, el, keyEl, S, span, height, small, defs, unit, yRange, fmt){
  const now = Date.now() / 1000, x0 = now - span;
  const ax = {stroke: css('--text-muted'), grid: {stroke: css('--grid'), width: 1}, font: small ? '10.5px system-ui' : '11.5px system-ui'};
  const keyAt = i => `<span class="gkt">${i == null ? 'latest' : esc((day(S.x[i]) !== day(now) ? (small ? wd(S.x[i]) : wday(S.x[i])) + ' ' : '') + hm(S.x[i]))}</span>` +
    defs.map(([c, l, k, f]) => `<span><i style="background:var(${c})"></i>${esc(l)} <b class="${f === battWord || f === gridWord ? 'vw' : 'vn'}">${(f || fmt)(S[k][i ?? S.x.length - 1])}</b></span>`).join('') + `<span>${unit}</span>`;
  if (charts[id]) charts[id].destroy();
  charts[id] = new uPlot({
    width: Math.max(200, el.clientWidth), height,
    tzDate: ts => uPlot.tzDate(new Date(ts*1e3), TZ),
    padding: [6, 8, 0, 0],
    // shared time mark, matched by time: with the main page's glance charts, or across the Energy page's charts
    cursor: {y: false, points: {size: 5}, sync: {key: small ? 'glance' : 'energy', setSeries: false},
             ...(small ? {drag: {x: false, y: false, setScale: false}} : {drag: {x: true, y: false}})},
    select: {show: !small}, legend: {show: false},
    scales: {x: {time: true, range: () => [x0, now]}, y: {range: yRange}},
    axes: [{...ax, ticks: {stroke: css('--grid'), size: 3}, size: small ? 22 : 30, space: small ? 52 : 70,
            values: (u, sp) => sp.map(t => hm(t) === '00:00' ? wday(t) : hm(t))},
           {...ax, ticks: {show: false}, size: small ? 30 : 40, gap: 3, space: 22, label: unit, labelSize: 13, labelGap: 0,
            labelFont: (small ? '10.5px' : '11.5px') + ' system-ui'}],
    series: [{}, ...defs.map(([c]) => ({stroke: css(c), width: small ? 1.75 : 2, points: {show: false}}))],
    hooks: {draw: [zeroHook], setCursor: [u => { keyEl.innerHTML = keyAt((u.cursor.left < 0 || u.cursor.left > u.over.clientWidth) ? null : u.cursor.idx); }]},
  }, [S.x, ...defs.map(([, , k]) => S[k])], el);
  keyEl.innerHTML = keyAt(null);
}
function gridWord(v){ return v == null ? '—' : Math.abs(v) < 0.02 ? '0' : v > 0 ? `${kw(v)} in` : `${kw(-v)} out`; }
const powerDefs = S => PW.filter(([, , k]) => k !== 'grid' || S.hasGrid).map(([c, l, k]) => [c, l, k, k === 'batt' ? battWord : k === 'grid' ? gridWord : kw]);
// "grid 3.2 kWh in, 0.1 out today", or "since 19:23" when the day's first reading came after its first minutes
const gridToday = S => S.today.imp == null ? '' : `grid ${S.today.imp.toFixed(1)} kWh in` + (S.today.exp == null ? '' : `, ${S.today.exp.toFixed(1)} out`) +
  (S.today.gridFrom - 900 > new Date(S.today.gridFrom * 1000).setHours(0, 0, 0, 0) / 1000 ? ' since ' + hm(S.today.gridFrom) : ' today');
const powerRange = (u, mn, mx) => [Math.min(0, Math.floor((mn || 0) * 2) / 2), Math.max(0.5, Math.ceil((mx || 0) * 1.1 * 2) / 2)];
const when = t => (day(t) === day(Date.now()/1000) ? '' : 'tomorrow ') + hm(t);

function drawGlance(){
  const el = $('energy-glance');
  if (!el || !D) return;
  const P = D.prices || {}, rows = P.rows || [], c = cur(rows), a = ahead(rows);
  const k = [document.documentElement.clientWidth, matchMedia('(prefers-color-scheme: dark)').matches, rows.length].join('|');
  if (k !== key) {
    key = k;
    el.innerHTML = `<div class="gt gc third" id="gt-price"><div class="gh"><a class="gl" href="/page/energy.html" title="Longer ranges and a table on the Energy page">Electricity price ›</a>
      <span class="gv" id="gv-price"></span><span class="gs" id="gs-price"></span></div><div class="gkey" id="gk-price"></div><div class="gplot" id="gc-price"></div></div>
      <div class="gt gc third" id="gt-use"><div class="gh"><a class="gl" href="/page/energy.html#t-use" title="7 days on the Energy page">Home power ›</a>
      <span class="gv" id="gv-use"></span><span class="gs" id="gs-use"></span></div><div class="gkey" id="gk-use"></div><div class="gplot" id="gc-use"></div>
      <p class="e-wait" id="use-wait"></p></div>
      <div class="gt gc third" id="gt-bat"><div class="gh"><a class="gl" href="/page/energy.html#t-use" title="7 days on the Energy page">Battery ›</a>
      <span class="gv" id="gv-bat"></span><span class="gs" id="gs-bat"></span></div><div class="gkey" id="gk-bat"></div><div class="gplot" id="gc-bat"></div></div>`;
    priceChart('glance', $('gc-price'), $('gk-price'), rows, 128, true);
  }
  $('gv-price').innerHTML = c ? `${ct(consumer(c))}<small> ct/kWh</small>` : '—';
  // short, so it fits a third of the row; the full sentence is the tooltip
  $('gs-price').textContent = a ? `low ${ct(consumer(a.lo))} at ${hm(a.lo[0])}` : (P.error || '');
  $('gs-price').title = a ? `Cheapest ahead ${when(a.lo[0])} at ${ct(consumer(a.lo))}, dearest ${when(a.hi[0])} at ${ct(consumer(a.hi))} ct/kWh with tax` : '';
  $('gt-price').title = 'Day-ahead price per quarter hour, EPEX NL. "with tax" adds 21% VAT and the energy tax; no supplier markup. ' +
    (P.error ? 'Last fetch failed: ' + P.error : '');
  const S = usage();
  $('use-wait').textContent = S ? '' : useMsg(); $('use-wait').hidden = !!S; $('gt-bat').hidden = !S;
  if (S) {
    const i = S.x.length - 1;
    $('gv-use').innerHTML = `${kw(S.home[i])}<small> kW used</small>`;
    $('gs-use').textContent = S.today.use != null ? `today ${S.today.use.toFixed(1)} kWh` : '';
    $('gv-bat').innerHTML = S.kwh[i] == null ? '—' : `${S.kwh[i].toFixed(1)}<small> / ${S.cap ? S.cap.toFixed(0) : '?'} kWh</small>`;
    $('gs-bat').textContent = (S.soc[i] == null ? '' : `${S.soc[i].toFixed(0)}%`) + (S.reserve != null ? ` · reserve ${S.reserve.toFixed(1)} kWh` : '');
    useChart('g-bat', $('gc-bat'), $('gk-bat'), S, 86400, 128, true, [['--series-3', 'stored', 'kwh', v => v == null ? '—' : v.toFixed(1)]], 'kWh', () => [0, S.cap || 10]);
    $('gt-use').title = 'From Home Assistant, which reads the Enphase gateway and the smart meter (P1) every minute. Battery: out = discharging, in = charging. Grid: in = import, out = export.' +
      (gridToday(S) ? ' ' + gridToday(S).replace(/^grid/, 'Grid') + '.' : '') +
      (S.error ? ' Last poll failed: ' + S.error : '');
    useChart('g-use', $('gc-use'), $('gk-use'), S, 86400, 128, true, powerDefs(S), 'kW', powerRange);
  }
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
  const S = usage();
  $('use-box').hidden = !S;
  if (!S) { $('use-sub').textContent = useMsg(); return; }
  const i = S.x.length - 1;
  $('use-sub').textContent = `Now: ${kw(S.home[i])} kW used, ${kw(S.solar[i])} kW solar, battery ${S.batt[i] == null || Math.abs(S.batt[i]) < 0.02 ? 'idle' : battWord(S.batt[i]).replace(' ', ' kW ')} at ${S.soc[i] == null ? '—' : S.soc[i].toFixed(0) + '%'}` +
    (S.hasGrid ? `, grid ${gridWord(S.grid[i]).replace(' ', ' kW ')}` : '') +
    (S.today.use != null ? `; today ${S.today.use.toFixed(1)} kWh used` : '') + (S.today.solar != null ? `, ${S.today.solar.toFixed(1)} kWh solar` : '') +
    (gridToday(S) ? `; ${gridToday(S)}` : '') +
    `. Recorded since ${wday(S.x[0])} ${hm(S.x[0])}.` + (S.error ? ' Last poll failed: ' + S.error : '');
  const us = $('use-ranges'), span = urange === '7d' ? 7 * 86400 : 86400;
  us.innerHTML = [['24h', '24 hours'], ['7d', '7 days']].map(([v, l]) => `<button type="button" data-v="${v}" aria-pressed="${v === urange}">${l}</button>`).join('');
  us.onclick = e => { const b = e.target.closest('button'); if (!b) return; urange = b.dataset.v; store.set('urange', urange); drawPage(); };
  useChart('p-use', $('c-use'), $('k-use'), S, span, 280, false, powerDefs(S), 'kW', powerRange);
  const pct = i => S.soc[i ?? S.x.length - 1];
  useChart('p-soc', $('c-soc'), $('k-soc'), S, span, 150, false, [['--series-3', 'stored', 'kwh', v => v == null ? '—' : v.toFixed(1)]], 'kWh',
    () => [0, S.cap || 10]);
  $('soc-sub').textContent = S.cap ? `of ${S.cap.toFixed(1)} kWh usable capacity (both batteries); now ${S.kwh[i] == null ? '—' : S.kwh[i].toFixed(1)} kWh, ${pct() == null ? '—' : pct().toFixed(0) + '%'}` +
    (S.reserve != null ? `; the batteries keep ${S.reserve.toFixed(1)} kWh in reserve and do not discharge below it` : '') : '';
}

async function load(){
  try { D = await (await fetch('/energy.json', {cache: 'no-store'})).json(); } catch (e) { return; }
  drawGlance(); drawPage();
}
load();
setInterval(load, 120000);     // usage is polled every minute; the price changes per quarter hour
// the now line moves; redraw it every minute without refetching
setInterval(() => { for (const u of Object.values(charts)) u.redraw(false); }, 60000);
let w = document.documentElement.clientWidth;
window.addEventListener('resize', () => { clearTimeout(window._erz); window._erz = setTimeout(() => {
  const nw = document.documentElement.clientWidth; if (nw === w) return; w = nw; key = ''; drawGlance(); drawPage(); }, 200); });
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => { key = ''; drawGlance(); drawPage(); });
})();
