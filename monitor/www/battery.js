// Battery planner page (2026-12-11, dbenbenn: a page for Carey on what the battery plan is doing, and why).
// Data: /battery.json (energy.battery_json: the planner's plan.json, tick.json and log.txt, read only) and
// /energy.json (day-ahead prices; the battery level and reserve from Home Assistant). Everything is worded for
// someone who is not technical: plain sentences first, numbers in ct/kWh and %, the planner's log folded away.
(() => {
const $ = id => document.getElementById(id);
const esc = s => String(s ?? '').replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const TZ = 'Europe/Berlin';    // same clock as Amsterdam
const css = v => getComputedStyle(document.documentElement).getPropertyValue(v).trim();
const hm = t => new Date(t*1000).toLocaleTimeString('de-DE', {timeZone: TZ, hour: '2-digit', minute: '2-digit'});
const day = t => new Date(t*1000).toLocaleDateString('en-CA', {timeZone: TZ});
const wday = t => new Date(t*1000).toLocaleDateString('en-GB', {timeZone: TZ, weekday: 'long', day: 'numeric', month: 'long'});
const nowS = () => Date.now() / 1000;
const ct = v => v == null ? '—' : (v * 100).toFixed(1);
const Q = 900;
const consumer = r => r[1] + r[2] + r[4];       // market + 21% VAT + energy tax incl. VAT, as on the Energy page
const ROUND_TRIP = 0.87;                         // the README's measured cycle efficiency
const COL = {charge: '--series-1', hold: '--series-4', price: '--series-2', level: '--series-3', reserve: '--text-muted'};

// "today", "tomorrow", "yesterday" or the weekday, for a time
function dword(t){
  const d = day(t), n = nowS();
  if (d === day(n)) return 'today';
  if (d === day(n + 86400)) return 'tomorrow';
  if (d === day(n - 86400)) return 'yesterday';
  return new Date(t*1000).toLocaleDateString('en-GB', {timeZone: TZ, weekday: 'long'});
}
const at = t => `${dword(t) === 'today' ? '' : dword(t) + ' '}${hm(t)}`;
const atAfter = t => `${hm(t)}${dword(t) === 'today' ? '' : ' ' + dword(t)}`;    // "08:30 tomorrow"
const isDark = () => getComputedStyle(document.documentElement).colorScheme === 'dark';
// a legend or list swatch matching the chart: solid for charge, striped for hold
const swatch = (mode, extra = '') => mode === 'hold'
  ? `<span class="sw hatch" style="--c:var(${COL.hold})${extra}"></span>` : `<span class="sw" style="background:var(${COL[mode]})${extra}"></span>`;
function ago(t){
  const m = Math.round((nowS() - t) / 60);
  return m < 1 ? 'just now' : m < 60 ? `${m} min ago` : m < 48 * 60 ? `${Math.round(m / 60)} h ago` : `${Math.round(m / 1440)} days ago`;
}
function midnight(t){ const d = day(t); let m = t - (t % Q); while (day(m - Q) === d) m -= Q; return m; }

let B = null, E = null, charts = {};

// ---- data
function prices(){ return (E && E.prices && E.prices.rows) || []; }
function actions(){
  const p = B && B.plan;
  return p ? (p.actions || []).map(a => ({...a, s: Date.parse(a.start) / 1000, e: Date.parse(a.end) / 1000})) : [];
}
const planAge = () => B && B.plan ? nowS() - Date.parse(B.plan.created) / 1000 : null;
const planStale = () => planAge() != null && planAge() > 36 * 3600;          // battery_runner.tick ignores it then
function battery(){
  const U = E && E.usage;
  if (!U || !(U.rows || []).length) return null;
  const ids = Object.keys(U.entities || {}), find = re => ids.find(e => re.test(e));
  const soc = find(/^sensor\.solar_envoy_\d+_battery$/), stored = find(/_available_battery_energy$/),
        cap = find(/_battery_capacity$/), res = find(/_reserve_battery_energy$/), bats = ids.filter(e => /_encharge_\d+_power$/.test(e));
  const S = {x: [], soc: [], res: []};
  let capV = null;
  for (const [t, v] of U.rows) {
    if (v[cap] != null) capV = v[cap];
    S.x.push(t); S.soc.push(v[soc] ?? null);
    S.res.push(v[res] != null && capV ? 100 * v[res] / capV : null);
  }
  const last = U.rows[U.rows.length - 1];
  const b = bats.filter(e => last[1][e] != null);
  S.cap = capV; S.t = last[0];
  S.now = {soc: last[1][soc], kwh: last[1][stored], power: b.length ? b.reduce((a, e) => a + last[1][e], 0) / 1000 : null,
           res: S.res[S.res.length - 1]};
  return S;
}

// the price word for a quarter, against the rest of its own day: cheapest third, middle, dearest third
function priceWord(r){
  const d = day(r[0]), v = prices().filter(x => day(x[0]) === d).map(consumer).sort((a, b) => a - b);
  if (v.length < 8) return ['', ''];
  const x = consumer(r);
  return x <= v[Math.floor(v.length / 3)] ? ['cheap', 'cheap'] : x >= v[Math.floor(2 * v.length / 3)] ? ['dear', 'expensive'] : ['mid', 'average'];
}
const rowsIn = (s, e) => prices().filter(r => r[0] >= s && r[0] < e);
const mean = rs => rs.length ? rs.reduce((a, r) => a + consumer(r), 0) / rs.length : null;
// the dearest hour in [s, e): its start and its mean price
function dearestHour(s, e){
  const rs = rowsIn(s, e);
  let best = null;
  for (let i = 0; i + 4 <= rs.length; i++) {
    const m = mean(rs.slice(i, i + 4));
    if (!best || m > best.p) best = {t: rs[i][0], p: m};
  }
  return best;
}

// what a step of the plan means, in words, and why the planner chose it
function stepText(a){
  if (a.mode === 'charge') return {short: 'Charging', what: `Charge the battery from the grid, up to ${a.pct}%`};
  if (a.mode === 'hold') return {short: 'Saving', what: `Save the battery's charge for later (keep up to ${a.pct}%)`};
  return {short: 'Normal', what: 'Normal: the battery powers the house and stores extra solar', now: 'The battery powers the house and stores extra solar'};
}
function stepWhy(a){
  const avg = mean(rowsIn(a.s, a.e));
  if (a.mode === 'normal') return avg == null ? '' : `Electricity costs about ${ct(avg)} ct/kWh then.`;
  const pk = dearestHour(a.e, a.e + 18 * 3600);
  if (avg == null || !pk) return '';
  if (a.mode === 'charge') {
    const worth = avg < pk.p * ROUND_TRIP;
    return `Electricity is cheap then (about ${ct(avg)} ct/kWh). Around ${atAfter(pk.t)} it will cost ${ct(pk.p)} ct, so ` +
      (worth ? `storing some now pays off, even after the bit that is lost going in and out of the battery.`
             : `storing some now should pay off once the house's use and solar are taken into account.`);
  }
  return `Electricity is fairly cheap then (about ${ct(avg)} ct/kWh), so the house uses the grid and the battery keeps ` +
    `what it has for around ${atAfter(pk.t)}, when electricity costs ${ct(pk.p)} ct. Solar can still top the battery up.`;
}
// the plan as a full timeline from `from` to the plan's end, with the gaps filled by "normal"
function timeline(from){
  const p = B.plan, end = Date.parse(p.until) / 1000 + Q, out = [];
  let t = from;
  for (const a of actions().filter(a => a.e > from).sort((x, y) => x.s - y.s)) {
    if (a.s > t) out.push({mode: 'normal', s: t, e: a.s});
    out.push({...a, s: Math.max(a.s, from)});
    t = a.e;
  }
  if (t < end) out.push({mode: 'normal', s: t, e: end});
  return out;
}
const stepAt = (tl, t) => tl.find(a => a.s <= t && t < a.e) || null;

// ---- the parts of the page
function drawMode(){
  const el = $('mode'), T = B && B.tick;
  if (!B || (!B.plan && !T)) {
    el.className = 'mode err';
    el.innerHTML = `<b>The planner is not running yet.</b> There is no plan to show. ` +
      `<span class="hint">${esc(B ? B.error || `nothing in ${B.dir}` : 'could not reach the monitor')}</span>`;
    return;
  }
  const live = T && T.live;
  el.className = 'mode ' + (live ? 'live' : 'test');
  el.innerHTML = (live
    ? `<b>The planner is on.</b> It sets the battery every 15 minutes to follow the plan below.`
    : `<b>Test mode.</b> The planner makes a fresh plan every hour and notes what it would do, but it does not change the battery yet. ` +
      `Until it is switched on, the battery runs on its usual Enphase settings, so what the battery really does can differ from the plan.`) +
    (planStale() ? ` <b>The latest plan is from ${esc(wday(Date.parse(B.plan.created) / 1000))}, too old to follow</b>, so the planner leaves the battery at its normal reserve until it makes a new one.` : '');
}

// What the grid meter says about today (2026-12-17: the smart meter's P1 port, read by a SlimmeLezer into Home Assistant;
// the Enphase gateway's own grid figures miss the battery's trading). From the meter's import/export registers in the
// monitor's minute readings, each minute's kWh priced at its quarter's price. Bought electricity costs market + VAT +
// energy tax (no supplier fees). Sold: the same price until net metering ends on 2027-01-01, then the bare market price,
// a guess at a dynamic contract's feed-in rate.
const NET_METERING_END = Date.parse('2027-01-01T00:00:00+01:00') / 1000;
const kwhs = v => v.toFixed(Math.abs(v) < 1 ? 2 : 1);
function gridToday(){
  const U = E && E.usage;
  if (!U || !(U.rows || []).length) return null;
  const ids = Object.keys(U.entities || {}), reg = d => ['1', '2'].map(n => ids.find(e => new RegExp(`slimmelezer\\w*_energy_${d}_tariff_${n}$`).test(e)));
  const rIn = reg('consumed'), rOut = reg('produced'), all = [...rIn, ...rOut];
  if (all.some(e => !e)) return null;
  const sum = (v, es) => es.reduce((a, e) => a + v[e], 0), P = new Map(prices().map(r => [r[0], r]));
  const pts = U.rows.filter(([t, v]) => day(t) === day(nowS()) && all.every(e => v[e] != null));
  if (pts.length < 2) return null;
  const G = {from: pts[0][0], imp: 0, exp: 0, cost: 0, priced: true};
  for (let i = 1; i < pts.length; i++) {
    const [t0, a] = pts[i - 1], [t1, b] = pts[i], di = sum(b, rIn) - sum(a, rIn), de = sum(b, rOut) - sum(a, rOut);
    G.imp += di; G.exp += de;
    const r = P.get(Math.floor((t0 + t1) / 2 / Q) * Q);
    if (!r) { G.priced = false; continue; }
    G.cost += di * consumer(r) - de * (t1 < NET_METERING_END ? consumer(r) : r[1]);
  }
  return G;
}

function drawNow(tl){
  const S = battery(), r = prices().find(x => x[0] <= nowS() && nowS() < x[0] + Q), tiles = [];
  if (S && S.now.soc != null) {
    const pw = S.now.power, doing = pw == null ? '' : Math.abs(pw) < 0.05 ? 'Resting (not charging or discharging).'
      : pw > 0 ? `Powering the house: ${pw.toFixed(1)} kW going out.` : `Charging: ${(-pw).toFixed(1)} kW going in.`;
    tiles.push(`<div class="tile"><div class="lab">Battery</div><div class="big">${S.now.soc.toFixed(0)}%` +
      (S.now.kwh != null && S.cap ? ` <small>${S.now.kwh.toFixed(1)} of ${S.cap.toFixed(0)} kWh</small>` : '') + `</div>` +
      `<div class="bar"><i style="width:${Math.max(0, Math.min(100, S.now.soc))}%"></i></div><p>${doing}` +
      (nowS() - S.t > 600 ? ` <span class="hint">(as of ${hm(S.t)})</span>` : '') + `</p></div>`);
  } else tiles.push(`<div class="tile"><div class="lab">Battery</div><div class="big">—</div><p class="hint">The battery level can't be read right now.</p></div>`);
  // Home Assistant down (2026-12-12): the planner's own reading from Enphase's cloud, if it is newer
  const T = B && B.tick;
  if ((!S || nowS() - S.t > 600) && T && T.soc != null && T.source === 'Enphase' && (!S || T.checked > S.t)) {
    tiles[0] = `<div class="tile"><div class="lab">Battery</div><div class="big">${Math.round(T.soc)}%</div>` +
      `<div class="bar"><i style="width:${Math.max(0, Math.min(100, T.soc))}%"></i></div>` +
      `<p>Read from Enphase's website at ${hm(T.checked)}. <span class="hint">The house's Home Assistant, which normally gives the minute-by-minute reading, isn't answering${S ? ' since ' + at(S.t) : ''}.</span></p></div>`;
  }
  if (r) {
    const [cls, w] = priceWord(r), today = prices().filter(x => day(x[0]) === day(nowS()));
    let lo = today[0], hi = today[0];
    for (const x of today) { if (consumer(x) < consumer(lo)) lo = x; if (consumer(x) > consumer(hi)) hi = x; }
    tiles.push(`<div class="tile"><div class="lab">Electricity price now</div><div class="big">${ct(consumer(r))} <small>ct per kWh</small></div>` +
      `<p>${w ? `That is <span class="word ${cls}">${w}</span> for today. ` : ''}Today: lowest ${ct(consumer(lo))} at ${hm(lo[0])}, highest ${ct(consumer(hi))} at ${hm(hi[0])}.</p></div>`);
  } else tiles.push(`<div class="tile"><div class="lab">Electricity price now</div><div class="big">—</div></div>`);
  if (tl && !planStale()) {
    const cur = stepAt(tl, nowS()), nxt = tl.find(a => a.s > nowS() && a.mode !== 'normal');
    const T = stepText(cur || {mode: 'normal'});
    tiles.push(`<div class="tile"><div class="lab">What the plan says now</div><div class="big">${T.short}</div>` +
      `<p>${esc(T.now || T.what)}${cur && cur.mode !== 'normal' ? `, until ${at(cur.e)}` : ''}.` +
      (nxt ? ` Next: ${esc(stepText(nxt).what.charAt(0).toLowerCase() + stepText(nxt).what.slice(1))} from ${at(nxt.s)}.`
           : ' Nothing special planned after that.') + `</p></div>`);
  } else tiles.push(`<div class="tile"><div class="lab">What the plan says now</div><div class="big">Normal</div><p>No current plan, so the battery just works as usual.</p></div>`);
  const G = gridToday();
  if (G) {
    const since = G.from - Q > midnight(nowS()) ? ` since ${hm(G.from)}` : ' today';
    tiles.push(`<div class="tile"><div class="lab">Electricity${since}, from the meter</div><div class="big">` +
      (G.priced ? `€${Math.abs(G.cost).toFixed(2)} <small>${G.cost < 0 ? 'earned' : 'spent'}</small>` : '—') + `</div>` +
      `<p>Bought ${kwhs(G.imp)} kWh from the grid, sold ${kwhs(G.exp)} kWh back. ` +
      `<span class="hint">From the electricity meter itself, priced per quarter hour with tax but without the supplier's fees` +
      (nowS() < NET_METERING_END ? '; electricity sold back counts at the same price as bought until 1 January 2027' : '; electricity sold back counts at the bare market price') +
      (G.priced ? '' : '; some quarters have no price, so no total') + `.</span></p></div>`);
  }
  $('now').innerHTML = tiles.join('');
}

function drawPlan(tl){
  const p = B && B.plan;
  if (!p) { $('plan-sub').textContent = 'No plan yet.'; $('steps').innerHTML = ''; return; }
  const created = Date.parse(p.made || p.created) / 1000, n = actions().length;
  $('plan-sub').textContent = `Made ${at(created)} (${ago(created)}), with the battery at ${Math.round(p.soc)}%; a fresh plan is made every hour. It runs until ${at(Date.parse(p.until) / 1000 + Q)}.` +
    (n ? '' : ` Prices don't change enough in this stretch to make charging from the grid worthwhile, so the battery just works as usual.`);
  const t = nowS();
  $('steps').innerHTML = tl.map(a => {
    const T = stepText(a), cls = a.e <= t ? 'past' : a.s <= t ? 'cur' : '';
    const sw = a.mode === 'normal' ? '' : swatch(a.mode);
    const days = day(a.s) !== day(a.e - 1) ? `${dword(a.s)} ${hm(a.s)} – ${dword(a.e)} ${hm(a.e)}` : `${dword(a.s)} ${hm(a.s)}–${hm(a.e)}`;
    return `<li class="${cls}"><span class="when">${esc(days)}</span><span class="what">${sw}${esc(T.what)}</span><span class="why">${esc(stepWhy(a))}</span></li>`;
  }).join('');
}

// shaded bands for the plan's steps, and the dashed now line
const planHook = levels => u => {
  const c = u.ctx, dpr = devicePixelRatio, top = u.bbox.top, h = u.bbox.height;
  c.save();
  for (const a of actions()) {
    const x0 = u.valToPos(a.s, 'x', true), x1 = u.valToPos(a.e, 'x', true);
    if (x1 < u.bbox.left || x0 > u.bbox.left + u.bbox.width) continue;
    const l = Math.max(x0, u.bbox.left), r = Math.min(x1, u.bbox.left + u.bbox.width);
    if (levels) {               // the plan's target level, dashed
      const y = u.valToPos(a.pct, 'y', true);
      c.strokeStyle = css(COL[a.mode]); c.lineWidth = 2.5 * dpr; c.setLineDash([6 * dpr, 4 * dpr]);
      c.beginPath(); c.moveTo(l, y); c.lineTo(r, y); c.stroke();
    }
    // charge: a solid tint; hold: diagonal stripes, so the two differ by pattern too (2026-12-11, dbenbenn: in dark
    // mode on a phone the faint blue and purple tints looked the same)
    const dark = isDark(), col = css(COL[a.mode]);
    c.save(); c.beginPath(); c.rect(l, top, r - l, h); c.clip();
    if (a.mode === 'hold') {
      c.globalAlpha = dark ? 0.10 : 0.06; c.fillStyle = col; c.fillRect(l, top, r - l, h);
      c.globalAlpha = dark ? 0.55 : 0.40; c.strokeStyle = col; c.lineWidth = 1.5 * dpr; c.setLineDash([]);
      const gap = 7 * dpr; c.beginPath();
      for (let x = l - h; x < r; x += gap) { c.moveTo(x, top + h); c.lineTo(x + h, top); }
      c.stroke();
    } else {
      c.globalAlpha = levels ? (dark ? 0.22 : 0.12) : (dark ? 0.34 : 0.20); c.fillStyle = col; c.fillRect(l, top, r - l, h);
    }
    c.restore();
  }
  const x = u.valToPos(nowS(), 'x', true);
  if (x >= u.bbox.left && x <= u.bbox.left + u.bbox.width) {
    c.strokeStyle = css('--text-secondary'); c.lineWidth = 1.5 * dpr; c.setLineDash([4 * dpr, 3 * dpr]);
    c.beginPath(); c.moveTo(x, top); c.lineTo(x, top + h); c.stroke();
  }
  c.restore();
};

function range(){
  const rows = prices(), x0 = midnight(nowS());
  const pEnd = rows.length ? rows[rows.length - 1][0] + Q : nowS() + 3600;
  const plEnd = B && B.plan ? Date.parse(B.plan.until) / 1000 + Q : 0;
  return [x0, Math.max(pEnd, plEnd, nowS() + 3600)];
}
function baseOpts(el, x0, x1, unit, yRange, keyFn, hook){
  const ax = {stroke: css('--text-muted'), grid: {stroke: css('--grid'), width: 1}, font: '12px system-ui'};
  return {
    width: Math.max(260, el.clientWidth), height: el.id === 'c-price' ? 240 : 200,
    tzDate: ts => uPlot.tzDate(new Date(ts*1e3), TZ), padding: [8, 10, 0, 0],
    cursor: {y: false, points: {size: 6}, sync: {key: 'battery', setSeries: false}, drag: {x: false, y: false, setScale: false}},
    select: {show: false}, legend: {show: false},
    scales: {x: {time: true, range: () => [x0, x1]}, y: {range: yRange}},
    axes: [{...ax, ticks: {stroke: css('--grid'), size: 3}, size: 30, space: 60,
            values: (u, sp) => sp.map(t => hm(t) === '00:00' ? new Date(t*1000).toLocaleDateString('en-GB', {timeZone: TZ, weekday: 'short'}) : hm(t))},
           {...ax, ticks: {show: false}, size: 42, gap: 3, space: 26, label: unit, labelSize: 14, labelGap: 0, labelFont: '12px system-ui'}],
    hooks: {draw: [hook], setCursor: [u => keyFn((u.cursor.left < 0 || u.cursor.left > u.over.clientWidth) ? null : u.posToVal(u.cursor.left, 'x'))]},
  };
}
function stepWord(tl, t){
  const a = tl && stepAt(tl, t);
  return a ? `<span>${a.mode === 'normal' ? 'plan: normal' : `${swatch(a.mode)}plan: ${a.mode === 'charge' ? 'charge from grid' : 'save charge'}`}</span>` : '';
}

function drawPrice(tl){
  const el = $('c-price'), rows = prices(), [x0, x1] = range();
  const vis = rows.filter(r => r[0] + Q > x0 && r[0] < x1);
  const pts = vis.length ? [...vis, [vis[vis.length - 1][0] + Q, ...vis[vis.length - 1].slice(1)]] : [];
  $('lg-price').innerHTML = `<span><span class="ln" style="border-color:var(${COL.price})"></span>price</span>` +
    `<span>${swatch('charge', ';opacity:.6')}plan: charge from the grid</span>` +
    `<span>${swatch('hold')}plan: save the battery's charge</span>`;
  const key = t => {
    const tt = t ?? nowS(), r = rows.find(x => x[0] <= tt && tt < x[0] + Q);
    $('k-price').innerHTML = r ? `<span class="gkt">${esc(at(r[0]))}–${hm(r[0] + Q)}</span><span>price <b>${ct(consumer(r))}</b> ct/kWh</span>${stepWord(tl, tt)}` : '';
  };
  if (charts.price) charts.price.destroy();
  charts.price = new uPlot({...baseOpts(el, x0, x1, 'ct/kWh', (u, mn, mx) => [Math.min(0, Math.floor(mn)), Math.ceil(mx * 1.08)], key, planHook(false)),
    series: [{}, {stroke: css(COL.price), width: 2, points: {show: false}, paths: uPlot.paths.stepped({align: 1})}]},
    [pts.map(r => r[0]), pts.map(r => consumer(r) * 100)], el);
  key(null);
}

function drawLevel(tl){
  const el = $('c-level'), S = battery(), [x0, x1] = range();
  if (!S) { $('level-sub').textContent = 'The battery level cannot be read right now.'; return; }
  const idx = S.x.map((t, i) => t >= x0 ? i : -1).filter(i => i >= 0);
  // the plan's expected level per quarter (plan.steps: [t, % at the quarter's end, use, solar]) joined on the time axis
  const steps = (B && B.plan && B.plan.steps) || [], exp = new Map(steps.map(r => [r[0] + Q, r[1]]));
  const xs = [...new Set([...idx.map(i => S.x[i]), ...steps.map(r => r[0] + Q).filter(t => t >= x0)])].sort((a, b) => a - b);
  const pos = new Map(idx.map(i => [S.x[i], i]));
  // quarters Home Assistant missed, from the planner's Enphase readings (enphase.json rows [t, soc, use, solar]):
  // one point at the end of each quarter (Enphase gives the % after it) with no HA reading in it (2026-12-12: HA down 01:54-09:44)
  const haT = idx.map(i => S.x[i]), hasHA = (a, b) => { const k = haT.findIndex(t => t >= a); return k >= 0 && haT[k] < b; };
  const enp = new Map((((B && B.enphase) || {}).rows || []).filter(r => r[0] + Q > x0 && r[1] != null && !hasHA(r[0], r[0] + Q))
    .map(r => [r[0] + Q, r[1]]));
  if (enp.size) for (const t of enp.keys()) if (!xs.includes(t)) xs.push(t);
  xs.sort((a, b) => a - b);
  const soc = xs.map(t => pos.has(t) ? S.soc[pos.get(t)] : enp.has(t) ? enp.get(t) : null), res = xs.map(t => pos.has(t) ? S.res[pos.get(t)] : null);
  const want = xs.map(t => exp.has(t) ? exp.get(t) : null);
  $('level-sub').textContent = `Both batteries together hold ${S.cap ? S.cap.toFixed(1) : '?'} kWh when full.` +
    (S.now.res != null ? ` The reserve is set to ${S.now.res.toFixed(0)}% right now.` : '') +
    (enp.size ? ` Where the line has no wiggles, the house's Home Assistant was down and the level comes from Enphase's website, every 15 minutes.` : '');
  $('lg-level').innerHTML = `<span><span class="ln" style="border-color:var(${COL.level})"></span>battery level</span>` +
    `<span><span class="ln" style="border-color:var(${COL.reserve})"></span>reserve setting</span>` +
    (steps.length ? `<span><span class="ln d" style="border-color:var(--text-secondary);border-top-style:dotted"></span>plan expects</span>` : '') +
    `<span><span class="ln d" style="border-color:var(${COL.charge})"></span>plan: charge up to</span>` +
    `<span><span class="ln d" style="border-color:var(${COL.hold})"></span>plan: keep up to</span>`;
  const key = t => {
    let i = null;
    const tt = t ?? nowS(), near = arr => { let j = null; for (let k = 0; k < xs.length; k++) if (xs[k] <= tt + 1 && arr[k] != null) j = k;
      return j != null && tt - xs[j] <= (arr === want ? Q : 300) ? arr[j] : null; };
    const sv = near(soc), rv = near(res), wv = near(want);
    $('k-level').innerHTML = `<span class="gkt">${esc(at(tt))}</span>` +
      (sv != null ? `<span>battery <b>${sv.toFixed(0)}%</b></span>` : '') +
      (rv != null ? `<span>reserve <b>${rv.toFixed(0)}%</b></span>` : '') +
      (wv != null ? `<span>plan expects <b>${wv.toFixed(0)}%</b></span>` : '') + stepWord(tl, tt);
  };
  if (charts.level) charts.level.destroy();
  charts.level = new uPlot({...baseOpts(el, x0, x1, '%', () => [0, 100], key, planHook(true)),
    series: [{}, {stroke: css(COL.level), width: 2.5, points: {show: false}, spanGaps: enp.size > 0},
             {stroke: css(COL.reserve), width: 1.5, points: {show: false}, paths: uPlot.paths.stepped({align: 1})},
             {stroke: css('--text-secondary'), width: 1.5, dash: [2, 3], points: {show: false}, spanGaps: true}]},
    [xs, soc, res, want], el);
  key(null);
}

function whyWords(why){
  let m;
  if (!why) return '';
  if (why === 'no plan') return 'There was no plan';
  if ((m = why.match(/^plan is (\d+) h old/))) return `The plan was too old (${m[1]} hours)`;
  let s = why.startsWith('no action now') ? 'Nothing special was planned for that time'
    : (m = why.match(/^charge (\d\d:\d\d)-(\d\d:\d\d)/)) ? `The plan said: charge from the grid (${m[1]}–${m[2]})`
    : (m = why.match(/^hold (\d\d:\d\d)-(\d\d:\d\d)/)) ? `The plan said: save the battery's charge (${m[1]}–${m[2]})` : why;
  if ((m = why.match(/battery (\d+)%/))) s += `, with the battery at ${m[1]}%`;
  if (/battery % unknown/.test(why)) s += `, but the battery level couldn't be read, so it went back to normal`;
  return s;
}
function didWords(text, live){
  let m;
  if ((m = text.match(/would set reserve (\d+)% -> (\d+)%/))) return `so it would have changed the reserve from ${m[1]}% to ${m[2]}%. In test mode it only noted this; nothing was changed.`;
  if ((m = text.match(/reserve (\d+)% is already right/))) return `and the reserve was already ${m[1]}%, so nothing needed to change.`;
  if ((m = text.match(/setting reserve (\d+)% -> (\d+)%/))) return `so it changed the reserve from ${m[1]}% to ${m[2]}%.`;
  return '';
}
// tick.json's own fields (since 2026-12-11): outcome already | would | set, current and target reserve
function outcomeWords(T){
  if (T.outcome === 'already') return `and the reserve was already ${T.current}%, so nothing needed to change.`;
  if (T.outcome === 'set') return `so it changed the reserve from ${T.current}% to ${T.target}%.`;
  return T.current == null ? `so it would have set the reserve to ${T.target}%. In test mode it only noted this; nothing was changed.`
    : `so it would have changed the reserve from ${T.current}% to ${T.target}%. In test mode it only noted this; nothing was changed.`;
}
function drawLast(){
  const T = B && B.tick, log = (B && B.log) || [];
  const isTick = e => /reserve \d+%|^tick (failed|stopped)/.test(e.text);
  const e = [...log].reverse().find(isTick);
  let html;
  if (!T && !e) html = 'No checks yet.';
  else if (T && T.ok === false) html = `<b>${esc(at(T.checked))}</b> (${ago(T.checked)}): the last check went wrong, so the planner did nothing. The technical notes below say why.`;
  else {
    const t = T ? T.checked : e.t;
    const did = T && T.outcome ? outcomeWords(T) : e && Math.abs(e.t - t) < 600 ? didWords(e.text, T && T.live) : '';
    html = `<b>${esc(at(t))}</b> (${ago(t)}): ${esc(whyWords(T && T.why) || 'It checked the plan')}${did ? ' ' + esc(did) : '.'}`;
  }
  $('last').innerHTML = html + ` <span class="hint">It checks every 15 minutes.</span>`;
  $('log').innerHTML = log.length ? [...log].reverse().slice(0, 40).map(x =>
    esc(`${day(x.t)} ${hm(x.t)}  ${x.text}${x.more.length ? '\n    ' + x.more.join('\n    ') : ''}`)).join('\n') : esc(B && B.error || 'No notes yet.');
}

// the cat's mood follows the plan: asleep when nothing special is planned, playing while charging from the grid,
// on guard while saving the battery's charge, puzzled without a usable plan
const MOODS = {
  sleep: 'the cat is asleep: nothing special to do, the battery just works as usual',
  play: 'the cat is playing: the battery is charging from the grid while power is cheap',
  watch: "the cat is on guard: it is keeping the battery's charge for later",
  puzzled: 'the cat is puzzled: there is no plan to follow right now',
};
function catMood(tl){
  const el = $('cat');
  if (!el) return;
  const a = tl && !planStale() ? stepAt(tl, nowS()) : null;
  const m = !tl || planStale() ? 'puzzled' : !a || a.mode === 'normal' ? 'sleep' : a.mode === 'charge' ? 'play' : 'watch';
  el.className = 'cat ' + m;
  el.setAttribute('aria-label', 'A cat peeking over the card: ' + MOODS[m]);
  $('cat-hit').title = MOODS[m].charAt(0).toUpperCase() + MOODS[m].slice(1) + '.';
  $('cat-cap').textContent = '· ' + CAPS[m];
  const icon = document.querySelector('link[rel="icon"]');
  if (icon && icon.dataset.mood !== m) { icon.type = 'image/svg+xml'; icon.href = catIcon(m); icon.dataset.mood = m; }
}
// the tab icon: the same cat's face, drawn bold enough for 16-32 px, one cue per mood
function catIcon(m){
  const fur = '#e3954a', dk = '#8a4a16', eye = m === 'sleep'
    ? `<path d="M15 37q7 7 14 0M35 37q7 7 14 0" fill="none" stroke="#2a1a0e" stroke-width="5.5" stroke-linecap="round"/>`
    : m === 'watch'
    ? `<ellipse cx="21" cy="37" rx="8" ry="9" fill="#9ccc3c"/><ellipse cx="43" cy="37" rx="8" ry="9" fill="#9ccc3c"/><rect x="18.5" y="28.5" width="5" height="17" rx="2.5" fill="#111"/><rect x="40.5" y="28.5" width="5" height="17" rx="2.5" fill="#111"/>`
    : `<circle cx="22" cy="37" r="7" fill="#9ccc3c"/><circle cx="42" cy="37" r="7" fill="#9ccc3c"/><circle cx="22" cy="38" r="5" fill="#111"/><circle cx="42" cy="38" r="5" fill="#111"/><circle cx="24" cy="35.5" r="1.6" fill="#fff"/><circle cx="44" cy="35.5" r="1.6" fill="#fff"/>`;
  const extra = m === 'sleep' ? `<text x="42" y="22" font-family="system-ui,sans-serif" font-weight="900" font-size="30" fill="#4a6fd0" stroke="#fff" stroke-width="3" paint-order="stroke">z</text>`
    : m === 'play' ? `<circle cx="50" cy="50" r="13" fill="#6f8fd6" stroke="#fff" stroke-width="3"/><path d="M39 47q11-7 22 2M40 55q10-8 20-1" fill="none" stroke="#2f4c8f" stroke-width="2.5"/>`
    : m === 'puzzled' ? `<text x="41" y="27" font-family="system-ui,sans-serif" font-weight="900" font-size="34" fill="#4a6fd0" stroke="#fff" stroke-width="3" paint-order="stroke">?</text>` : '';
  const face = `<g${m === 'puzzled' ? ' transform="rotate(-14 32 40)"' : ''}>` +
    `<path d="M7 30L6 4L27 18Z M57 30L58 4L37 18Z" fill="${fur}" stroke="${dk}" stroke-width="3" stroke-linejoin="round"/>` +
    `<path d="M11 24L10 11L21 19Z M53 24L54 11L43 19Z" fill="#f2a7a7"/>` +
    `<ellipse cx="32" cy="38" rx="27" ry="23" fill="${fur}" stroke="${dk}" stroke-width="3"/>` +
    `<path d="M27 17v7M32 16v8M37 17v7" stroke="${dk}" stroke-width="3" stroke-linecap="round"/>` + eye +
    `<path d="M28 47h8l-4 4.5Z" fill="#d9747a"/></g>`;
  return 'data:image/svg+xml,' + encodeURIComponent(`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64">${face}${extra}</svg>`);
}
const CAPS = {sleep: 'the cat is asleep: nothing special to do', play: 'the cat is playing: charging while power is cheap',
              watch: "the cat is on guard: saving the battery's charge", puzzled: 'the cat is puzzled: no plan right now'};
const SOUNDS = {sleep: 'zzz… mrrp?', play: 'mrrrow!', watch: 'mrrp.', puzzled: 'mew?'};
document.addEventListener('click', e => {
  if (!e.target.closest || !e.target.closest('#cat-hit')) return;
  const m = $('cat').className.replace('cat ', ''), b = $('cat-bubble');
  b.textContent = SOUNDS[m] || 'mrrp?'; b.classList.add('on'); clearTimeout(window._meow);
  window._meow = setTimeout(() => b.classList.remove('on'), 1600);
});

function draw(){
  const tl = B && B.plan ? timeline(Math.max(midnight(nowS()), Date.parse(B.plan.created) / 1000)) : null;
  drawMode(); catMood(tl); drawNow(tl); drawPlan(tl || []); drawPrice(tl); drawLevel(tl); drawLast();
}

async function load(){
  try {
    const [b, e] = await Promise.all([fetch('/battery.json', {cache: 'no-store'}), fetch('/energy.json', {cache: 'no-store'})]);
    B = await b.json(); E = await e.json();
  } catch (err) { if (!B) $('mode').textContent = 'Could not load the data: ' + err; return; }
  draw();
}
load();
setInterval(load, 60000);
let w = document.documentElement.clientWidth;
window.addEventListener('resize', () => { clearTimeout(window._brz); window._brz = setTimeout(() => {
  const nw = document.documentElement.clientWidth; if (nw === w) return; w = nw; draw(); }, 200); });
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', draw);
})();
