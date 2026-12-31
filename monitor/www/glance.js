// The top of the page: the at-a-glance tiles (machine and quota in one row), the Needs-you card (everything
// waiting for a person, gathered from status.json, agents.json and missions.json) and the Missions-in-flight
// card (missions.json, written by the mission tracker; its buttons post to /request), and the Hand-offs card
// (handoffs.json, written by tools/handoff; its buttons post to /request with kind 'handoff').
// Globals used: esc, fmtAt, fmtT, fmtDate, ago, last, agentsData, sparkSvg, queueLi, store, css, TZ, $id, keepScroll.
let missionsData = null;
let handoffsData = null;
const GLANCE_SPAN = 3 * 3600;

// ---- At a glance: the machine as small charts of the last 3 h, disk and quota as tiles ----
// Memory and CPU are stacked by category (monitor.CATS) in the colours of the System resources charts: blue
// Lean, orange queue workers, purple Claude sessions, grey the rest. Hovering one chart moves a cursor on all
// of them, and the key under each title reads that moment's values (the latest sample otherwise). The charts
// are built once and only get new data every 30 s; a new width, theme or set of tiles rebuilds them.
const G_CAT = {lean: ['--series-1', 'Lean'], queue: ['--series-2', 'queue'], claude: ['--series-4', 'Claude'], rest: ['--rest', 'rest']};
const G_GROUPS = ['lean', 'queue', 'claude', 'rest'];
let gCharts = {}, gKey = '', gNow = 0;
const gSum = o => Object.values(o || {}).reduce((a, b) => a + b, 0);
const gTick = v => Number.isInteger(v) || Math.abs(v) >= 10 ? v.toFixed(0) : v.toFixed(1);
const gAlpha = (c, a) => /^#[0-9a-f]{6}$/i.test(c) ? c + a : c;

function tileHtml({label, value, sub, href, level, spark, title}){
  return `<a class="gt gm${level ? ' ' + level : ''}" href="${href}" title="${esc(title || 'Details below')}">
    <span class="gh"><span class="gl">${esc(label)}</span><span class="gv">${value}</span><span class="gs">${esc(sub || '')}</span></span>${spark || ''}</a>`;
}

function chartTile(id, label, cls, href){
  return `<div class="gt gc ${cls || ''}" id="gt-${id}"><div class="gh"><a class="gl" href="/page/system.html#${href || 't-sys'}" title="The detailed charts, with any range, on the System page">${esc(label)} ›</a>
    <span class="gv" id="gv-${id}"></span><span class="gs" id="gs-${id}"></span></div>
    <div class="gkey" id="gk-${id}"></div><div class="gplot" id="gc-${id}"></div></div>`;
}

function setTile(id, {value, sub, level}){
  $id('gv-' + id).innerHTML = value; $id('gs-' + id).textContent = sub || '';
  $id('gt-' + id).classList.toggle('warn', level === 'warn'); $id('gt-' + id).classList.toggle('alarm', level === 'alarm');
}

// the key line under a chart's title: one swatch and value per series, at the cursor (with its time) or the latest sample
function setKey(id, t, items){
  const when = `<span class="gkt">${t == null || t === 'now' ? 'latest' : esc(fmtT(t))}</span>`;   // always there: see .gkt
  $id('gk-' + id).innerHTML = when + items.map(([c, l, v, dashed]) => `<span><i${dashed ? ` class="dash" style="border-color:var(${c})"` : ` style="background:var(${c})"`}></i>${esc(l)} <b class="vn">${v}</b></span>`).join('');
}

function gChart(id, height, series, data, yRange, yLabel, onCursor){
  const el = $id('gc-' + id);
  if (!el) return;
  if (!gCharts[id]) {
    const ax = {stroke: css('--text-muted'), grid: {stroke: css('--grid'), width: 1}, font: '10.5px system-ui'};
    gCharts[id] = new uPlot({
      width: Math.max(180, el.clientWidth), height,
      tzDate: ts => uPlot.tzDate(new Date(ts*1e3), TZ),
      padding: [6, 8, 0, 0],
      cursor: {y: false, sync: {key: 'glance'}, drag: {x: false, y: false, setScale: false}, points: {size: 5}},
      select: {show: false},
      legend: {show: false},
      scales: {x: {time: true, range: () => [gNow - GLANCE_SPAN, gNow]}, y: {range: yRange}},
      axes: [{...ax, ticks: {stroke: css('--grid'), size: 3}, size: 22, gap: 2, space: 52, values: (u, sp) => sp.map(fmtT)},
             {...ax, ticks: {show: false}, size: 30, gap: 3, space: 20, values: (u, vals) => vals.map(gTick),
              label: yLabel, labelSize: 13, labelGap: 0, labelFont: '10.5px system-ui'}],
      series: [{}, ...series],
      // left outside the plot: the synced time is off this chart (the price tile reaches into tomorrow); show the latest
      hooks: {setCursor: [u => u._on && u._on((u.cursor.left < 0 || u.cursor.left > u.over.clientWidth) ? null : u.cursor.idx)]},
    }, data, el);
  } else gCharts[id].setData(data);
  gCharts[id]._on = onCursor;
  onCursor(null);
}

// stacked areas: cumulative sums, drawn top category first so each lower one paints over it
function gStacked(id, height, rows, pick, unit, yRange, line){
  const x = rows.map(r => r.t), cum = []; let acc = x.map(() => 0);
  for (const g of G_GROUPS) { acc = acc.map((a, i) => { const v = pick(rows[i]); return v == null ? null : (a ?? 0) + (v[g] ?? 0); }); cum.push(acc); }
  const order = G_GROUPS.map((g, i) => i).reverse();
  const series = order.map(i => { const c = css(G_CAT[G_GROUPS[i]][0]); return {stroke: c, fill: c, width: 1, points: {show: false}}; });
  // line: one more series drawn over the stack, not added to it (swap on the memory chart), dashed
  if (line) series.push({stroke: css(line.color), width: 1.75, dash: [5, 4], points: {show: false}});
  gChart(id, height, series, [x, ...order.map(i => cum[i]), ...(line ? [line.ys] : [])], yRange, unit, idx => {
    const j = idx ?? rows.length - 1, r = rows[j], v = r && pick(r);
    setKey(id, idx == null ? 'now' : r.t, G_GROUPS.map(g => [G_CAT[g][0], G_CAT[g][1], v ? (v[g] ?? 0).toFixed(1) : '—'])
      .concat(line ? [[line.color, line.label, line.ys[j] == null ? '—' : line.ys[j].toFixed(1), true]] : []));
  });
}

function gLines(id, height, x, defs, unit, yRange, fmt){
  const series = defs.map(d => { const c = css(d.color); return {stroke: c, width: 1.75, fill: d.fill ? gAlpha(c, '33') : undefined, points: {show: false}}; });
  gChart(id, height, series, [x, ...defs.map(d => d.ys)], yRange, unit, idx => {
    const j = idx ?? x.length - 1;
    setKey(id, idx == null ? 'now' : x[j], defs.map(d => [d.color, d.label, d.ys[j] == null ? '—' : fmt(d.ys[j])]));
  });
}

function drawGlance(){
  const el = document.getElementById('glance');
  if (!el || !last || !last.system) return;
  const sy = last.system, M = sy.machine || [], r = M.length ? M[M.length-1] : null, now = last.updated;
  if (!r) { el.innerHTML = ''; gKey = ''; return; }
  gNow = now;
  const recent = M.filter(x => x.t >= now - GLANCE_SPAN - 60), cores = sy.cores_total || 1;
  const P = sy.psi || [], lp = P.length ? P[P.length-1] : null, pr = P.filter(x => x[0] >= now - GLANCE_SPAN - 60);
  const hasSwap = !!sy.swap_total_gib;
  const key = [hasSwap, has('quota'), !!lp, document.documentElement.clientWidth, matchMedia('(prefers-color-scheme: dark)').matches].join('|');
  if (key !== gKey) {
    for (const u of Object.values(gCharts)) u.destroy();
    gCharts = {}; gKey = key;
    el.classList.toggle('g4', has('quota')); el.classList.toggle('g3', !has('quota'));   // as many columns as tiles
    // one row of three (2026-12-08, dbenbenn: load, disk and stalls dropped for space, swap as a dashed line on
    // memory): memory, CPU and the 7-day quota; the electricity row below (energy.js) matches it
    el.innerHTML = chartTile('mem', 'Memory', 'third') + chartTile('cpu', 'CPU', 'third') + chartTile('net', 'Network ping', 'third', 't-net') + (!has('quota') ? '' :
      '<div class="gt gc gq third" id="gt-quota"><div class="gh"><span class="gl">Quota, 7 days</span>' +
      '<span class="gv" id="gv-quota"></span><span class="gs" id="gs-quota"></span></div><div class="gkey" id="gk-quota"></div><div class="gplot" id="gc-quota"></div></div>');
  }
  // memory: trouble is memory and swap nearly gone together (the banner's rule), not a full page cache
  const memUsed = gSum(r.mem), avail = sy.free_gib, swapFree = sy.swap_free_gib || 0;
  const swapUsed = hasSwap ? sy.swap_total_gib - swapFree : null;
  setTile('mem', {value: `${memUsed.toFixed(1)}<small> / ${r.total.toFixed(0)} GiB</small>`,
    sub: `${avail} GiB available`,
    level: avail + swapFree < 4 ? 'alarm' : avail < 4 ? 'warn' : ''});
  const swapMax = Math.max(0, ...recent.map(x => x.swap ?? 0));
  gStacked('mem', 128, recent, x => x.mem, 'GiB', [0, Math.max(r.total, Math.ceil(swapMax))],
    hasSwap ? {label: 'swap', color: '--text-secondary', ys: recent.map(x => x.swap ?? null)} : null);
  const cpu = r.cpu ? gSum(r.cpu) : null;
  setTile('cpu', {value: cpu == null ? '—' : `${cpu.toFixed(1)}<small> / ${cores} cores</small>`, sub: `load ${r.load1.toFixed(2)}`});
  // scaled to what is visible, so a core or two of use is not lost against all of them
  gStacked('cpu', 128, recent, x => x.cpu, 'cores', (u, mn, mx) => [0, Math.min(cores, Math.max(1, Math.ceil((mx || 0) * 1.15)))]);
  // network: median ping to the router and the internet; amber when the last 5 min to the router were slow or lossy
  const net = r.net || {}, mean = f => { const v = recent.slice(-10).map(x => x.net && x.net.router && f(x.net.router)).filter(v => v != null);
    return v.length ? v.reduce((a, b) => a + b, 0) / v.length : 0; };
  setTile('net', {value: net.router ? (net.router.ms == null ? 'no reply' : `${net.router.ms.toFixed(0)}<small> ms</small>`) : '—',
    sub: net.signal != null ? `${net.signal} dBm, ${net.freq < 3000 ? '2.4' : net.freq < 5925 ? '5' : '6'} GHz` : net.dev ? 'wired' : '',
    level: mean(p => p.loss) >= 50 ? 'alarm' : mean(p => p.loss) >= 5 || mean(p => p.ms) >= 80 ? 'warn' : ''});
  gLines('net', 128, recent.map(x => x.t), [
    {label: 'router', color: '--series-1', ys: recent.map(x => (x.net && x.net.router && x.net.router.ms) ?? null)},
    {label: 'internet', color: '--series-2', ys: recent.map(x => (x.net && x.net.inet && x.net.inet.ms) ?? null)}],
    'ms', (u, mn, mx) => [0, Math.max(50, Math.ceil((mx || 0) * 1.15))], v => v.toFixed(0));
  if (!has('quota')) return;
  const q = last.quota ? last.quota.series : [], qn = [...q].reverse().find(x => x[3] != null);
  setTile('quota', {value: qn ? `${qn[3].toFixed(0)}<small> %</small>` : '—', sub: qn && qn[4] ? `resets ${fmtAt(qn[4])}` : '',
    level: qn && qn[3] >= 90 ? 'alarm' : qn && qn[3] >= 75 ? 'warn' : ''});
  if (typeof quotaChart === 'function') quotaChart('gc-quota', 3, 7 * 86400, '7-day window', true);
  // where the numbers come from (the Quota card said so until it was dropped, 2026-12-02)
  const qq = last.quota || {};
  $id('gt-quota').title = qq.source === 'api' ? `From the subscription usage endpoint, polled every 5 min (last poll ${ago(Math.round(now - qq.api_t))}). Dashed diagonal: the pace of even use over the window. Solid lines: past resets; dashed: the next`
    : `From the newest rate-limit record in the agents' transcripts` + (qq.api_error ? `; the usage endpoint is failing: ${qq.api_error}` : '');
}

// a new width or theme rebuilds the charts (drawGlance's key); phones fire resize while scrolling, so width only
let gWidth = document.documentElement.clientWidth;
window.addEventListener('resize', () => { clearTimeout(window._grz); window._grz = setTimeout(() => {
  const w = document.documentElement.clientWidth; if (w === gWidth) return; gWidth = w; keepScroll(drawGlance); }, 200); });
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => keepScroll(drawGlance));

// ---- Needs you ----
const WAITS = {you: ['WAITING FOR YOU', 'warn'], start: ['READY TO START', 'ready'], claude: ['CLAUDE WORKING', 'running'],
               platform: ['WAITING FOR PROVE2.ME', ''], done: ['COMPLETE', 'done']};

function drawNeeds(){
  const el = document.getElementById('needs');
  if (!el || !last) return;
  const rows = [];   // {text (html), sub (html)}
  for (const m of (missionsData && missionsData.missions) || []) {
    const cur = m.steps.find(s => s.state === 'blocked' || s.state === 'failed') || m.steps.find(s => s.state !== 'done');
    if (m.waits === 'you') rows.push({text: `<a href="#m-${esc(m.key)}">${esc(m.title)}</a>: ${esc((m.alerts && m.alerts[0]) || (cur && (cur.detail || cur.title)) || '')}`, tag: 'mission'});
    else if (m.waits === 'start') rows.push({text: `<a href="#m-${esc(m.key)}">${esc(m.title)}</a>: ${esc(cur.title)} is ready to start`, tag: 'mission'});
  }
  for (const h of (handoffsData && handoffsData.handoffs) || []) {
    if (['stalled', 'failed', 'blocked'].includes(h.state)) rows.push({text: `<a href="#ho-${esc(h.key)}">${esc(h.title)}</a>: ${esc(h.detail)}`, tag: 'hand-off'});
    else if (h.state === 'ready' && !h.auto) rows.push({text: `<a href="#ho-${esc(h.key)}">${esc(h.title)}</a>: the wait is over; its wrap-up is ready to start`, tag: 'hand-off'});
  }
  for (const s of last.sections || []) {
    for (const a of s.alerts || []) {
      const t = (s.alert_since || {})[a];
      rows.push({text: `<a href="${secLink(s)}">${esc(carveView(s).title)}</a>${s.state === 'running' ? '' : ' (' + esc(s.state) + ')'}: <span class="atext">${esc(a)}</span>` +
        (t ? ` <span class="nage" title="${s.state === 'failed' ? 'stopped' : 'first seen'} ${esc(fmtAt(t))}">· ${esc(ago(Math.max(0, Math.round(Date.now() / 1000 - t))))}</span>` : '') +
        (s.step_log ? ` · <a href="${esc(s.step_log.url)}" target="_blank" rel="noopener">${esc(s.step_log.step)} log</a>` : ''), tag: 'alert'});
    }
    if (s.silent) rows.push({text: `Agent <a href="${groupHref(s.parent.name)}">${esc(s.parent.name)}</a> may be stuck: nothing in its log for ${esc(fmtDur(Date.now() / 1000 - s.silent))}`, tag: 'silent'});
    // a stale report of a running agent: the agent's own row above speaks for it
    if (s.stale && !(s.kind === 'report' && s.parent && s.parent.state === 'running')) rows.push({text: `<a href="${secLink(s)}">${esc(carveView(s).title)}</a> is stale: no update for ${Math.round(s.age_secs / 60)} min`, tag: 'stale'});
  }
  for (const p of last.problems || []) rows.push({text: 'Unreadable section file: ' + esc(p), tag: 'section'});
  // the Disk tile left the main page (2026-12-08); its amber level lives on here
  const dn = last.system && last.system.disk && last.system.disk.now;
  if (dn && dn.free < 40) rows.push({text: `<a href="/page/system.html#t-disk">Disk</a>: ${dn.free.toFixed(0)} GiB free; the proof queue stops launching new work below 40 GiB (the banner warns below 20)`, tag: 'disk'});
  // Home Assistant's own failure alerts cannot fire while it is down; the monitor polls it every minute (2026-12-12)
  const ha = last.ha;
  if (ha && ha.down_since) rows.push({text: `<a href="/page/system.html#t-ha">Home Assistant</a> not answering since ${esc(fmtAt(ha.down_since))}` +
    ` (${esc(ago(Math.max(0, Math.round(Date.now() / 1000 - ha.down_since))))})${ha.error ? ': <span class="atext">' + esc(ha.error) + '</span>' : ''}`, tag: 'home assistant'});
  if (ha && ha.lights_down_since && !ha.down_since && ha.lights) rows.push({text: `<a href="/page/system.html#t-ha">Home Assistant</a>: ` +
    `${ha.lights.unavailable} of ${ha.lights.total} lights unavailable since ${esc(fmtAt(ha.lights_down_since))}` +
    ` (${esc(ago(Math.max(0, Math.round(Date.now() / 1000 - ha.lights_down_since))))}; Zigbee coordinator?)` +
    ` <span class="atext">${esc(ha.lights.names.join(', '))}${ha.lights.unavailable > ha.lights.names.length ? ', …' : ''}</span>`, tag: 'home assistant'});
  const Q = agentsData && agentsData.queue;
  if (Q && (Q.needs_person || []).length)
    rows.push({text: `Proof queue: ${Q.needs_person.length} group${Q.needs_person.length > 1 ? 's' : ''} the queue will not retry by itself`, tag: 'queue',
               more: `<ul class="nlist">${Q.needs_person.map(queueLi).join('')}</ul>`, k: 'queue'});
  const age = n => n == null ? '' : n < 3600 ? Math.round(n/60) + ' min' : n < 172800 ? Math.round(n/3600) + ' h' : Math.round(n/86400) + ' days';
  (last.inboxes || []).forEach((e, i) => {
    if (e.missing) rows.push({text: `${esc(e.label)}: directory missing (${esc(e.dir)})`, tag: 'inbox'});
    else if (e.count) rows.push({text: `${esc(e.label)}: ${e.count} waiting · oldest ${esc(age(e.oldest_s))}`, tag: 'inbox', k: 'inbox' + i,
      more: `<div class="nitems">${e.items.map(n => `<a href="/inbox/${i}/${encodeURIComponent(n)}" target="_blank" rel="noopener">${esc(n)}</a>`).join(' · ')}${e.count > e.items.length ? ' …' : ''}</div>`});
  });
  const opened = new Set([...el.querySelectorAll('details[open]')].map(d => d.dataset.k));
  el.innerHTML = rows.length ? '<ul class="needs">' + rows.map(r => `<li><span class="ntag">${esc(r.tag)}</span>` +
      (r.more ? `<details data-k="${esc(r.k)}"${opened.has(r.k) ? ' open' : ''}><summary>${r.text}</summary>${r.more}</details>` : `<span>${r.text}</span>`) + '</li>').join('') + '</ul>'
    : '<p class="allclear">Nothing needs you right now.</p>';
  const h = document.getElementById('t-needs');
  h.innerHTML = 'Needs you' + (rows.length ? ` <span class="count">${rows.length}</span>` : '');
}

// ---- Missions in flight ----
const STEP_WHO = {you: 'you', platform: 'prove2.me', claude: 'Claude'};
const pendingClicks = {};   // key -> {action, at}

function missionCard(m){
  const [wtxt, wcls] = WAITS[m.waits] || [m.waits, ''];
  const start = m.startable && m.steps.find(s => s.id === m.startable);
  const startLabel = start ? (start.state === 'ready' ? 'Start: ' : 'Retry: ') + start.title.replace(/:.*/, '') : '';
  const click = pendingClicks[m.key];
  const busy = click && !(m.pending && click.rid && m.pending.rid === click.rid);
  const steps = m.steps.map(s => `<li class="${s.state}" title="${esc(s.title)}: ${esc(s.state)}">
      <span class="sn">${esc(s.title)}</span><span class="sw">${esc(STEP_WHO[s.who] || s.who)} · ${esc(s.state)}</span>
      ${s.detail ? `<span class="sd">${esc(s.detail)}</span>` : ''}</li>`).join('');
  const tasks = start ? `<details class="mtasks"><summary>What ${esc(start.title.replace(/:.*/, ''))} will do (${m.tasks[start.id].length} tasks)</summary><ol>${m.tasks[start.id].map(t => `<li>${esc(t)}</li>`).join('')}</ol></details>` : '';
  const res = m.pending && m.pending.result ? `<p class="mres${/^failed/.test(m.pending.result) ? ' bad' : ''}">Last ${esc(m.pending.action)} ${esc(fmtAt(m.pending.at))}: ${esc(m.pending.result)}</p>` : '';
  const err = m.check_error ? `<p class="mres bad">Last API check failed: ${esc(m.check_error)}</p>` : '';
  const alerts = (m.alerts || []).map(a => `<p class="mres bad"><b>${esc(a)}</b></p>`).join('');
  const sr = m.submit_retry || {};
  // open gap-review rows (DECISIONS.md in the repo), listed on their own page (dbenbenn 2026-11-28)
  const dec = m.decisions && m.decisions.open ? `<p class="mres"><a href="/page/decisions.html?key=${encodeURIComponent(m.key)}">${m.decisions.open} open decision${m.decisions.open === 1 ? '' : 's'}</a> of ${m.decisions.total} in the gap review</p>` : '';
  const subRun = sr.running ? `<p class="mres">Submit run <code>${esc(sr.unit || '')}</code> going since ${esc(fmtAt(sr.started))} · <a href="/#h-${esc(sr.section)}">live progress</a></p>` : '';
  return `<article class="ms" id="m-${esc(m.key)}">
    <div class="mhead"><span class="mt">${esc(m.title)}</span><span class="badge ${wcls}">${esc(wtxt)}</span>
      <span class="mbtns">
        <button class="btn" data-key="${esc(m.key)}" data-act="check"${busy ? ' disabled' : ''}>${busy && click.action === 'check' ? 'Checking…' : 'Check now'}</button>
        ${sr.offered ? `<button class="btn primary" data-key="${esc(m.key)}" data-act="submit" data-label="${esc(sr.label)}"${busy ? ' disabled' : ''}>${busy && click.action === 'submit' ? 'Starting…' : esc(sr.label)}</button>` : ''}
        ${start ? `<button class="btn primary" data-key="${esc(m.key)}" data-act="start" data-step="${esc(start.title)}"${busy ? ' disabled' : ''}>${busy && click.action === 'start' ? 'Starting…' : esc(startLabel)}</button>` : ''}
      </span></div>
    ${alerts}${dec}${subRun}
    <ol class="msteps">${steps}</ol>
    ${tasks}${res}${err}
    <p class="meta">${m.links.map(l => `<a href="${esc(l.url)}" target="_blank" rel="noopener">${esc(l.label)}</a>`).join(' · ')}
      ${m.repo ? ' · repo <code>' + esc(m.repo.replace(/^\/home\/[^/]+/, '~')) + '</code>' : ''}${m.memory ? ' · memory <code>' + esc(m.memory) + '</code>' : ''}
      ${m.statements ? ' · statements: ' + esc(m.statements) : ''}
      · checked ${m.checked ? esc(ago(Math.round(Date.now()/1000 - m.checked))) : 'never'}</p>
  </article>`;
}

function drawMissions(){
  const el = document.getElementById('missions'), sub = document.getElementById('missions-sub');
  if (!el) return;
  const D = missionsData;
  if (!D || !D.updated) {
    sub.textContent = 'The mission tracker has not written anything yet (mission-tracker.service).';
    el.innerHTML = ''; return;
  }
  const stale = Date.now()/1000 - D.updated > 300;
  if (VIEW === 'done') { sub.textContent = 'Missions whose five steps are all done; each leaves this list 3 days after completing.'; }
  else sub.innerHTML = (stale ? `<b class="warntxt">The mission tracker last wrote ${esc(ago(Math.round(Date.now()/1000 - D.updated)))}: is mission-tracker.service running?</b> ` : '') +
    `From hand-over to post-approval cleanup. prove2.me is checked every ${Math.round((D.auto_every || 900) / 60)} min and when you click Check now; ` +
    'Start runs that step as a headless Claude agent (subscription), which marks the step done when it finishes.';
  // complete missions are on the Finished page
  const M = D.missions.filter(m => m.complete === (VIEW === 'done'));
  el.innerHTML = M.length ? M.map(missionCard).join('') : `<p class="empty">${VIEW === 'main' ? 'No mission is between hand-over and cleanup.' : 'No mission completed in the last 3 days.'}</p>`;
}

async function loadMissions(){
  try { missionsData = await (await fetch('/missions.json?' + Date.now())).json(); } catch (e) { return; }
  keepScroll(() => { drawMissions(); drawNeeds(); if (typeof drawFinishedLinks === 'function') drawFinishedLinks(); });
}

document.addEventListener('click', async e => {
  const b = e.target.closest('#missions button[data-act]');
  if (!b) return;
  const key = b.dataset.key, action = b.dataset.act;
  if (action === 'start' && !confirm(`Start a headless Claude agent (on the subscription) for “${b.dataset.step}” of ${key}?`)) return;
  if (action === 'submit' && !confirm(`${b.dataset.label} ${key} on prove2.me? This runs p2m_submit.py with the API key: the site button's calls (publish each item, then launch) with no 20-minute cap.`)) return;
  pendingClicks[key] = {action};
  keepScroll(drawMissions);
  try {
    const r = await fetch('/request', {method: 'POST', headers: {'Content-Type': 'application/json', 'X-Monitor-Request': '1'}, body: JSON.stringify({action, key})});
    const j = await r.json();
    if (!r.ok) throw new Error(j.error || r.status);
    pendingClicks[key].rid = j.queued;
  } catch (err) { delete pendingClicks[key]; alert('The request failed: ' + err.message); drawMissions(); return; }
  // the tracker picks requests up within a few seconds; poll until this mission reports the outcome
  for (let i = 0; i < 30; i++) {
    await new Promise(res => setTimeout(res, 2000));
    await loadMissions();
    const m = (missionsData.missions || []).find(x => x.key === key);
    if (m && m.pending && m.pending.rid === pendingClicks[key].rid) break;
  }
  delete pendingClicks[key];
  keepScroll(drawMissions);
});

loadMissions(); setInterval(loadMissions, 30000);

// ---- Hand-offs ----
// An agent whose remaining work is a long wait hands it to tools/handoff and exits; the service watches
// the units (no tokens) and this card offers the wrap-up agent once they end.
const HO_BADGE = {waiting: ['WAITING', ''], stalled: ['STALLED', 'warn'], ready: ['READY TO START', 'ready'],
                  running: ['CLAUDE WORKING', 'running'], failed: ['WRAP-UP FAILED', 'warn'],
                  blocked: ['WAITING FOR YOU', 'warn'], done: ['DONE', 'done']};
const hoClicks = {};

function handoffCard(h){
  const [btxt, bcls] = HO_BADGE[h.state] || [h.state, ''];
  const click = hoClicks[h.key];
  const busy = click && !(h.pending && click.rid && h.pending.rid === click.rid);
  const label = h.state === 'ready' ? 'Start wrap-up' : h.state === 'stalled' ? 'Send a Claude to look' : 'Retry wrap-up';
  const agentLink = n => `<a href="/page/agent.html?name=${encodeURIComponent(n)}">${esc(n)}</a>`;
  const units = Object.entries(h.units || {}).map(([u, a]) => `<code>${esc(u)}</code> ${a ? 'running' : 'ended'}`).join(' · ');
  const res = h.pending && h.pending.result ? `<p class="mres${/^failed/.test(h.pending.result) ? ' bad' : ''}">Last ${esc(h.pending.action)} ${esc(fmtAt(h.pending.at))}: ${esc(h.pending.result)}</p>` : '';
  const prog = h.progress_age != null ? ` · progress file changed ${esc(ago(h.progress_age))}` : '';
  return `<article class="ms" id="ho-${esc(h.key)}">
    <div class="mhead"><span class="mt">${esc(h.title)}</span><span class="badge ${bcls}">${esc(btxt)}</span>
      <span class="mbtns">
        ${h.state !== 'done' ? `<button class="btn" data-key="${esc(h.key)}" data-act="check"${busy ? ' disabled' : ''}>${busy && click.action === 'check' ? 'Checking…' : 'Check now'}</button>` : ''}
        ${h.startable ? `<button class="btn primary" data-key="${esc(h.key)}" data-act="start"${busy ? ' disabled' : ''}>${busy && click.action === 'start' ? 'Starting…' : esc(label)}</button>` : ''}
      </span></div>
    <p class="hod">${esc(h.detail)}</p>
    ${res}
    <p class="meta">${units || 'no units'}${prog}${h.log_line ? ' · log: <code>' + esc(h.log_line) + '</code>' : ''}</p>
    <p class="meta">${h.from ? 'handed off by ' + agentLink(h.from) : ''}${h.agent ? ' · wrap-up ' + agentLink(h.agent) : ''}
      ${h.section ? ` · <a href="/#h-${esc(h.section)}">live progress</a>` : ''}${h.auto ? ' · starts by itself' : ''}
      ${h.repo ? ' · records <code>' + esc(h.repo.replace(/^\/home\/[^/]+/, '~')) + '</code>' : ''}
      · checked ${h.checked ? esc(ago(Math.round(Date.now()/1000 - h.checked))) : 'never'}</p>
  </article>`;
}

function drawHandoffs(){
  const el = document.getElementById('handoffs'), sub = document.getElementById('handoffs-sub');
  if (!el) return;
  const D = handoffsData;
  if (!D || !D.updated) { sub.textContent = 'The hand-off service has not written anything yet (handoff.service).'; el.innerHTML = ''; return; }
  const stale = Date.now()/1000 - D.updated > 600;
  if (VIEW === 'done') sub.textContent = 'Hand-offs whose wrap-up is done; each leaves this list 3 days later.';
  else sub.innerHTML = (stale ? `<b class="warntxt">The hand-off service last wrote ${esc(ago(Math.round(Date.now()/1000 - D.updated)))}: is handoff.service running?</b> ` : '') +
    `Long waits a headless agent handed over before exiting, so no Claude is woken just to read a status line. The units are checked every ${Math.round((D.every || 60) / 60)} min (no tokens); ` +
    'when they end, Start runs a fresh wrap-up agent (subscription), which marks the hand-off done.';
  const L = D.handoffs.filter(h => (h.state === 'done') === (VIEW === 'done'));
  el.innerHTML = L.length ? L.map(handoffCard).join('') : `<p class="empty">${VIEW === 'main' ? 'Nothing handed off.' : 'No hand-off finished in the last 3 days.'}</p>`;
}

async function loadHandoffs(){
  try { handoffsData = await (await fetch('/handoffs.json?' + Date.now())).json(); } catch (e) { return; }
  keepScroll(() => { drawHandoffs(); drawNeeds(); });
}

document.addEventListener('click', async e => {
  const b = e.target.closest('#handoffs button[data-act]');
  if (!b) return;
  const key = b.dataset.key, action = b.dataset.act;
  if (action === 'start' && !confirm(`Start a headless Claude agent (on the subscription) to wrap up ${key}?`)) return;
  hoClicks[key] = {action};
  keepScroll(drawHandoffs);
  try {
    const r = await fetch('/request', {method: 'POST', headers: {'Content-Type': 'application/json', 'X-Monitor-Request': '1'}, body: JSON.stringify({action, key, kind: 'handoff'})});
    const j = await r.json();
    if (!r.ok) throw new Error(j.error || r.status);
    hoClicks[key].rid = j.queued;
  } catch (err) { delete hoClicks[key]; alert('The request failed: ' + err.message); drawHandoffs(); return; }
  for (let i = 0; i < 30; i++) {
    await new Promise(res => setTimeout(res, 2000));
    await loadHandoffs();
    const h = (handoffsData.handoffs || []).find(x => x.key === key);
    if (h && h.pending && h.pending.rid === hoClicks[key].rid) break;
  }
  delete hoClicks[key];
  keepScroll(drawHandoffs);
});

loadHandoffs(); setInterval(loadHandoffs, 30000);
