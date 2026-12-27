// Agents view and quota charts for index.html. Globals used: esc, fmtAt, ago, css, uPlot, TZ, xTicks, last.
let agentsData = null;
// `top`: the value at the top edge (default the series' maximum); a progress line scaled to its total
// shows a stall as a flat line short of the top
const sparkSvg = (series, w=110, h=24, top=null, label='cost over time') => {
  if (!series || series.length < 2) return '';
  const t0 = series[0][0], t1 = series[series.length-1][0], hi = top || Math.max(...series.map(p=>p[1])) || 1;
  const pts = series.map(p => `${((p[0]-t0)/Math.max(1,t1-t0)*(w-2)+1).toFixed(1)},${(h-1-(p[1]/hi)*(h-2)).toFixed(1)}`).join(' ');
  return `<svg class="spark" width="${w}" height="${h}" viewBox="0 0 ${w} ${h}" role="img" aria-label="${esc(label)}"><polyline points="${pts}"/></svg>`;
};
// the carve's publish progress from its monitoring section's phase history (index.html's `last`)
function liveSpark(d){
  const sec = d.section && last && (last.sections || []).find(s => s.id === d.section);
  const h = sec && sec.history && sec.history['Publish (live)'];
  const ph = sec && (sec.phases || []).find(p => p.name === 'Publish (live)');
  if (!h || h.length < 2 || !ph) return '';
  // the phase counts bundles, statements and pieces of the whole plan (the card's own count, the run
  // state's bundles and pieces so far). Scaled to its own maximum: a stall shows as a flat tail
  const [t, n] = h[h.length - 1], first = h.find(p => p[1] > 0);
  // when the count last changed: a stalled publisher must not read as current
  let k = h.length - 1; while (k > 0 && h[k-1][1] === n) k--;
  const since = k > 0 ? h[k][0] : h[0][0], still = t - since > 1800;
  const tip = `${n} of ${ph.total} bundles, statements and pieces live` +
    (still ? `, unchanged since ${fmtAt(since)}` : ` (last change ${fmtAt(since)})`) +
    (first ? `; the first went live ${fmtAt(first[0])}` : '') + '. Click for the full chart';
  return `<a class="livespark" href="${hrefFor(secOnMain((last && last.sections || []).find(x => x.id === d.section) || {state: 'running', id: d.section}), 'h-' + d.section)}" title="${esc(tip)}">${sparkSvg(h, 96, 20, null, 'items live over time')}</a>`;
}
const fmtUsd = c => c == null ? '—' : '$' + (c >= 100 ? c.toFixed(0) : c.toFixed(2));
const shortModel = m => (m || '').replace(/^claude-/, '');

function stagesHtml(d){
  // the carve section's Publish phase counts the whole plan; run_state.json's rows only what was ever queued
  const sec = d.section && last && (last.sections || []).find(s => s.id === d.section);
  const pub = sec && (sec.phases || []).find(p => p.name === 'Publish (live)');
  const items = pub ? `<span class="items" title="${esc(pub.note || '')}">${liveSpark(d)}${pub.done.toLocaleString()} / ${pub.total.toLocaleString()} live</span>`
    : d.total != null ? `<span class="items">${liveSpark(d)}${d.live} / ${d.total} items live</span>` : '';
  // a step recorded as running after the current one was cut off by a stop; it reruns in its turn
  const ci = d.stages.findIndex(s => s.name === d.current);
  const shown = d.stages.map((s, i) => ci >= 0 && i > ci && s.status === 'running' ? {...s, status: 'pending', stale: true} : s);
  // the label links to the carve's section card (its charts, alerts and step log)
  const nm = sec ? `<a href="${hrefFor(secOnMain(sec), 'h-' + d.section)}" title="This carve's section: progress charts, alerts, logs">${esc(d.name)}</a>` : esc(d.name);
  const lab = d.earlier ? `<span class="lab earlier" title="carve of the earlier batch ${esc(d.earlier)}, which this retry resumes">${nm}</span>` : `<span class="lab">${nm}</span>`;
  return `<div class="pl">${lab}<div class="stages" role="list">` +
    shown.map(s => `<i role="listitem" class="${s.status}${s.name === d.current ? ' cur' : ''}" title="${esc(s.name)}: ${s.stale ? 'interrupted by a stop; runs again after ' + esc(d.current) : s.status}">${esc(s.name)}</i>`).join('') +
    `</div>${items}</div>`;
}

// what started an agent (agents.py started_by)
const STARTERS = {queue: ['QUEUE', 'the proof queue'], handoff: ['HAND-OFF', 'the hand-off service, to wrap up after a wait'],
  tracker: ['MISSION', 'the mission tracker'], agent: ['AGENT', 'the headless agent '], session: ['SESSION', 'the Claude session '],
  script: ['SCRIPT', 'the unit '], shell: ['SHELL', 'a command in a terminal']};
function starterTag(by){
  const k = by && STARTERS[by.kind];
  if (!k) return '';
  return `<span class="badge" title="Started by ${esc(k[1] + (k[1].endsWith(' ') ? by.name : ''))}">BY ${k[0]}</span>`;
}

function agentCard(a){
  const goals = (a.goals || []).map(g => g.url ? `<a href="${esc(g.url)}" target="_blank" rel="noopener">${esc(g.name)}</a>` : `<span>${esc(g.name)}</span>`).join('');
  const when = a.state === 'running' ? `started ${fmtAt(a.started)}` : `${a.started ? fmtAt(a.started) : ''}${a.ended ? ' → ' + fmtAt(a.ended) : ''}`;
  let ph = '';
  if (a.phases) {
    // a retry lists every carve it could resume (and backups of them); show the live ones, fold the rest into a line
    const secs = (last && last.sections) || [];
    const active = d => secs.some(x => x.id === d.section && ['running', 'waiting', 'paused'].includes(x.state));
    const D = a.phases.dirs, on = a.state === 'running' && D.length > 1 && D.some(active) ? D.filter(active) : D;
    const off = D.filter(d => !on.includes(d));
    ph = on.map(stagesHtml).join('') + (off.length ? `<div class="pl idle"><span class="lab">idle</span><span class="items">${off.map(d =>
      `<span title="${esc(d.earlier ? 'carve of the earlier batch ' + d.earlier : 'a carve dir of this batch')}; no driver running; last state change ${esc(fmtAt(d.mtime))}">${esc(d.name)} (since ${esc(fmtAt(d.mtime))})</span>`).join(' · ')}</span></div>` : '');
  }
  else if ((a.goals || []).length) ph = '<div class="pl"><span class="lab">pipeline</span><span class="items">setting up</span></div>';
  const stCls = a.state === 'running' ? 'running' : a.state === 'done' ? 'done' : 'failed';
  return `<article class="ag" id="ag-${esc(a.name)}">
    <div class="head"><a class="name" href="/page/agent.html?name=${encodeURIComponent(a.name)}" title="Open the log">${esc(a.name)}</a>
      <span class="badge ${stCls}">${esc(String(a.state).toUpperCase())}</span>
      <span class="badge">${esc(shortModel(a.model) || '?')}</span>
      <span class="badge ${a.auth === 'key' ? 'key' : 'sub'}" title="${a.auth === 'key' ? 'API key: pays per token' : 'Claude subscription'}">${a.auth === 'key' ? 'API KEY' : 'SUBSCRIPTION'}</span>
      ${starterTag(a.by)}
      <span class="when">${esc(when)}</span>${typeof GROUP !== 'undefined' && !GROUP ? `<a class="solo" href="${groupHref(a.name)}" title="This agent and its sections on a page of their own, where only their progress moves">on its own ↗</a>` : ''}</div>
    <div class="cost">${fmtUsd(a.cost)}${typeof kindIcon === 'function' ? kindIcon('agent') : ''}<small>${a.cost_exact === false ? 'estimate' : a.budget ? 'of $' + a.budget : ''}</small></div>
    ${a.last_text ? `<div class="last" title="${esc(a.last_text)}">${esc(a.last_text)}</div>` : ''}
    ${goals ? `<div class="goals"><span>goal${a.goals.length > 1 ? 's' : ''}:</span>${goals}</div>` : ''}
    ${ph}
    ${a.cost_series && a.cost_series.length > 1 ? `<div style="grid-column:1/3">${sparkSvg(a.cost_series, 140, 22)}</div>` : ''}
  </article>`;
}

// One group per agent (2026-12-02, dbenbenn: an agent's card, its carve's card and its own sections were far
// apart): the agent card, then its carve sections and any of its sections with an alert (.agsecs), then its other
// sections (the queue worker's goal count, the wrapper's cost) folded into one line (.agfold). main.js
// drawSections places the section cards into these boxes; a group is kept across refreshes so the cards and
// their charts inside it survive, and only the agent card's HTML is replaced when it changes.
function agentGroup(a){
  let g = document.getElementById('grp-' + a.name);
  if (!g) {
    g = document.createElement('div'); g.className = 'aggroup'; g.id = 'grp-' + a.name;
    g.innerHTML = '<div class="agcard"></div><div class="agsecs"></div><details class="agfold" hidden><summary></summary><div class="agfoldbox"></div></details>';
    // on the one-agent page, its log too (agent.html in embed mode, scrolling inside its frame; the frame's
    // height can be dragged and is remembered)
    if (typeof GROUP !== 'undefined' && GROUP === a.name) {
      const L = document.createElement('section'); L.className = 'card aglog';
      L.innerHTML = `<h2 id="h-log">Log <a class="solo" href="/page/agent.html?name=${encodeURIComponent(a.name)}">full page ↗</a></h2>` +
        `<div class="aglogbox"><iframe title="Log of ${esc(a.name)}" src="/page/agent.html?name=${encodeURIComponent(a.name)}&embed=1"></iframe></div>`;
      g.append(L);
      const box = L.querySelector('.aglogbox'), hk = 'monitor.logHeight';
      const h = +store.get(hk, 0); if (h >= 200) box.style.height = h + 'px';
      new ResizeObserver(() => { if (box.offsetHeight >= 200) store.set(hk, String(box.offsetHeight)); }).observe(box);
    }
    const d = g.querySelector('.agfold'), k = 'monitor.agfold.' + a.name;
    d.open = store.get(k, '0') === '1';
    d.ontoggle = () => { store.set(k, d.open ? '1' : '0'); if (d.open && last) keepScroll(() => drawSections(last.sections || [])); };
  }
  const c = g.firstChild, html = agentCard(a);
  if (c._html !== html) { c._html = html; c.innerHTML = html; }
  return g;
}

function drawAgents(){
  const box = document.getElementById('agents-box');
  if (!box || !agentsData) return;
  const A = agentsData;
  // the main page shows the running agents, the Finished page the ones that ended in the last 24 h
  if (VIEW === 'section' && !GROUP) return;
  const list = GROUP ? agentsOf('group') : VIEW === 'main' ? A.running : A.recent;
  const extraHtml = (list.length ? '' : `<p class="empty">${GROUP ? `No headless agent <code>${esc(GROUP)}</code> running or finished in the last 24 h. <a href="/">The whole monitor</a>` : VIEW === 'main' ? 'No headless agent is running.' : 'No headless agent finished in the last 24 h.'}</p>`);
  // Keyed update: a group is moved only when it is out of place, never detached and re-added as a matter of
  // course, since a detached iframe reloads (2026-12-02: the embedded log reset its filter and scroll every 15 s)
  const want = [...list.map(agentGroup)];
  let extra = box.querySelector(':scope > .agextra');
  if (!extra) { extra = document.createElement('div'); extra.className = 'agextra'; }
  if (extra._html !== extraHtml) { extra._html = extraHtml; extra.innerHTML = extraHtml; }
  want.push(extra);
  for (const c of [...box.children]) if (!want.includes(c)) c.remove();
  want.forEach((el, i) => { if (box.children[i] !== el) box.insertBefore(el, box.children[i] || null); });
  if (VIEW === 'main') drawQueue(A.queue);
  // a group that left took its section cards with it; a new one is still empty: place them again
  if (last && typeof drawSections === 'function') drawSections(last.sections || []);
  if (typeof drawNeeds === 'function') drawNeeds();
  if (typeof drawFinishedLinks === 'function') drawFinishedLinks();
  if (GROUP) return;
  // the link to the finished ones sits in this line at the top of the card (2026-12-03, dbenbenn: at the bottom
  // it was too hard to find)
  const sub = (VIEW === 'main' ? `${A.running.length} running · ` + (A.recent.length ? `<a href="/page/done.html#t-agents">${A.recent.length} finished in the last 24 h →</a> · ` : '')
      : `${A.recent.length} finished in the last 24 h · `) + `${A.hidden ? A.hidden + ' older hidden · ' : ''}cost is list price (estimate until the run ends)`;
  const se = document.getElementById('agents-sub'); if (se.innerHTML !== sub) se.innerHTML = sub;
}

// one queue group as a list row (also the Needs-you card's)
const queueLi = r => `<li><b>${esc(r.label)}</b> <small>${esc(r.module)}</small>` +
    (r.why ? ` · ${esc(r.why)}` : '') + (r.held_by ? ` · held by overlap with ${esc(r.held_by)}` : '') +
    (r.last_batch ? ` · last batch <a href="/page/agent.html?name=${encodeURIComponent(r.last_batch)}">${esc(r.last_batch)}</a>` : '') +
    (r.goals && r.goals.length ? ` · ${r.goals.length} goal${r.goals.length > 1 ? 's' : ''} open` : '') +
    (r.resume ? `<br><small>notes: ${esc(r.resume)}</small>` : '') + '</li>';

// "Proof queue: 1 running; nothing left to start · 2,102 of 3,022 goals proved" (2026-12-22, dbenbenn: the queue's own
// card mostly repeated the tiles, with the reason nothing starts buried in its note)
function queueLine(Q){
  const c = Q.counts, open = [...(Q.waiting || []), ...(Q.retry_waiting || [])], free = open.filter(r => !r.held_by);
  const next = Q.stop ? '<b>STOP is set</b>, so it starts nothing new'
    : !open.length ? 'nothing left to start'
    : !free.length ? `${open.length === 1 ? 'the one waiting group is' : `all ${open.length} waiting groups are`} on hold`
    : Q.backoff_until ? `paused after failures until ${esc(fmtAt(Q.backoff_until))}`
    : (Q.gate || []).length ? `not starting more: ${esc(Q.gate.join('; '))}` : 'ready to start the next';
  const quota = (Q.quota_waiting || []).length ? `; ${Q.quota_waiting.length} waiting for quota` : '';
  const g = Q.goals ? ` · ${Q.goals[0].toLocaleString()} of ${Q.goals[1].toLocaleString()} goals proved` : '';
  return `<a href="${secHref('oai-queue')}" title="The service that starts a headless agent on each group of Open prove2.me statements">Proof queue</a>: ${c.running} running${quota}; ${next}${g}`;
}

// the proof queue's overview.json: what waits to be picked up and what the queue will not retry by itself
function drawQueue(Q){
  const el = document.getElementById('queue-ov');
  if (!el) return;
  if (!Q || !Q.counts) { el.hidden = true; return; }
  el.hidden = false;
  const c = Q.counts, slots = Q.retry_slots || [0, 0];
  const tile = (n, lab, title, warn) => `<div class="tile${warn ? ' warn' : ''}" title="${esc(title)}"><div class="num">${n}</div><div class="lab">${esc(lab)}</div></div>`;
  const li = queueLi;
  const opened = new Set([...el.querySelectorAll('details[open]')].map(d => d.dataset.k));
  const list = (rows, t) => rows && rows.length ? `<details data-k="${esc(t)}"${opened.has(t) ? ' open' : ''}><summary>${esc(t)} (${rows.length})</summary><ul>${rows.map(li).join('')}</ul></details>` : '';
  el.innerHTML =
    tile(c.waiting, 'new groups waiting', 'Open target groups not yet tried, in queue order') +
    tile(c.retry_waiting, `retries waiting · ${slots[0]}/${slots[1]} retry slots busy`, `Attempted groups with notes and a retry left (${Q.retry_attempts} allowed); they launch on the retry model once nothing new waits and a retry slot is free`) +
    tile(c.running, 'batches running', (Q.running || []).map(b => b.name).join(', ')) +
    `<a class="tilelink" href="#t-needs">${tile(c.needs_person, 'need a person', 'Attempted, still Open, and the queue will not retry them by itself: retry spent, no notes, or on no_retry. Listed under Needs you', c.needs_person > 0)}</a>` +
    tile(c.proved, 'groups proved', 'Target groups whose goals are all Proved') +
    (c.parked ? tile(c.parked, 'parked after first pass', 'Attempted, still Open, under park_failed: a cheap first-pass campaign whose failures wait for you to pick which get a retry (queue.py retry M --more 1)') : '') +
    (c.idle_waiting ? tile(c.idle_waiting, `idle fill waiting · ${(Q.idle_slots || [0, 0])[0]}/${(Q.idle_slots || [0, 0])[1]} slots`, 'Low-priority background retries (config idle_only): each launches only when the box is quiet and runs its Lean at low priority, yielding to real work') : '') +
    list(Q.retry_waiting, 'Retries waiting') + list(Q.waiting, 'New groups waiting') +
    list(Q.waiting_work, 'Waiting on our other work') + list(Q.idle_waiting, 'Idle fill waiting') + list(Q.parked, 'Parked after first pass') +
    `<p class="hint" style="grid-column:1/-1;margin:0">${queueLine(Q)} · as of ${esc(fmtAt(Q.updated))}</p>`;
}

async function loadAgents(){
  const first = !agentsData;
  try { agentsData = await (await fetch('/agents.json?' + Date.now())).json(); } catch (e) { return; }
  keepScroll(() => {
    drawAgents();   // also places the section cards (main.js drawSections), which name their agent (carveView)
  });
}

// ---- quota ----
const quotaCharts = {};
function quotaChart(id, col, spanSecs, title, small){   // small: the glance tile (no legend, shorter)
  const q = last && last.quota ? last.quota.series : [];
  const el = document.getElementById(id);
  if (quotaCharts[id]) { quotaCharts[id].destroy(); delete quotaCharts[id]; }
  // a window the records stopped reporting (the 5-hour one since 2026-10-31) is null: no line, no stale value
  const now = last.updated, rows = q.filter(r => r[0] >= now - spanSecs && r[col] != null);
  if (!rows.length) {
    const seen = q.filter(r => r[col] != null), at = seen.length ? seen[seen.length-1][0] : null;
    el.innerHTML = at ? `<p class="empty">Not reported since ${esc(fmtAt(at))}.</p>`
                      : '<p class="empty">No quota data yet: the sampler polls the subscription usage endpoint, else reads the agents\' rate-limit records.</p>';
    return;
  }
  el.innerHTML = '';
  const newest = rows[rows.length-1], resetCol = col + 1;
  const resets = [...new Set(q.map(r => r[resetCol]))].filter(t => t != null && t > now - spanSecs);
  const next = newest[resetCol];
  // the pace line: even use over each window, 0% as it opens to 100% at its reset
  const win = col === 1 ? 5 * 3600 : 7 * 86400, allResets = [...new Set(q.map(r => r[resetCol]))].filter(t => t != null).sort((a, b) => a - b);
  const pace = t => { const r = allResets.find(x => x >= t); return r == null || t < r - win ? null : (t - (r - win)) / win * 100; };
  const xmax = Math.max(now, next), xmin = xmax - spanSecs;
  const xs = rows.map(r => r[0]), ys = rows.map(r => r[col]);
  // carry the latest value to now, or end on a gap (legend "—") once the window stopped being reported
  if (xs[xs.length-1] < now) { xs.push(now); ys.push(q[q.length-1][col] != null ? ys[ys.length-1] : null); }
  const opts = {
    width: Math.max(small ? 180 : 260, el.clientWidth), height: small ? 128 : 190,   // 128: the other glance charts
    tzDate: ts => uPlot.tzDate(new Date(ts*1e3), TZ),
    padding: small ? [6, 8, 0, 0] : undefined,
    // the glance tile shares the glance charts' cursor (synced by time) and reads it in its key line, as they do
    cursor: small ? {y: false, sync: {key: 'glance'}, drag: {x: false, y: false, setScale: false}, points: {size: 5}} : {y: false, points: {size: 6}},
    select: small ? {show: false} : undefined,
    legend: small ? {show: false} : {live: true},
    scales: {x: {time: true, range: () => [xmin, xmax]}, y: {range: [0, 100]}},
    axes: [{stroke: css('--text-muted'), grid: {stroke: css('--grid'), width: 1}, ticks: {stroke: css('--grid')}, font: '11px system-ui', values: xTicks, space: 60},
           {stroke: css('--text-muted'), grid: {stroke: css('--grid'), width: 1}, ticks: {show: false}, font: '11px system-ui', size: small ? 36 : 46, space: small ? 24 : 30, values: (u, v) => v.map(x => x + '%')}],
    series: [{value: (u, v, si, idx) => idx == null ? 'latest' : fmtAt(v)},
             {label: title, stroke: css('--series-1'), fill: css('--series-1') + '22', width: 2, paths: uPlot.paths.stepped({align: 1}),
              // not hovering: the latest sample, as the other charts show
              value: (u, v, si, idx) => { const r = idx == null ? u.data[1][lastIdx(u)] : v; return r == null ? '—' : r.toFixed(1) + '%'; }}],
    hooks: {setCursor: small ? [u => quotaKey(id, u, xs, ys, pace)] : [], draw: [u => {         // the pace line, then reset markers: solid for past resets, dashed for the coming one
      const c = u.ctx; c.save();
      c.beginPath(); c.rect(u.bbox.left, u.bbox.top, u.bbox.width, u.bbox.height); c.clip();
      c.lineWidth = 1.5 * devicePixelRatio; c.strokeStyle = css('--series-2'); c.setLineDash([5 * devicePixelRatio, 4 * devicePixelRatio]);
      for (const r of allResets) { if (r <= xmin || r - win >= xmax) continue;
        c.beginPath(); c.moveTo(u.valToPos(r - win, 'x', true), u.valToPos(0, 'y', true)); c.lineTo(u.valToPos(r, 'x', true), u.valToPos(100, 'y', true)); c.stroke(); }
      c.setLineDash([]); c.lineWidth = 1; c.strokeStyle = css('--text-muted'); c.fillStyle = css('--text-muted'); c.font = '11px system-ui';
      for (const t of resets) { const x = Math.round(u.valToPos(t, 'x', true)); if (x < u.bbox.left || x > u.bbox.left + u.bbox.width) continue;
        c.setLineDash(t === next ? [4, 4] : []); c.beginPath(); c.moveTo(x, u.bbox.top); c.lineTo(x, u.bbox.top + u.bbox.height); c.stroke();
        c.setLineDash([]); c.textAlign = x > u.bbox.left + u.bbox.width - 60 ? 'right' : 'left'; c.fillText('reset', x + (c.textAlign === 'left' ? 4 : -4), u.bbox.top + 12); }
      c.restore(); }]},
  };
  quotaCharts[id] = new uPlot(opts, [xs, ys], el);
  if (small) quotaKey(id, quotaCharts[id], xs, ys, pace);
}

// the glance quota tile's key: the time under the cursor and the step value in force then (the latest when not hovering)
function quotaKey(id, u, xs, ys, pace){
  const k = document.getElementById(id.replace(/^gc-/, 'gk-'));
  if (!k) return;
  const left = u.cursor.left, t = left == null || left < 0 ? null : u.posToVal(left, 'x');
  let j = xs.length - 1;
  if (t != null) { while (j > 0 && xs[j] > t) j--; if (xs[j] > t) j = -1; }
  const v = j >= 0 && !(t > xs[xs.length - 1]) ? ys[j] : null;   // right of now (up to the next reset) has no value yet
  const pv = pace ? pace(t == null ? xs[xs.length - 1] : t) : null;   // the pace runs on to the next reset
  k.innerHTML = `<span class="gkt">${t == null ? 'latest' : esc(fmtAt(t))}</span>` +
    `<span><i style="background:var(--series-1)"></i>7-day <b class="vn">${v == null ? '—' : v.toFixed(1) + '%'}</b></span>` +
    `<span title="Even use over the window: 0% as it opens, 100% at the reset"><i class="dash" style="color:var(--series-2)"></i>pace <b class="vn">${pv == null ? '—' : pv.toFixed(1) + '%'}</b></span>`;
}

function drawQuota(){
  if (!last || !document.getElementById('c-q7')) return;
  const q = last.quota ? last.quota.series : [], n = q.length ? q[q.length-1] : null;
  const sub = document.getElementById('quota-sub');
  if (!n) { sub.textContent = 'No data yet.'; }
  else {
    const since = col => { const s = q.filter(r => r[col] != null); return s.length ? ` since ${fmtAt(s[s.length-1][0])}` : ''; };
    const win = (name, p, r, col) => p == null ? `${name} not reported${since(col)}` : `${name} ${p.toFixed(0)}% used, resets ${fmtAt(r)}`;
    const qq = last.quota, src = qq.source === 'api'
      ? `from the subscription usage endpoint, polled every 5 min (last poll ${ago(Math.round(last.updated - qq.api_t))})`
      : `newest record across the agents' transcripts (last sample ${ago(Math.round(last.updated - n[0]))})`
        + (qq.api_error ? ` · usage endpoint failing: ${qq.api_error}` : '');
    sub.textContent = `${win('7-day window', n[3], n[4], 3)} · ${src}`;
  }
  quotaChart('c-q7', 3, 7*86400, '7-day window');
}

loadAgents(); setInterval(loadAgents, 15000);
