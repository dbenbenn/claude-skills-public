#!/usr/bin/env python3
"""Wrap the over-long lines of a carve's unpublished items, check them with carve_measure, and say what to resend.

usage: wrap_carve_lines.py CARVE_DIR [RUN.json] [--go] [--only ITEM,...]

prove2.me's token scanner slows with line length: a line far over leantext.LONG_LINE (20,000 characters)
times out ("Token scanner timed out after 10s") on every try (split_run refuses lines over
leantext.SCANNER_LINE_LIMIT, 65,000, since 2026-12-16), and the publisher took that for load and
retried without end (q841, 2026-12-16: proofs with 161k-542k-character lines, up to 25 tries each).
`carve.py gen` wraps long lines itself (leantext.wrap_long_lines; inside a `by` since 2026-12-15), and
split_run blocks an item that still has one. This is for what is left: a carve generated on an older
snapshot, or an item a person fixed by hand.

Without --go it lists every item not yet live (RUN.json defaults to publish/run_stream.json, else
publish/run.json) whose file has a line over the limit, and whether wrap_long_lines breaks it all.
With --go, for each item it can wrap: the old files go to CARVE_DIR/stale/longlines-<time>/, the
publish copy and the carve's own copy (config.json "out") get the wrapped text, and
carve_measure.py --only ITEMS --force compiles them in the verifier's form, with the carve's snapshot
(pipeline_state.json "snapshot") when it has one. An item that fails gets its old files back. It never
touches the platform or a running publisher: a running one sends a retried item's new file by itself;
an item it stopped (give_up, stop, ...) needs `split_run.py RUN.json --go --reset ITEM`, which this
prints."""
import json
import os
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from p2mlib import splitrun as R  # noqa: E402
from p2mlib.leantext import LONG_LINE, SCANNER_LINE_LIMIT, longest_line, wrap_long_lines  # noqa: E402


def load_run(path):
    cfg = json.load(open(path, encoding='utf-8'))
    base = os.path.dirname(os.path.dirname(os.path.abspath(path)))
    for k in ('plan', 'out', 'prose', 'explanations', 'state', 'log', 'release'):
        if cfg.get(k):
            cfg[k] = os.path.join(base, os.path.expanduser(cfg[k]))
    return cfg


def candidates(carve, run_json, only=None):
    """[{item, state, files: [paths, publish copy first], longest: (line, length), wrapped, left}] for every
    item not live whose file has a line over LONG_LINE."""
    cfg = load_run(run_json)
    r = R.Runner(cfg, None)
    try:
        gen_out = json.load(open(os.path.join(carve, 'config.json'))).get('out')
    except (OSError, ValueError):
        gen_out = None
    out = []
    for x in r.items:
        st = r.state.get(x, {}).get('state', 'todo')
        if st == 'live' or (only and x not in only):
            continue
        f = r.info(x)['file']
        if not os.path.exists(f):
            continue
        text = open(f, encoding='utf-8').read()
        ll = longest_line(text)
        if not ll:
            continue
        files = [f]
        if gen_out:
            g = os.path.join(os.path.expanduser(gen_out), os.path.relpath(f, cfg['out']))
            if os.path.realpath(g) != os.path.realpath(f) and os.path.exists(g) \
                    and open(g, encoding='utf-8').read() == text:
                files.append(g)
        wrapped, left = wrap_long_lines(text)
        out.append({'item': x, 'state': st, 'files': files, 'longest': ll, 'wrapped': wrapped, 'left': left,
                    'changed': wrapped != text, 'after': max(len(l) for l in wrapped.split('\n'))})
    return out


def measure_cmd(carve, items):
    snap = (json.load(open(os.path.join(carve, 'pipeline_state.json'))).get('snapshot') or {}).get('path') \
        if os.path.exists(os.path.join(carve, 'pipeline_state.json')) else None
    script = os.path.join(snap, 'prove2me', 'scripts', 'carve_measure.py') if snap else None
    if not script or not os.path.exists(script):
        script = os.path.join(HERE, 'carve_measure.py')
    return [sys.executable, script, os.path.join(carve, 'config.json'), '--only', ','.join(items), '--force',
            '--keep-going']


def measured_ok(carve, items):
    """{item: True/False} from the carve's work/times.json (carve_measure's results)."""
    try:
        work = json.load(open(os.path.join(carve, 'config.json'))).get('work') or os.path.join(carve, 'work')
        t = json.load(open(os.path.join(os.path.expanduser(work), 'times.json')))
    except (OSError, ValueError):
        return {x: False for x in items}
    t = t.get('items', t)
    return {x: bool((t.get(x) or {}).get('ok')) for x in items}


def go(carve, run_json, cands, run=subprocess.run, now=None, log=print):
    todo = [c for c in cands if c['changed']]
    if not todo:
        return {}
    stamp = time.strftime('%Y%m%d-%H%M%S', time.localtime(now))
    backup = os.path.join(carve, 'stale', 'longlines-' + stamp)
    for c in todo:
        c['backup'] = []
        for i, f in enumerate(c['files']):
            dst = os.path.join(backup, 'copy%d' % i, os.path.relpath(f, carve))
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            shutil.copy2(f, dst)
            c['backup'].append(dst)
            open(f, 'w', encoding='utf-8').write(c['wrapped'])
    items = [c['item'] for c in todo]
    logf = os.path.join(carve, 'logs', 'wrap_lines_%s.log' % stamp)
    os.makedirs(os.path.dirname(logf), exist_ok=True)
    log('measuring %d item(s); log %s' % (len(items), logf))
    with open(logf, 'w') as fh:
        run(measure_cmd(carve, items), stdout=fh, stderr=subprocess.STDOUT)
    ok = measured_ok(carve, items)
    for c in todo:
        if not ok[c['item']]:
            for f, b in zip(c['files'], c['backup']):
                shutil.copy2(b, f)
            log('FAILED to compile wrapped, old files restored: %s' % c['item'])
    return ok


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    only = None
    if '--only' in argv:
        i = argv.index('--only')
        only = set(argv[i + 1].split(','))
        del argv[i:i + 2]
    pos = [a for a in argv if not a.startswith('--')]
    if not pos:
        sys.exit(__doc__)
    carve = os.path.abspath(pos[0])
    run_json = pos[1] if len(pos) > 1 else next(
        (p for p in (os.path.join(carve, 'publish', 'run_stream.json'), os.path.join(carve, 'publish', 'run.json'))
         if os.path.exists(p)), None)
    if not run_json:
        sys.exit('no publish/run_stream.json or publish/run.json in %s' % carve)
    cands = candidates(carve, run_json, only)
    if not cands:
        print('no item still to publish has a line over %d characters' % LONG_LINE)
        return {}
    for c in cands:
        print('%s (%s): line %d is %d characters -> %s%s' % (
            c['item'], c['state'], c['longest'][0], c['longest'][1],
            'longest %d after wrapping' % c['after'] if c['changed'] else 'unchanged: the wrapper finds no safe break',
            '' if c['after'] <= SCANNER_LINE_LIMIT else
            '; STILL OVER %d, which split_run will not send: break it by carve patch' % SCANNER_LINE_LIMIT))
    if '--go' not in argv:
        print('DRY RUN: add --go to wrap and measure')
        return {}
    ok = go(carve, run_json, cands)
    stopped = [c['item'] for c in cands if ok.get(c['item']) and c['state'] in R.TERMINAL]
    print('wrapped and compiled: %d; failed: %d' % (sum(ok.values()), sum(1 for v in ok.values() if not v)))
    if stopped:
        print('the publisher stopped these; resend with: split_run.py %s --go %s' % (
            os.path.relpath(run_json, carve), ' '.join('--reset ' + x for x in stopped)))
    print('a running publisher sends the others\' new files on their next try')
    return ok


if __name__ == '__main__':
    main()
