"""Time a slow compile once more on a reserved core (2026-12-30, dbenbenn).

CPU seconds on a busy machine are inflated: on bosgame one file read 85 to 131 s, and most of that is the L3 cache other
work takes. `timing-core` (claude-private/tools/timing-core) runs one command with a core and half of an L3 to itself;
there six files repeated within 0.2-5.4%. carve_measure asks it about each fresh reading over `over` seconds, where a
limit may be missed because of the machine's load only. Load never makes a file faster, so a reading under the limits stands.

Config: $P2M_TIMING_CORE, default ~/.config/p2m/timing-core.json; no file, no second timing:
  {"command": "/path/to/timing-core",
   "scale": 1.2,      what the core's seconds are multiplied by
   "over": 80,        first readings over this are timed again (carvepipeline.BUNDLE_OWN_LIMIT, the lowest limit)
   "wait": 900}       seconds to wait for the core, which takes one job at a time; then the first reading stands

**Why a scale.** The limits (BUNDLE_OWN_LIMIT, piece_secs in verifierlimits) were learned from readings on the shared
machine, and the core reads lower. Six q685 files took 1.11 to 1.42 times (median 1.19) as long at a load of 11-14 as
on the core, and more at a higher load; unscaled, a file the verifier times out on could pass. The verifier's outcome log
keeps the core's own seconds too (`secs_core`), from which the limits can later be learned directly.

Every second timing is one line of ~/.local/state/p2m/timing-core.jsonl (with the seconds it waited for the core).
"""
import json
import os
import subprocess
import sys
import time


def config():
    p = os.environ.get('P2M_TIMING_CORE', os.path.expanduser('~/.config/p2m/timing-core.json'))
    if not os.path.exists(p):
        return None
    try:
        with open(p) as f:
            c = {**{'scale': 1.2, 'over': 80, 'wait': 900}, **json.load(f)}
        return {'command': os.path.expanduser(c['command']), 'scale': float(c['scale']), 'over': float(c['over']),
                'wait': int(c['wait'])}
    except (OSError, ValueError, KeyError, TypeError) as e:
        print('timingcore: %s is ignored: %r' % (p, e), file=sys.stderr, flush=True)
        return None


def log_path():
    return os.environ.get('P2M_TIMING_CORE_LOG') or os.path.expanduser('~/.local/state/p2m/timing-core.jsonl')


def seconds(cfg, args, cwd, env, item='', first=None):
    """CPU seconds of `args` on the reserved core, or None (busy, failed, not there): the first reading then stands."""
    t0, res, why = time.time(), None, None
    try:
        p = subprocess.run([cfg['command'], '--json', '--wait', str(cfg['wait']), '--', *args], cwd=cwd, env=env,
                           stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if p.returncode == 0:
            res = json.loads(p.stderr.strip().split('\n')[-1])
            float(res['cpu_seconds'])
        else:
            said = [x for x in (p.stdout + p.stderr).split('\n') if 'error' in x] or p.stderr.strip().split('\n')
            why = 'exit %d: %s' % (p.returncode, said[0][-300:])
    except (OSError, ValueError, KeyError, TypeError) as e:
        res, why = None, repr(e)
    row = {'t': int(t0), 'item': item, 'first': first}
    if res:
        row.update(core=res['cpu_seconds'], instructions=res.get('instructions'),
                   waited=round(time.time() - t0 - res.get('wall_seconds', 0), 1))
    else:
        row.update(error=why)
        print('  %s: not timed on the reserved core (%s)' % (item, why), flush=True)
    try:
        os.makedirs(os.path.dirname(log_path()), exist_ok=True)
        with open(log_path(), 'a') as f:
            f.write(json.dumps(row) + '\n')
    except OSError:
        pass
    return res and res['cpu_seconds']
