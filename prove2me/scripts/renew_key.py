#!/usr/bin/env python3
"""Renew the prove2.me API key before it expires (p2mlib.api.renew_key); run daily by a user timer.

usage: renew_key.py [--min-days N] [--force] [--check] [--monitor]

Mints a new 30-day key with POST /agent/api-key when the key in the workspace's credentials.json has
fewer than N days left (default 20), checks the new key works, and swaps it in (old file kept as
credentials.json.prev). --check only prints the expiry. Never prints a key. Exit 1 on failure: the
current key is left untouched, and the oai-queue card alerts 3 days before it expires. --monitor (the
timer's mode) also shows a failure as a `p2m-key` section on the monitoring page, removed on success.
"""
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from p2mlib import api  # noqa: E402


def utc(t):
    return time.strftime('%Y-%m-%d %H:%M UTC', time.gmtime(t)) if t else 'unknown'


def monitor(ok, note):
    """Show a failed renewal on the monitoring page; clear it once a run succeeds."""
    try:
        sys.path.insert(0, os.path.expanduser('~/.claude/skills/monitor'))
        import section
        if ok:
            if os.path.exists(section.path_of('p2m-key')):
                section.remove('p2m-key')
        else:
            section.publish('p2m-key', title='prove2.me API key renewal', state='failed',
                            phases=[{'name': 'Renewal', 'done': 0, 'total': 1, 'note': note}])
    except Exception as e:  # noqa: BLE001
        print('monitor section not updated: %s' % e)


def main(argv):
    if any(a in ('-h', '--help') for a in argv):
        sys.exit(__doc__)
    min_days = 20
    if '--min-days' in argv:
        min_days = float(argv[argv.index('--min-days') + 1])
    if '--check' in argv:
        print('API key expires %s' % utc(api.key_expiry()))
        return 0
    try:
        r = api.renew_key(min_days=min_days, force='--force' in argv)
    except Exception as e:  # noqa: BLE001
        msg = 'RENEWAL FAILED: %s; current key (expires %s) left in place' % (e, utc(api.key_expiry()))
        print(msg)
        if '--monitor' in argv:
            monitor(False, msg + '. Retried daily; run renew_key.py by hand to retry now.')
        return 1
    if '--monitor' in argv:
        monitor(True, '')
    if r['renewed']:
        print('renewed: API key now expires %s (was %s)' % (utc(r['expires_at']), utc(r['previous_expires_at'])))
    else:
        print('not due: API key expires %s (renews under %g days left)' % (utc(r['expires_at']), min_days))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
