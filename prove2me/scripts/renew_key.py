#!/usr/bin/env python3
"""Renew the prove2.me API key before it expires (p2mlib.api.renew_key); run daily by a user timer.

usage: renew_key.py [--min-days N] [--force] [--check] [--rollback] [--monitor]

Each run first checks prove2.me still accepts the key in the workspace's credentials.json. If it is
rejected (401/403: invalidated, even before its expiry), it rolls back to the newest stored key that
still works (credentials.json.history, then credentials.json.prev). Then it mints a new 30-day key with
POST /agent/api-key when the key has fewer than N days left (default 20), checks the new key works, and
swaps it in (old file kept as credentials.json.prev; every installed key is kept in
credentials.json.history until it expires).

--check only prints the expiry. --rollback returns to the newest stored key that works now, even if
the current key is accepted (to undo a renewal by hand). Never prints a key. Exit 1 on failure: a
working key is left in place if there is one, and the oai-queue card alerts 3 days before expiry or
on a 401. --monitor (the timer's mode) also shows a failure as a `p2m-key` section on the monitoring
page, removed on success.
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
    if '--rollback' in argv:
        try:
            r = api.rollback_key(reason='by hand')
        except Exception as e:  # noqa: BLE001
            print('ROLLBACK FAILED: %s' % e)
            return 1
        print('rolled back: API key now expires %s (stored key #%d tried)' % (utc(r['expires_at']), r['tried']))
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
    if r.get('rolled_back'):
        print('ROLLED BACK: prove2.me rejected the current key; restored a stored key that works')
    if r['renewed']:
        print('renewed: API key now expires %s (was %s)' % (utc(r['expires_at']), utc(r['previous_expires_at'])))
    else:
        print('not due: API key expires %s (renews under %g days left)' % (utc(r['expires_at']), min_days))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
