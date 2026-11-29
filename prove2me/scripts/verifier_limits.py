#!/usr/bin/env python3
"""The carver's limits as learned from verifier outcomes (p2mlib/verifierlimits.py).

Usage:
  verifier_limits.py show [--bands]          each learned limit beside its default, and why
  verifier_limits.py backfill DIR... [--dry] add a finished carve's outcomes (publish/PROGRESS.log + times.json)
  verifier_limits.py record ITEM OUTCOME [--secs S] [--rss MIB] [--carve NAME]
                                             log one verdict of a solution submitted by hand (ITEM 'piece:NAME' for
                                             a proof; OUTCOME ok, own_timeout, memory, cold or dep_oom), e.g. a
                                             PROBE from prune_solution.py --check

The log is shared by every carve on the machine: P2M_VERIFIER_LOG, default
~/.local/state/p2m/verifier-outcomes.jsonl. splitrun appends to it as results come in; backfill is for carves
that ran before 2026-11-29 or without a times.json the publisher could find.
"""
import argparse
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from p2mlib import verifierlimits as VL  # noqa: E402


def defaults():
    from p2mlib import carvepipeline as CP
    return {'piece_rss': CP.PIECE_RSS_LIMIT, 'piece_secs': CP.PIECE_CAP, 'closure_secs': CP.CLOSURE_LIMIT,
            'closure_bytes': CP.IMPORT_LIMIT}


def show(args):
    rows = VL.load()
    c = collections.Counter(r.get('outcome') for r in rows)
    print('%s: %d outcomes (%s)' % (VL.log_path(), len(rows), ', '.join('%s %d' % x for x in sorted(c.items()))))
    for name, d in defaults().items():
        L = VL.learned(name, d)
        print(L.describe())
        if args.bands:
            for lo, hi, n, f, share in L.bands:
                print('    %12s - %-12s %4d tries, %3d failed (weighted %2.0f%%)' % (
                    VL.fmt(name, lo), VL.fmt(name, hi), n, f, 100 * share))


def backfill(args):
    for d in args.dirs:
        rows = VL.backfill(d, args.carve, dry=args.dry)
        c = collections.Counter(r['outcome'] for r in rows)
        print('%s: %s %d outcome(s) (%s)' % (d, 'would add' if args.dry else 'added', len(rows),
                                            ', '.join('%s %d' % x for x in sorted(c.items()))))


def record(args):
    if ':' not in args.item:
        sys.exit('ITEM is kind:name, e.g. piece:MySolution')
    m = {k: v for k, v in (('secs', args.secs), ('rss_mib', args.rss)) if v}
    VL.record(args.carve, args.item, args.outcome, m)
    print('logged %s %s %s' % (args.item, args.outcome, m))


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest='cmd', required=True)
    s = sub.add_parser('show')
    s.add_argument('--bands', action='store_true')
    s.set_defaults(fn=show)
    b = sub.add_parser('backfill')
    b.add_argument('dirs', nargs='+')
    b.add_argument('--carve', help='carve name in the log (default: the directory name)')
    b.add_argument('--dry', action='store_true')
    b.set_defaults(fn=backfill)
    r = sub.add_parser('record')
    r.add_argument('item')
    r.add_argument('outcome', choices=VL.OUTCOMES)
    r.add_argument('--secs', type=float, help='local CPU seconds (prune_solution.py --check)')
    r.add_argument('--rss', type=float, help='local peak MiB')
    r.add_argument('--carve', default='by-hand', help='name in the log (default by-hand)')
    r.set_defaults(fn=record)
    args = ap.parse_args(argv)
    args.fn(args)


if __name__ == '__main__':
    main()
