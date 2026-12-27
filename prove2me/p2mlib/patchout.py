"""Post-carve patches (config `patches`) added after `gen`: applied to the files `gen` wrote, without the graph.

A generated file is the carver's text with the patches applied in order, then a few text steps. Rows added to
the patches file therefore need no new text from the carver. q900 (2026-12-26): 16,000 files took 65 minutes to
generate, 20 of them to load the graph, and proofs that fail in `measure` come with patches a few at a time."""
import os
import re

from . import letchains as LC
from .leantext import guard_message, guard_problems, strip, wrap_long_lines

SIZE_CAP = 1 << 20


class NeedGen(Exception):
    """The change is not of the simple kind: `carve.py gen` has to write the files."""


def added_rows(old, new):
    """The rows of `new` that are not among `old` (each applied after those, wherever it stands); NeedGen when a row
    already applied was changed, removed or moved."""
    key = lambda pt: (pt['literal_old'], pt['literal_new'])
    left, rows = [key(p) for p in old], []
    for pt in new:
        if left and key(pt) == left[0]:
            left.pop(0)
        else:
            rows.append(pt)
    if left:
        raise NeedGen('a patch already applied was changed, moved or removed: %r' % left[0][0][:100])
    return rows


def apply_rows(out, rows, frozen=()):
    """Apply `rows` to the files of out/lib and out/solutions except those named in `frozen` (published text).
    Returns ({path: number of rows applied}, [literal_old that matched no file], [literal_old that matched frozen
    files only]). Writes nothing when it raises."""
    hits, seen, frozen_only, texts = {}, set(), set(), {}
    for sub in ('lib', 'solutions'):
        d = os.path.join(out, sub)
        for f in sorted(os.listdir(d)) if os.path.isdir(d) else ():
            if not f.endswith('.lean'):
                continue
            path = os.path.join(d, f)
            with open(path, encoding='utf-8') as fh:
                txt = was = fh.read()
            for pt in rows:
                old, new = pt['literal_old'], pt['literal_new']
                if old not in txt:
                    continue
                if f in frozen:
                    frozen_only.add(old)
                    continue
                if f.startswith('Def_') and re.search(r'\binstance\b', old + '\n' + new):
                    # a later file emits the local instances a bundle's text lacks (carve.absent_instances)
                    raise NeedGen('a patch of bundle %s touches an instance' % f)
                txt = txt.replace(old, new)
                seen.add(old)
                hits[path] = hits.get(path, 0) + 1
            if txt == was:
                continue
            if f.startswith('Sol_'):
                txt = LC.flatten(txt)
            if f.startswith(('Sol_', 'Thm_')):
                txt = LC.flatten_conclusions(txt)
            txt = wrap_long_lines(txt)[0]
            if len(txt.encode('utf-8')) > SIZE_CAP and not f.startswith('Def_'):
                txt = strip(txt)
            if len(txt.encode('utf-8')) > SIZE_CAP:
                raise NeedGen('%s is over 1 MiB with the patches' % f)
            if not f.startswith('Thm_') and re.search(r'\bsorry\b', strip(txt)):
                raise NeedGen('%s contains sorry with the patches' % f)
            bad = guard_problems(txt)
            if bad:
                raise NeedGen('%s: the soundness guard would refuse %s' % (f, guard_message(bad)))
            texts[path] = txt
    for path, txt in texts.items():
        with open(path + '.new', 'w', encoding='utf-8') as fh:
            fh.write(txt)
        os.replace(path + '.new', path)
    order = [pt['literal_old'] for pt in rows]
    return (hits, [o for o in order if o not in seen | frozen_only],
            [o for o in order if o in frozen_only and o not in seen])
