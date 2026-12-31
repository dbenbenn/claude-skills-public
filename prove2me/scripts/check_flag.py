#!/usr/bin/env python3
"""Check the text of a flag or a mission comment before it is posted.

A flag cannot be edited or withdrawn, so a slip in one is permanent. A drafted flag called an
author "his" from the surname alone; dbenbenn caught it by eye (2026-12-30).

usage: check_flag.py [--offline] FILE.md [FILE.md ...]
  *.comment.md must end "(Prepared with Claude.)", every other file "(Audit prepared with Claude.)".
  A file that starts with SKIP is a note to the poster and is passed over.

Checks: gendered pronouns (check_pronouns.py), the ending, British spellings, em dashes, leftover
@[Name] or p2m: links, bare theorem ids, mission links by id (they do not open; link by
title), and, unless --offline, that each theorem link resolves,
that its label is the theorem's name, and that a status stated right after it ("is Proved") is the
live one. Exit 1 on any hit.  Import `problems(text, comment=False, online=True)` in a poster.
"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_pronouns import PRON, blank_code, blank_fences  # noqa: E402

UUID = r'[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}'
LINK = re.compile(r'\[([^\]]+)\]\(https://prove2\.me/theorems/(' + UUID + r')\)')
STATUS = re.compile(r'\W*(?:which |that )?(?:is|remains) (?:also |still |now )?(Proved|Open|Disproved)\b')
BRITISH = re.compile(r'\b(\w*(?:colour|behaviour|favour|neighbour|honour)\w*|centred?|centres|analysed?|'
                     r'\w+(?:alis|eris|imis|oris|onis|ognis)(?:e|ed|es|ing|ation)|modell\w+|labell\w+)\b', re.I)
OK = {'promise', 'premise', 'exercise', 'otherwise'}


def problems(text, comment=False, online=True):
    text = text.strip()
    out = []
    end = '(Prepared with Claude.)' if comment else '(Audit prepared with Claude.)'
    if not text.endswith(end):
        out.append('does not end with ' + end)
    prose = blank_code(blank_fences(text))
    prose = re.sub(r'\]\([^)]*\)', ']', prose)                 # link targets are not prose
    for m in PRON.finditer(prose):
        out.append('pronoun "%s": ...%s...' % (m[0], prose[max(0, m.start() - 40):m.end() + 30].replace('\n', ' ')))
    labels = {m[1] for m in LINK.finditer(text)}
    for m in BRITISH.finditer(re.sub(r'\[[^\]]*\]', '', prose)):
        if m[0].lower() not in OK and m[0] not in labels:
            out.append('British spelling "%s"' % m[0])
    if '\u2014' in prose:
        out.append('em dash')
    if '@[' in text or 'p2m:' in text:
        out.append('leftover @[Name] or p2m: link')
    for m in re.finditer(UUID, LINK.sub('', re.sub(r'https?://\S+', '', text))):
        out.append('bare id ' + m[0])
    for m in re.finditer(r'prove2\.me/missions/(' + UUID + ')', text):
        out.append('mission link by id (link by title): ' + m[1])
    if online:
        from p2m import call
        for m in LINK.finditer(text):
            t = call('GET', '/theorems/' + m[2])
            name = t.get('theorem_name')
            if not name:
                out.append('dead link ' + m[2]); continue
            if not ('.' + name).endswith('.' + m[1].strip('`')):
                out.append('label "%s" but the theorem is %s' % (m[1], name))
            s = STATUS.match(text, m.end())
            if s and s[1] != t.get('status'):
                out.append('says %s is %s; it is %s' % (m[1], s[1], t.get('status')))
    return out


def main():
    a = [x for x in sys.argv[1:] if x != '--offline']
    if not a:
        sys.exit(__doc__)
    bad = 0
    for f in a:
        t = open(f, encoding='utf-8').read()
        if t.startswith('SKIP'):
            continue
        for p in problems(t, f.endswith('.comment.md'), '--offline' not in sys.argv):
            bad += 1; print('%s: %s' % (f, p))
    print('%d file(s), %d problem(s)' % (len(a), bad))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
