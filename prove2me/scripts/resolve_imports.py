#!/usr/bin/env python3
"""Make a merged solution file self-contained: import what is published, inline what is not.

usage: resolve_imports.py BODY.lean OUT.lean --src DIR [--ns QFS] [--import NAME ...]
                          [--module MOD ...] [--defs-prefix Def_QFS_ | --no-defs] [--max-iter 15]

A development written as a Lean project uses lemmas from its own modules. A prove2.me solution
may import only definition bundles, published theorems and Mathlib, so every lemma the merged
file mentions must be either imported (`import Theorems.Thm_<NS>_<name>`, when that theorem is
published AND Proved: importing an Open theorem turns the submission into a reduction) or copied
in verbatim from its source module. This script does that by compiling in the workspace and
reading the "Unknown identifier" errors, one round at a time, until none are left.

BODY.lean is the merged development WITHOUT import lines (see merge.py; wrap each module in its own
`section ... end` before merging -- module-level `open`s otherwise leak into later modules, which
silently changes which lemma a bare name like `inv_zero` resolves to). The header written here
imports every published bundle `Definitions/<defs-prefix>*.lean` in the workspace (none with --no-defs)
and each --module (prune the unused ones afterwards), and no Mathlib unless a --module names it: pass the development's own Mathlib
imports (`--module Mathlib.Data.Nat.Basic`), or `--module Mathlib` for all of it. Inlined declarations go in their own `namespace <NS> ... end <NS>` block, with the
`open`s INSIDE the namespace so they end with it (the same leak). Then run prune_solution.py
--check and submit_solution.py as usual.

Lessons encoded (both cost a debugging round when this was a one-off script for QFS, 2026-09-26):
the opens leak above; and a declaration extractor that ran its command-line code at import time.
"""
import argparse, glob, json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from p2m import call
from prune_solution import _workspace
sys.path.insert(0, os.path.dirname(HERE))
from p2mlib.importcheck import bundle_published  # noqa: E402

START = re.compile(r'^(theorem|lemma|def|noncomputable|/--|/-!|end\b|namespace|section|@\[|instance|'
                   r'abbrev|structure|open|variable|private|protected)')


def decl_re(name):
    """A line declaring theorem `name`: attributes written on the same line and modifiers allowed
    (`@[simp] theorem s` was not found while this matched only lines starting `theorem`).

    The source here is another Lean project's tree (QFS), whose modules the prove2.me workspace
    cannot elaborate, so LeanInfo is not available: this stays a textual extractor."""
    return re.compile(r'^(?:@\[[^\n]*?\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+'
                      + re.escape(name) + r'(?=\s|$)')


def extract(path, name):
    """The text of declaration `name` in `path`, with the attribute lines and the doc comment
    directly above it (an inlined `@[simp]` lemma that lost its attribute left the simp set)."""
    L = open(path, encoding='utf-8').read().split('\n')
    dre = decl_re(name)
    for i, l in enumerate(L):
        if dre.match(l):
            a = i
            while a > 0 and re.match(r'^@\[[^\n]*\]\s*$', L[a - 1]):
                a -= 1
            if a > 0 and L[a - 1].strip().endswith('-/'):
                j = a - 1
                while not L[j].lstrip().startswith('/--'):
                    j -= 1
                a = j
            b = i + 1
            while b < len(L) and not START.match(L[b]):
                b += 1
            return '\n'.join(L[a:b]).rstrip() + '\n'
    return None


def variables_before(path, name):
    """The `variable` commands of `path` that precede declaration `name` (continuation lines
    included), deduplicated. An inlined lemma needs them: the verifier runs with autoImplicit off,
    so a lemma written under `variable {d : ℕ}` fails on `d` once copied out of its file (QFS,
    2026-09-27: thirteen Section6 lemmas)."""
    L = open(path, encoding='utf-8').read().split('\n')
    dre = decl_re(name)
    end = next((i for i, l in enumerate(L) if dre.match(l)), len(L))
    out = []
    i = 0
    while i < end:
        if re.match(r'^variable\b', L[i]):
            j = i + 1
            while j < end and L[j].startswith((' ', '\t')) and L[j].strip():
                j += 1
            cmd = '\n'.join(L[i:j])
            if cmd not in out:
                out.append(cmd)
            i = j
        else:
            i += 1
    return out


def find_src(src_dir, name):
    for f in sorted(glob.glob(os.path.join(src_dir, '**', '*.lean'), recursive=True)):
        if any(decl_re(name).match(l) for l in open(f, encoding='utf-8').read().split('\n')):
            return f
    return None


def proved(ns, name):
    for _ in range(3):  # lookups under load have silently returned nothing; retry
        try:
            r = call('GET', '/theorems?theorem_name=%s.%s' % (ns, name)).get('theorems') or []
            hit = [t for t in r if t.get('theorem_name') == '%s.%s' % (ns, name)]
            # a deprecated theorem is hidden from discovery: importing it puts a retired node on
            # the graph (QFS 2026-09-27 retired 42 superseded theorems still Proved), so copy it in
            return bool(hit) and hit[0].get('status') == 'Proved' and not hit[0].get('deprecated_at')
        except Exception:
            continue
    return False


def error_context(out, txt, ctx=2, limit=10):
    """Each `FILE:LINE:COL: error: ...` of Lean's output `out` (the first `limit`), with the lines of
    `txt` around LINE, the offending one marked `>`. The scratch file used to be deleted before its
    errors were shown, so an "unexpected token '('" at line 18 could not be looked at (q158,
    2026-11-03)."""
    L = txt.split('\n')
    blocks = []
    for m in list(re.finditer(r'^\S*?:(\d+):(\d+): error: .*$', out, re.M))[:limit]:
        n = int(m.group(1))
        rows = ['%s %4d | %s' % ('>' if k == n else ' ', k, L[k - 1])
                for k in range(max(1, n - ctx), min(len(L), n + ctx) + 1)]
        blocks.append('\n'.join([m.group(0)] + rows))
    return '\n\n'.join(blocks)


def header(ws, prefix, modules, imports, ns, published=lambda m: True):
    """The import lines: every bundle Definitions/<prefix>*.lean that is `published` (none when
    `prefix` is None, --no-defs), then each --module as given (the
    development's own imports, which the merge strips: bundles, published theorems and its Mathlib
    modules), then each named theorem. Bundles of another namespace are reachable only through
    --module: a development on the Monod bundle once failed with "cannot find a source for HB".

    Mathlib comes only through --module, never by default. Until 2026-11-23 this appended a bare
    `import Mathlib` to every solution: q446's fnOk_montgomeryPoint_mul_v2 measured 7559 MiB / 116 s
    with it (over both limits) and 2929 MiB / 92 s with the six Mathlib modules its development
    imported. Whole Mathlib is `--module Mathlib`, on purpose.

    The glob skips bundles the platform does not list: drafts and local leftovers other batches had
    installed in the shared workspace failed submissions "unknown import" (q490 ce13f243, q681 cad8dd22,
    q728)."""
    found = ['Definitions.%s' % os.path.basename(f)[:-5]
             for f in sorted(glob.glob(os.path.join(ws, 'Definitions', prefix + '*.lean')))] if prefix is not None else []
    skipped = [m for m in found if m not in modules and not published(m)]
    if skipped:
        print('  not imported (the platform does not list them): %s' % ', '.join(skipped))
    hdr = ['import ' + m for m in found if m not in skipped]
    hdr += ['import ' + m for m in modules if 'import ' + m not in hdr]
    # an import is (namespace, name): a lemma may live in another namespace (QFS's goal uses
    # Dyda.lintegral_le_regional_unitBall); a bare name is in --ns
    for n in imports:
        line = 'import Theorems.Thm_%s_%s' % ((n.rsplit('.', 1)[0], n.rsplit('.', 1)[1]) if '.' in n
                                             else (ns, n))
        if line not in hdr:
            hdr.append(line)
    return hdr + ['']


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('body'); ap.add_argument('out')
    ap.add_argument('--src', required=True, help='source tree of the development')
    ap.add_argument('--ns', default='QFS')
    ap.add_argument('--import', dest='imports', action='append', default=[])
    ap.add_argument('--defs-prefix', default=None)
    ap.add_argument('--no-defs', action='store_true',
                    help='import no workspace bundle beyond --module (build_solution.py passes the modules\' and '
                    'the statement\'s own imports)')
    ap.add_argument('--module', dest='modules', action='append', default=[],
                    help='a module to import as is (a bundle, published theorem or Mathlib module the development '
                    'imported); there is no default Mathlib import, so name each Mathlib module, or `Mathlib` for all '
                    'of it (~6.4 GB of the verifier\'s 7150 MiB)')
    ap.add_argument('--max-iter', type=int, default=15)
    a = ap.parse_args()
    ws = _workspace()
    prefix = None if a.no_defs else a.defs_prefix or 'Def_%s_' % a.ns
    known = {}

    def published(m):
        if m not in known:
            known[m] = bundle_published(m, call)
        return known[m]
    imports, inline = list(a.imports), []
    body = open(a.body, encoding='utf-8').read()
    scratch = os.path.join(ws, 'scratch', 'resolve_imports_%d.lean' % os.getpid())
    last = {'out': '', 'txt': ''}

    def fail(msg):
        """Stop, showing the last round's errors in context and keeping its file for a look."""
        ctx = error_context(last['out'], last['txt'])
        if ctx:
            print(ctx)
        sys.exit('%s\n(the last round\'s file is kept: %s)' % (msg, scratch))

    def build():
        hdr = header(ws, prefix, a.modules, imports, a.ns, published)
        # each copied declaration in its own section, with its source file's `variable`s
        inl = ''.join('section\n' + ''.join(v + '\n' for v in variables_before(s, n)) + '\n'
                      + extract(s, n) + '\nend\n\n' for s, n in inline)
        txt = '\n'.join(hdr)
        if inl:
            txt += ('\n/-! Lemmas of the development that are not published, copied verbatim. -/\n\n'
                    'namespace %s\n\nopen Real Set Metric MeasureTheory ENNReal Filter Topology\n'
                    'open scoped NNReal\n\n' % a.ns + inl + 'end %s\n' % a.ns)
        return txt + '\n' + body

    for it in range(a.max_iter):
        txt = build()
        open(scratch, 'w', encoding='utf-8').write(txt)
        # autoImplicit off, as the verifier compiles (`lake env lean` ignores the lakefile's options)
        out = subprocess.run(['lake', 'env', 'lean', '-DautoImplicit=false', scratch], cwd=ws,
                             capture_output=True, text=True).stdout
        last.update(out=out, txt=txt)
        unk = sorted(set(re.findall(r'Unknown (?:identifier|constant) `(?:%s\.)?([^`]+)`' % a.ns, out)))
        errs = [l for l in out.split('\n') if 'error' in l]
        print('round %d: %d errors, unknown %s' % (it, len(errs), unk), flush=True)
        # a missing dot-notation lemma (`h.isBounded` needs `IsAdmissible.isBounded`) is reported as
        # an invalid field, not an unknown identifier (QFS Theorem 1.4, 2026-09-27): find the unique
        # `X.field` declaration in the sources and copy it in
        fields = sorted(set(re.findall(r'Invalid field `(\w+)`', out)))
        for fld in fields:
            hits = []
            for f in sorted(glob.glob(os.path.join(a.src, '**', '*.lean'), recursive=True)):
                for m in re.finditer(r'^(?:private )?(?:theorem|lemma) ((?:\w+\.)+' + re.escape(fld) + r')(?:\s|$)',
                                     open(f, encoding='utf-8').read(), re.M):
                    hits.append((f, m.group(1)))
            if len(hits) != 1:
                fail('invalid field `%s`: %d candidate declarations %s; copy the right one in by hand'
                     % (fld, len(hits), [h[1] for h in hits]))
            if hits[0] not in inline:
                inline.insert(0, hits[0]); print('  inline', hits[0][1], os.path.relpath(hits[0][0], a.src))
        if fields:
            continue
        if not unk:
            open(a.out, 'w', encoding='utf-8').write(txt)
            if errs:
                if not error_context(out, txt):        # no located error to show in context
                    print('\n'.join(errs[:20]))
                fail('remaining errors are not unknown names; fix them by hand (line numbers are '
                     'those of %s too)' % a.out)
            os.remove(scratch)
            print('wrote %s: %d imports, %d inlined' % (a.out, len(imports), len(inline)))
            return
        for n in unk:
            ns_n, short_n = n.rsplit('.', 1) if '.' in n else (a.ns, n)
            if os.path.exists(os.path.join(ws, 'Theorems', 'Thm_%s_%s.lean' % (ns_n, short_n))) and proved(ns_n, short_n):
                imports.append(n); print('  import', n)
            else:
                s = find_src(a.src, n)
                if not s and '.' in n and n.rsplit('.', 1)[0] != a.ns:
                    # declared inside `namespace X` rather than as `theorem X.name`: copying it into
                    # the --ns block would rename it, so stop and say so
                    fail('%s is in another namespace and not importable; merge its module instead' % n)
                if not s and '.' in n:
                    n = n.rsplit('.', 1)[1]; s = find_src(a.src, n)
                if not s:
                    fail('cannot find a source for %s' % n)
                inline.insert(0, (s, n)); print('  inline', n, os.path.relpath(s, a.src))
    fail('gave up after %d rounds' % a.max_iter)


if __name__ == '__main__':
    main()
