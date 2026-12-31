#!/usr/bin/env python3
"""Build the solution file for one published theorem from a Lean development, ready to submit.

usage: build_solution.py TARGET MODULE OUT --root REPO --merge-dir DIR [--merge-dir DIR ...]
                         [--drop NAME ...] [--package PKG]   (default: first component of MODULE)
                         [--args "n hn0 hn F ι"]   (wrapper `exact TARGET ARGS`, not `apply … <;> assumption`)
                         [--stub [FILE]]   (a Draft target: the statement is read from its workspace stub)

  TARGET     the published theorem, e.g. QFS.theoremOneFour_univ
  MODULE     the development file that proves it (relative to REPO)
  --merge-dir  directories (relative to REPO) whose modules are merged whole when MODULE imports
             them, directly or not; every other module is left to resolve_imports.py, which
             imports what is published and Proved (and not deprecated) and copies in the rest.
             Bundles come only from the modules' and the statement's own imports, never from a
             glob of the workspace's Definitions/
  --stub     the target is not published yet (a Draft statement): take its statement from FILE, default
             REPO/Theorems/Thm_<TARGET with . as _>.lean, instead of the platform. Five draft groups wrote
             their own assembler for want of this (q734, q736, q742, q893, q898). The wrapper restates the
             stub's text as it is now, so build again when the captain restates the target
  --drop     declarations to remove from the merge so that resolve_imports imports them instead:
             the mission's OTHER milestones once they are Proved, so the graph records the
             dependency rather than an inlined copy (a missing edge)

The steps, each an existing tracked tool:
  1. the import closure of MODULE inside the merge dirs, in dependency order, each module's
     imports stripped and its text wrapped in `section ... end` (module-level `open`s otherwise
     leak into later modules and change what a bare name resolves to);
  2. merge.py (refuses conflicting duplicates);
  3. the `solution` wrapper, generated from the PUBLISHED formal_statement: the statement renamed
     to a root-level `solution`, its `namespace NS` replaced by `open NS` so its bare names still
     resolve, proved by applying the development's own theorem, with the preamble's `open`s;
  4. resolve_imports.py, then prune_solution.py --check (compiles with autoImplicit off, as the
     verifier does). Submit the result with submit_solution.py.
"""
import argparse, os, re, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from p2m import call
from prune_solution import parse
sys.path.insert(0, os.path.dirname(HERE))
from p2mlib.leantext import import_names  # noqa: E402


def rename_to_solution(fs, ns, short):
    """The published statement `fs` with its theorem renamed to a root-level `solution`: its own
    `namespace NS ... end NS` lines dropped, and `theorem short` or `theorem NS.short` (a fully
    qualified name after `open NS`) renamed. None when neither is there."""
    fs = '\n'.join(l for l in fs.split('\n') if l.strip() not in ('namespace ' + ns, 'end ' + ns))
    fs2, n = re.subn(r'\btheorem\s+(?:' + re.escape(ns) + r'\.)?' + re.escape(short) + r'(?![\w.\'])',
                     'theorem solution', fs, count=1)
    return fs2 if n == 1 else None


def published(name):
    r = [t for t in (call('GET', '/theorems?theorem_name=' + name).get('theorems') or [])
         if t.get('theorem_name') == name]
    if not r:
        sys.exit('no published theorem named %s (a Draft target: --stub reads its workspace stub)' % name)
    return r[0]


def stub_path(root, name):
    return os.path.join(root, 'Theorems', 'Thm_' + name.replace('.', '_') + '.lean')


def stub_statement(path):
    """{'formal_statement', 'preamble'} of an unpublished target from its statement file, shaped as the platform's
    record: the preamble is the file's import header, the statement everything after it (its `open` and
    `namespace` lines included, as in a published formal_statement)."""
    from p2mlib.leantext import header_end
    try:
        text = open(path, encoding='utf-8').read()
    except OSError:
        sys.exit('no statement file %s (--stub FILE names another)' % path)
    k = header_end(text)
    return {'formal_statement': text[k:].strip() + '\n', 'preamble': text[:k].strip() + '\n'}


def namespaces_by_line(lines):
    """The namespace in force at each line, from `namespace` / `section` / `end` lines."""
    stack, out = [], []
    for l in lines:
        out.append('.'.join(n for k, n in stack if k == 'ns'))
        m = re.match(r'^\s*(namespace|section|end)\b\s*(\S*)', l)
        if not m:
            continue
        if m.group(1) == 'namespace':
            stack += [('ns', p) for p in m.group(2).split('.')]
        elif m.group(1) == 'section':
            stack.append(('sec', m.group(2)))
        elif stack:
            # `end A.B` closes the namespaces A and B; a bare `end` closes the innermost section
            for _ in range(max(1, m.group(2).count('.') + 1) if m.group(2) else 1):
                if stack:
                    stack.pop()
    return out


def drop_declarations(lines, drops):
    """(lines without the declarations to be imported instead, [full names dropped]). A qualified
    drop takes the declaration of exactly that name when there is one (Lusin-Novikov, 2026-10-03:
    matching the last component also dropped `Dev.PartB.cover` and an alias to it, both still
    needed); otherwise, as before, every declaration with that last component (a development copy
    under another namespace)."""
    ns = namespaces_by_line(lines)
    decls = []
    for name, _k, st, en, _attr in parse(lines):
        head = next((i for i in range(st, en) if name in lines[i]), st)
        full = name[len('_root_.'):] if name.startswith('_root_.') else '.'.join(x for x in (ns[head], name) if x)
        decls.append((full, st, en))
    spans, dropped = [], []
    for d in drops:
        hit = [x for x in decls if x[0] == d] or [x for x in decls if x[0].split('.')[-1] == d.split('.')[-1]]
        for full, st, en in hit:
            if (st, en) not in spans:
                spans.append((st, en)); dropped.append(full)
    lines = list(lines)
    for st, en in sorted(spans, reverse=True):
        del lines[st:en]
    return lines, dropped


def missing_statements(root, drops):
    """The qualified --drop names whose published statement is not in ROOT/Theorems: resolve_imports
    can only import a theorem whose file is there, so they are fetched first."""
    return [d for d in drops if '.' in d and not os.path.exists(
        os.path.join(root, 'Theorems', 'Thm_%s.lean' % d.replace('.', '_')))]


def package_of(module):
    """The Lean package a development module belongs to: the first component of its path
    (`Solutions/LNS/Proofs.lean` -> `Solutions`), whose imports the closure follows."""
    return module.replace(os.sep, '/').lstrip('./').split('/')[0]


def closure(repo, pkg, module, dirs):
    """Modules (paths) to merge, dependencies first."""
    order, seen = [], set()

    def visit(path):
        if path in seen:
            return
        seen.add(path)
        for m in import_names(open(path, encoding='utf-8').read()):
            if not m.startswith(pkg + '.'):
                continue
            p = os.path.join(repo, *m.split('.')) + '.lean'
            rel = os.path.relpath(p, repo)
            if os.path.exists(p) and any(rel.startswith(d.rstrip('/') + '/') for d in dirs):
                visit(p)
        order.append(path)
    visit(os.path.join(repo, module))
    return order


def unmerged_bundles(repo, pkg, mods):
    """The `Definitions.*` modules imported by the development's modules left unmerged (outside the merge
    dirs) that `mods` reach: resolve_imports copies declarations in from them, and their bundles came
    from its glob of the workspace's Definitions/ before --no-defs. Unused ones are pruned later."""
    out, seen, todo = [], set(mods), list(mods)
    while todo:
        for m in import_names(open(todo.pop(), encoding='utf-8').read()):
            p = os.path.join(repo, *m.split('.')) + '.lean'
            if m.startswith(pkg + '.') and p not in seen and os.path.exists(p):
                seen.add(p)
                todo.append(p)
                out += [b for b in import_names(open(p, encoding='utf-8').read())
                        if b.startswith('Definitions.') and b not in out]
    return out


def drop_redeclared_universes(body, stmt):
    """`stmt` without the universe names `body` already declares at its top level (outside every
    `section`/`namespace`): the published statement brings its own `universe u v`, and a
    development that declares the same at the top of its file made the wrapper fail with "a
    universe level named `u` has already been declared" (Garrido full strength, 2026-10-04)."""
    depth, top = 0, set()
    for l in body.split('\n'):
        s = l.strip()
        if re.match(r'(section|namespace)\b', s):
            depth += 1
        elif re.match(r'end\b', s):
            depth = max(0, depth - 1)
        elif depth == 0 and s.startswith('universe '):
            top.update(s.split()[1:])
    out = []
    for l in stmt.split('\n'):
        s = l.strip()
        if s.startswith('universe '):
            new = [n for n in s.split()[1:] if n not in top]
            if not new:
                continue
            l = 'universe ' + ' '.join(new)
        out.append(l)
    return '\n'.join(out)


def external_imports(mods, drop=()):
    """Every non-`Solutions.` module the merged modules import (bundles, published theorems, Mathlib
    modules), in first-seen order. The merge strips every import line and resolve_imports.py recovers
    only names it can trace; a bundle used under `open` (bare `HB` from the Monod bundle) it cannot,
    so these are passed on as --module (dense-subgroups, 2026-10-03). Mathlib is passed on the same
    way, as the modules import it: resolve_imports adds none of its own, so a development on six
    Mathlib modules gets a solution on those six, not on all of Mathlib (q446, 2026-11-23: 7559 MiB
    -> 2929 MiB). A --drop target's own statement module is left out: resolve_imports imports it
    only if it is Proved. Unused theorem imports are pruned later."""
    dropped = {'Theorems.Thm_' + d.replace('.', '_') for d in drop}
    out = []
    for p in mods:
        for m in re.findall(r'^import\s+(\S+)', open(p, encoding='utf-8').read(), re.M):
            if not m.startswith('Solutions.') and m not in dropped and m not in out:
                out.append(m)
    return out


def solution_modules(mods, drop=(), preamble=None):
    """What resolve_imports.py imports besides the theorems it resolves (it is run with --no-defs):
    external_imports, then the published statement's own preamble imports, which the `solution` wrapper
    needs. resolve_imports used to import every Definitions/Def_<NS>_*.lean in the workspace instead:
    siblings nothing used (q461), drafts and local leftovers that failed "unknown import" (q490, q681),
    a deprecated first edition whose names clashed with its _v2's (q750)."""
    out = external_imports(mods, drop)
    for m in re.findall(r'^import\s+(\S+)', preamble or '', re.M):
        if m not in out:
            out.append(m)
    return out


def module_body(text):
    """A module's text after its header (the `import` lines and the comments among them). Cut at
    the header's end, not by dropping every line that starts with `import `: a doc comment line
    reading "import the stub of …" lost the comment's closing `-/` that way (Artin L3E, 2026-10-18)."""
    from p2mlib.leantext import header_end
    return text[header_end(text):]


ALIAS = re.compile(r'^(?:(?:private|protected)\s+)?alias\s+(\S+)\s*:=')


def declared_names(text):
    """The full names `text` declares (theorems, defs, ..., and `alias`es), namespaces taken into
    account and comments ignored: oaiport.declarations over the comment-blanked lines, plus the
    `alias X := Y` commands it does not list."""
    from p2mlib.leantext import code_only
    from p2mlib.names import qualify
    from p2mlib.oaiport import declarations, ns_by_line
    lines = code_only(text).split('\n')
    out = [full for full, _h, _s, _e, _ns in declarations(lines) if full]
    nsl = ns_by_line(lines)
    out += [qualify(nsl[i], m.group(1)) for i, l in enumerate(lines) for m in [ALIAS.match(l)] if m]
    return out


def dev_theorem(text, target):
    """The development's theorem the wrapper applies: TARGET itself when the merged text declares
    it, else TARGET_dev, else the one declaration whose last component is `<short>_dev` (the usual
    name of a development's copy). Applying the published name when only `_dev` exists makes
    resolve_imports inline the target's own sorried statement (oaiq-111, 2026-10-29); applying
    TARGET_dev when the theorem is `NS.Sub.<short>_dev` makes it try to inline a name that does not
    exist, and fail on an unrelated error (q158, 2026-11-03). No such declaration, or several:
    stop here. Declaring TARGET itself is the verifier's "declares the target's full name" trap
    (references/verifier-failures.md): warned about."""
    from p2mlib.names import short
    decls = declared_names(text)
    if target in decls:
        print('warning: the development declares the target %s itself; with a signature that differs '
              'from the published one the verifier answers a locationless WA. Rename it to %s_dev.'
              % (target, short(target)), file=sys.stderr)
        return target
    if target + '_dev' in decls:
        return target + '_dev'
    hits = sorted({d for d in decls if short(d) == short(target) + '_dev'})
    if len(hits) == 1:
        return hits[0]
    if hits:
        sys.exit('several `%s_dev` declarations in the development: %s; add `alias %s_dev := <the right '
                 'one>` in namespace %s' % (short(target), ', '.join(hits), short(target),
                                             target.rsplit('.', 1)[0]))
    sys.exit('no `%s_dev` in the development (nor `%s` itself, nor any `*.%s_dev`); add an alias '
             '`alias %s_dev := <its theorem>`' % (target, target, short(target), target))


def scope_closers(text):
    """The `end` lines that close the namespaces and sections `text` leaves open at end of file,
    innermost first (Lean accepts a module that never closes them; merge.py does the same for its
    own wrapper from Lean's parse)."""
    from p2mlib.leantext import code_only
    stack = []
    for l in code_only(text).split('\n'):
        m = re.match(r'^\s*(?:noncomputable\s+)?(namespace|section|end)\b\s*(\S*)', l)
        if not m:
            continue
        if m.group(1) == 'namespace':
            stack += [('end ' + q) for q in m.group(2).split('.')]
        elif m.group(1) == 'section':
            stack.append('end' + (' ' + m.group(2) if m.group(2) else ''))
        else:
            # `end A.B` closes two levels
            del stack[len(stack) - (m.group(2).count('.') + 1 if m.group(2) else 1):]
    return stack[::-1]


def wrap_module(text):
    """A module's copy for merge.py: its import header kept (merge.py takes the merged file's imports
    from the modules' headers and parses the modules with them; without `import Mathlib` the parse
    fails and the merge is refused), its body wrapped in `section ... end`, with the scopes it leaves
    open at end of file closed first (q678, q721: a module ending inside its `namespace` made the
    wrapper's `end` fail, "Missing name after `end`")."""
    from p2mlib.leantext import header_end
    k = header_end(text)
    close = ''.join('\n' + x for x in scope_closers(text[k:]))
    return text[:k].rstrip('\n') + '\n\nsection\n' + text[k:].strip() + close + '\n\nend\n'


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('target'); ap.add_argument('module'); ap.add_argument('out')
    ap.add_argument('--root', required=True)
    ap.add_argument('--merge-dir', action='append', required=True)
    ap.add_argument('--drop', action='append', default=[])
    ap.add_argument('--package', help='default: the first component of MODULE\'s path')
    ap.add_argument('--args', help='the wrapper proves `solution` by `exact TARGET ARGS` (e.g. "n hn0 hn F ι"); '
                    'default `apply TARGET <;> assumption`, which fails when an instance argument '
                    'depends on an explicit one (IsCyclotomicExtension {?n} ℚ F, Artin 2026-10-17)')
    ap.add_argument('--stub', nargs='?', const='', metavar='FILE',
                    help='a Draft target: read the statement from FILE (default REPO/Theorems/Thm_<TARGET>.lean), not the platform')
    a = ap.parse_args()
    a.package = a.package or package_of(a.module)
    need = missing_statements(a.root, a.drop)
    if need:
        print('fetching the statements of', ' '.join(need))
        subprocess.run([sys.executable, os.path.join(HERE, 'fetch_theorems.py'), '--names'] + need,
                       check=True, cwd=a.root)
    ns, short = a.target.rsplit('.', 1)
    work = a.out + '.work'
    os.makedirs(work, exist_ok=True)

    # 1. wrapped copies of the closure
    mods = closure(a.root, a.package, a.module, a.merge_dir)
    wrapped = []
    for i, p in enumerate(mods):
        w = os.path.join(work, '%02d_%s' % (i, os.path.basename(p)))
        open(w, 'w', encoding='utf-8').write(wrap_module(open(p, encoding='utf-8').read()))
        wrapped.append(w)
    print('merging %d module(s): %s' % (len(mods), ' '.join(os.path.relpath(m, a.root) for m in mods)))

    # 2. merge
    merged = os.path.join(work, 'merged.lean')
    subprocess.run([sys.executable, os.path.join(HERE, 'merge.py'), merged] + wrapped, check=True)
    text = module_body(open(merged, encoding='utf-8').read())
    # the verifier rejects macro registration; a development's tactic macros are inlined
    from p2mlib.leantext import inline_tactic_macros
    text, macros = inline_tactic_macros(text)
    for n in macros:
        print('  inlined tactic macro', n)

    # drop the declarations to be imported instead
    if a.drop:
        lines, dropped = drop_declarations(text.split('\n'), a.drop)
        for n in dropped:
            print('  drop', n)
        text = '\n'.join(lines)

    # 3. the solution wrapper, from the published statement; the theorem it applies is found first,
    # so a development without one stops here rather than inside resolve_imports
    dev = dev_theorem(text, a.target)
    t = published(a.target) if a.stub is None else stub_statement(a.stub or stub_path(a.root, a.target))
    fs = t['formal_statement']
    # a root-level `solution` (prune_solution and the verifier look for exactly that name); the
    # statement's own `namespace NS ... end NS` becomes `open NS`, so its bare names still resolve
    fs2 = rename_to_solution(fs, ns, short)
    if fs2 is None:
        sys.exit('cannot find `theorem %s` in the formal_statement' % short)
    tactic = ('exact %s %s' % (dev, a.args)) if a.args else ('apply %s <;> assumption' % dev)
    fs2, n = re.subn(r':=\s*by\s+sorry\s*', lambda _: ':= by\n  %s\n' % tactic, fs2, count=1)
    if n != 1:
        sys.exit('cannot find `:= by sorry` in the formal_statement')
    fs2 = drop_redeclared_universes(text, fs2)
    opens = [l for l in (t.get('preamble') or '').split('\n') if l.startswith('open')]
    text = (text.rstrip() + '\n\nsection\n' + '\n'.join(opens + ['open ' + ns]) + '\n\n'
            + fs2.strip() + '\n\nend\n')
    body = os.path.join(work, 'body.lean')
    open(body, 'w', encoding='utf-8').write(text)

    # 4. resolve, prune, check
    extra = unmerged_bundles(a.root, a.package, mods)
    mods_args = [x for m in solution_modules(mods, a.drop, t.get('preamble')) + extra for x in ('--module', m)]
    subprocess.run([sys.executable, os.path.join(HERE, 'resolve_imports.py'), body, a.out,
                    '--src', os.path.join(a.root, a.package), '--ns', ns, '--no-defs'] + mods_args, check=True)
    subprocess.run([sys.executable, os.path.join(HERE, 'prune_solution.py'), a.out, '--check'], check=True)
    print('built %s' % a.out)


if __name__ == '__main__':
    main()
