"""The pure parts of a local check that predicts prove2.me's verifier.

A local "ok" may only be trusted for the exact files it saw, and a plain compile of a solution does
not show what the verifier checks next. Erdős 3 (2026-10-15/16) submitted pieces on stale cached
results and got WA "expected token / Unknown constant `_check`" for signatures and import sets that
compiled locally.

* `content_key(solution, lib_dir, version)`: a hash of the solution and of every lib/ file it
  imports (Definitions.X / Theorems.X -> lib_dir/X.lean), plus a check version. Store it with the
  result; a result counts only while the key still matches. Bump `version` when the check changes.
* `server_check_text(solution, preamble, formal_statement, target)`: the solution compiled the way
  the verifier checks it: both import sets first, then the solution, the published statement and
  `theorem _check : type_of% @target := @solution`. The solution itself must not mention the
  target (the verifier compiles it without the target in scope) and must name its own copy
  `<target>_oai`. For a universe-polymorphic target it then runs the verifier's coercion fallback
  (COE_CHECK): on prove2.me such a target is compared with `solution` through a `CoeT solType x
  targetType` search, which can time out on a large type even though `_check` compiles (oaiq-039,
  2026-10-28: 13 pieces got WA "failed to synthesize CoeT ... (deterministic) timeout at
  `typeclass`"; this search failed for exactly those 13 of the carve's 246 polymorphic statements).
  Such a statement can never be proved there: fold it into its importers (carve.py fold) or state it
  monomorphically. The same check settles the universe constraints `isDefEq` postponed, as the
  elaborator does: a universe that occurs only under `max` (`{σ : Type (max us v)}` with an instance
  binder over `MvPolynomial σ ℝ`) left `max ?a ?v =?= max ?b ?v` stuck, and the verifier said WA "stuck
  at solving universe constraint" (oaiq-124, 2026-10-30) where `isDefEq` alone said yes.
  What makes the CoeT search fail is the type's size as a tree (q129, 2026-10-30): it fails even on a
  statement compared with itself; `u * v = 1` on `unitary (Q τ ω)` (a RingCon quotient) is 18.9M nodes
  without sharing and fails, and high-priority `inferInstance` shortcut instances for the carrier's
  classes bring it to 2,613 nodes and it passes. The failure message prints the size.
"""
import contextlib
import hashlib
import os
import re
import shutil
import subprocess
import tempfile
import threading

from . import leanpeak, remotelean

IMPORT = re.compile(r'^import (\S+)\s*$', re.M)

# The `lean` options of every local compile of a file the verifier will compile (a bundle, statement or
# piece; a ported or rewired solution). The verifier has autoImplicit off and elaborates synchronously:
# q128 (2026-10-30): bundles OAIQ023F039 and F028 compiled clean with plain `lean -j1 -DautoImplicit=false`
# and timed out on the verifier at `«abstract nested proofs»`; with Elab.async=false they failed locally
# exactly as there. Not for port modules (oai_build_modules), which are never submitted.
VERIFIER_FLAGS = ('-DautoImplicit=false', '-DElab.async=false')


def content_key(solution, lib_dir, version='1'):
    h = hashlib.sha1(('check-version:' + str(version) + '\n').encode())
    txt = open(solution, 'rb').read()
    h.update(txt)
    for m in sorted(set(re.findall(rb'^import (?:Definitions|Theorems)\.(\S+)', txt, re.M))):
        p = os.path.join(lib_dir, m.decode() + '.lean')
        if os.path.exists(p):
            h.update(m)
            h.update(open(p, 'rb').read())
    return h.hexdigest()


COE_FAILURE = 'the verifier rejects this universe-polymorphic statement: its CoeT fallback'

COE_CHECK = """
open Lean Meta in
run_meta do
  let tgt := `%s
  unless (← getConstInfo tgt).levelParams.isEmpty do
    let s ← inferType (← mkConstWithFreshMVarLevels `solution)
    let t ← inferType (← mkConstWithFreshMVarLevels tgt)
    unless ← isDefEq s t do
      throwError "the type of solution is not the target's"
    unless ← processPostponed (mayPostpone := false) do
      throwError "%s: stuck at solving a universe constraint between the solution's and the target's types; fold the statement into its importers (carve.py fold) or state it with every universe bare (oaiq-124)"
    withLocalDeclD `x s fun x => do
      let coe := mkAppN (mkConst ``CoeT [← getLevel s, ← getLevel t]) #[s, x, t]
      let ok ← try pure (← synthInstance? coe).isSome catch _ => pure false
      unless ok do
        let n := (← instantiateMVars t).sizeWithoutSharing
        throwError "%s (CoeT solType x targetType) fails or times out; the target's type is {n} nodes without sharing (millions: huge instance terms, cured by high-priority `inferInstance` shortcut instances for the carrier's classes, q129); else fold the statement into its importers (carve.py fold) or state it monomorphically (oaiq-039)"
"""


_NAMED_HINT = re.compile(r'(?m)^([ \t]*local[ \t]+unif_hint)[ \t]+([^\s(){}\[\]⦃⦄:]+)(?=\s)(?<!\bwhere)')


def _unname_hints(solution, formal_statement):
    """A `local unif_hint NAME …` declares a private constant NAME. The carver writes a local hint into the
    statement and into its solution, which prove2.me accepts (private test 2026-12-28, q685), but this check puts
    both in one file, where NAME would be declared twice: the statement's copy loses its name here."""
    has = {m.group(2) for m in _NAMED_HINT.finditer(solution)}
    return _NAMED_HINT.sub(lambda m: m.group(1) if m.group(2) in has else m.group(0), formal_statement)


def server_check_text(solution, preamble, formal_statement, target):
    formal_statement = _unname_hints(solution, formal_statement)
    body = solution.rstrip('\n') + '\n\n' + formal_statement.rstrip('\n') + '\n\n' + \
        'theorem _check : type_of%% @%s := @solution\n' % target + COE_CHECK % (target, COE_FAILURE, COE_FAILURE)
    imps = list(dict.fromkeys(IMPORT.findall(solution) + IMPORT.findall(preamble or '') + ['Lean']))
    rest = IMPORT.sub('', body).lstrip('\n')
    return ''.join('import %s\n' % i for i in imps) + '\n' + rest


@contextlib.contextmanager
def as_module(path):
    """Lean arguments that compile `path` as a module and write its .olean (and .ilean), into a throwaway
    directory removed afterwards: they replace the bare path in a `lean` call.

    The verifier compiles a solution as a module, so its 300 s include writing the .olean, and that
    can dwarf elaboration: q348 (2026-11-17) had two pieces at 30 s and 62 s as a plain compile and
    140 s and 135 s with the .olean ("`.olean serialization took 140s`" under -Dprofiler=true), all of
    it the elaborated types of lemmas folded into them; they timed out 15+ times as "Module
    compilation timed out after 300s" while every plain local check said they were fast. A local
    timing that predicts the verifier's must therefore write the .olean too. (carve_measure already
    did, for its edge check, which is why the carve's own figures, 176 s and 191 s, were right.)"""
    d = tempfile.mkdtemp(prefix='p2m-module-')
    try:
        src = os.path.join(d, 'LocalCheck', 'Piece.lean')
        os.makedirs(os.path.dirname(src))
        shutil.copyfile(path, src)
        out = os.path.join(d, 'LocalCheck', 'Piece')
        yield ['-R', d, '-o', out + '.olean', '-i', out + '.ilean', src]
    finally:
        shutil.rmtree(d, ignore_errors=True)


def run_lean(args, cwd, env=None, peaks=None):
    """(returncode, output, CPU seconds, peak RSS in MiB) of one process, from its own rusage (os.wait4).
    RUSAGE_CHILDREN's ru_maxrss is the largest child of this process so far, so it cannot give one run's
    peak. The lean-cap wrapper execs the real Lean (through `systemd-run --scope`, which execs too), so the
    process waited for is Lean itself.
    With a second machine configured (remotelean), a plain `lean` call may be answered from there: only a clean,
    clearly fast compile, its seconds scaled to this machine's.
    `peaks`, a dict: also sample the run's memory (leanpeak) into it, `private`, `mapped` and `maxrss` (MiB), and return
    max(maxrss, private + mapped), which a machine short of memory does not lower (q685)."""
    r = remotelean.try_run(args, cwd, env) if peaks is None else remotelean.try_run(args, cwd, env, peaks)
    if r is not None:
        return r
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        p = subprocess.Popen(args, cwd=cwd, env=env, stdout=out, stderr=err)
        stop = threading.Event()
        if peaks is not None:
            t = threading.Thread(target=leanpeak.watch, args=(p.pid, stop, peaks), daemon=True)
            t.start()
        try:
            _, status, ru = os.wait4(p.pid, 0)
        finally:
            stop.set()
        p.returncode = os.waitstatus_to_exitcode(status)
        if peaks is not None:
            t.join()
        out.seek(0)
        err.seek(0)
        o = out.read().decode('utf-8', 'replace') + err.read().decode('utf-8', 'replace')
    rss = ru.ru_maxrss // 1024
    if peaks is not None:
        rss = full_peak(peaks, rss)
    return p.returncode, o, ru.ru_utime + ru.ru_stime, rss


def full_peak(peaks, maxrss):
    peaks['maxrss'] = maxrss
    return max(maxrss, peaks.get('private', 0) + peaks.get('mapped', 0))
