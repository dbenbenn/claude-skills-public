"""Every constant name of the library (`import Mathlib`), one Lean run kept on disk per Mathlib version: the
carver writes a project name in full where a file that imports more of the library than the name's own module
did would read a library constant (carve.Carver._library_captures)."""
import hashlib
import os
import subprocess
import tempfile

# written to a file: what `#eval` prints is gathered in one buffer first, minutes for a million names
LEAN = '''import Mathlib
open Lean in
#eval show CoreM Unit from do
  let out ← IO.FS.Handle.mk "%s" .write
  (← getEnv).constants.map₁.forM fun n _ => do
    if !n.isInternal then out.putStrLn (n.toString (escape := false))
'''
FOLDER = os.path.expanduser('~/.cache/p2m/library_names')


def library_names(ws, run=subprocess.run):
    """The names as a set; None, with a printed note, when Lean cannot list them."""
    h = hashlib.sha256(LEAN.encode())
    for f in ('lake-manifest.json', 'lean-toolchain'):
        p = os.path.join(ws, f)
        if os.path.exists(p):
            with open(p, 'rb') as fh:
                h.update(fh.read())
    kept = os.path.join(FOLDER, h.hexdigest() + '.txt')
    if not os.path.exists(kept):
        with tempfile.TemporaryDirectory() as d:
            src = os.path.join(d, 'Names.lean')
            listed = os.path.join(d, 'names.txt')
            with open(src, 'w', encoding='utf-8') as fh:
                fh.write(LEAN % listed)
            try:
                r = run(['lake', 'env', 'lean', src], cwd=ws, capture_output=True, text=True)
            except OSError as e:
                print('note: library names not listed (%s)' % e, flush=True)
                return None
            names = []
            if os.path.exists(listed):
                with open(listed, encoding='utf-8') as fh:
                    names = [l for l in fh.read().split('\n') if l and ' ' not in l]
        if r.returncode or 'Nat.succ' not in names:
            print('note: library names not listed: %s' % (r.stdout[-200:] + r.stderr[-300:]).strip(), flush=True)
            return None
        os.makedirs(FOLDER, exist_ok=True)
        tmp = '%s.%d.tmp' % (kept, os.getpid())
        with open(tmp, 'w', encoding='utf-8') as fh:
            fh.write('\n'.join(names) + '\n')
        os.replace(tmp, kept)
    with open(kept, encoding='utf-8') as fh:
        return set(fh.read().split('\n')) - {''}


def shared_names(library, project):
    """The library names whose last component is also a project name's: the only ones that can clash."""
    shorts = {n.rsplit('.', 1)[-1] for n in project}
    return {n for n in library or () if n.rsplit('.', 1)[-1] in shorts}
