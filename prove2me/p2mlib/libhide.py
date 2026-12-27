"""Library instances a carved file imports though the module a section comes from never did (config
`hide_library_instances` {instance: the library module declaring it}): hidden in that section, as the carver hides
an unseen project instance. Only listed ones: a file sees thousands, and nearly all do no harm. q902 (2026-12-27):
`CategoryTheory.Limits.Concrete.instUniqueToTypeTerminal : Unique (ToType (⊤_ C))` unifies with any `X ()`, and
`Fintype (A ())`, `Nonempty (A ())` in five modules that import no category theory ran out of heartbeats at any limit."""
import os
import re

_IMPORT = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)', re.M)
_PUBLIC = re.compile(r'^public\s+import\s+(?:all\s+)?(\S+)', re.M)
_MODULE = re.compile(r'^module\s*$', re.M)
_SECTION = re.compile(r'^-- module (\S+)$', re.M)


class Library:
    """Which library modules a set of imports reaches, read from the library's sources (`roots`: package folders)."""

    def __init__(self, roots):
        self.roots, self.direct, self.known = roots, {}, {}

    def imports(self, m):
        if m not in self.direct:
            self.direct[m] = ()
            for r in self.roots:
                p = os.path.join(r, *m.split('.')) + '.lean'
                if os.path.exists(p):
                    with open(p, encoding='utf-8') as f:
                        t = f.read()
                    # a file of the module system hands on only its `public import`s
                    self.direct[m] = tuple((_PUBLIC if _MODULE.search(t[:4000]) else _IMPORT).findall(t))
                    break
        return self.direct[m]

    def reaches(self, mods, target):
        """Does importing `mods` import library module `target`? Each module is answered once per target."""
        known = self.known.setdefault(target, {target: True})
        todo, open_ = [m for m in mods if m not in known], set()    # an `import` line quoted in a comment can close a cycle
        while todo:
            m = todo[-1]
            below = self.imports(m)
            open_.add(m)
            new = [x for x in below if x not in known and x not in open_]
            if m in known or not new or any(known.get(x) for x in below):
                known.setdefault(m, any(known.get(x) for x in below))
                todo.pop()
            else:
                todo += new
        return any(known[m] for m in mods)


def item_imports(modules, below, module_imports):
    """item_imports for `hider`: x -> the library modules a carved file importing item x sees, through the port modules
    x's declarations come from (`modules`) and the items x itself imports (`below`), directly or not."""
    known = {}

    def see(x):
        if x not in known:
            items, todo = {x}, [x]
            while todo:
                new = [y for y in below.get(todo.pop(), ()) if y not in items]
                items.update(new)
                todo += new
            known[x] = {i for y in items for m in modules.get(y, ()) for i in module_imports(m)}
        return known[x]
    return see


def hider(wanted, library, module_imports, item_imports):
    """The text -> text function. module_imports(m): the library modules port module m reaches directly or through
    the project; item_imports(x): the same for an imported `Definitions.…`/`Theorems.…` module."""
    def hide(txt):
        have = set()
        for x in _IMPORT.findall(txt):
            have |= set(item_imports(x)) if x.startswith(('Definitions.', 'Theorems.')) else {x}
        here = [(n, m) for n, m in wanted.items() if library.reaches(have, m)]

        def line(s):
            names = [n for n, m in here if not library.reaches(module_imports(s.group(1)), m)]
            return s.group(0) + ('\nattribute [-instance] ' + ' '.join('_root_.' + n for n in names) if names else '')
        return _SECTION.sub(line, txt) if here else txt
    return hide
