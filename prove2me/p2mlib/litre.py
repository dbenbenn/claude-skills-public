"""`re` for code that runs hundreds of patterns over whole files, most of which match nothing: the module-level
functions first look for a literal every match must contain (read off the parsed pattern), and scan only a text
that has it. Results are those of `re`. The port's rewrites spent half their time scanning for lemma names that were
not there (q844: 9 minutes, 2026-12-23). Everything else (compile, escape, flags, …) is `re`'s own; so are
compiled patterns."""
import functools
import re
from re import *                                              # noqa: F401,F403
from re import _parser


@functools.lru_cache(4096)
def required(pattern, flags=0):
    """The longest literal that every match of `pattern` contains, or '' when there is none to be sure of."""
    tree = _parser.parse(pattern, flags)
    if (tree.state.flags | flags) & re.IGNORECASE:
        return ''
    runs, run = [], []

    def end():
        runs.append(''.join(run))
        run.clear()

    def walk(items):
        for op, arg in items:
            op = str(op)
            if op == 'LITERAL':
                run.append(chr(arg))
            elif op == 'SUBPATTERN':
                if arg[1] & re.IGNORECASE:
                    end()
                else:
                    walk(arg[3])
            elif op in ('MAX_REPEAT', 'MIN_REPEAT', 'POSSESSIVE_REPEAT') and arg[0] >= 1:
                end()
                walk(arg[2])                                  # it occurs at least once
                end()
            elif op != 'AT':                                  # AT: a position, it consumes nothing
                end()
    walk(tree)
    end()
    return max(runs, key=len)


def _absent(pattern, string, flags):
    return isinstance(pattern, str) and isinstance(string, str) and required(pattern, int(flags)) not in string


def sub(pattern, repl, string, count=0, flags=0):
    return string if _absent(pattern, string, flags) else re.sub(pattern, repl, string, count=count, flags=flags)


def subn(pattern, repl, string, count=0, flags=0):
    return (string, 0) if _absent(pattern, string, flags) else re.subn(pattern, repl, string, count=count, flags=flags)


def search(pattern, string, flags=0):
    return None if _absent(pattern, string, flags) else re.search(pattern, string, flags)


def finditer(pattern, string, flags=0):
    return iter(()) if _absent(pattern, string, flags) else re.finditer(pattern, string, flags)


def findall(pattern, string, flags=0):
    return [] if _absent(pattern, string, flags) else re.findall(pattern, string, flags)
