import random
import re

from p2mlib import litre, oaiport


def test_required_literals():
    assert litre.required(r"(?<![\w.'])Set\.equivOfEq(?![\w'])") == 'Set.equivOfEq'
    assert litre.required(r'(?m)^[ \t]*(foo)bar\b') == 'foobar'
    assert litre.required(r'(?:abc)+d') == 'abc'
    assert litre.required(r'(?:abc)*d') == 'd'
    assert litre.required(r'abc?') == 'ab'
    assert litre.required(r'foo|bar') == ''                   # neither is in every match
    assert litre.required(r'(?!foo)x') == 'x'                 # a lookahead says nothing about the match
    assert litre.required(r'(?i)foo') == litre.required('foo', re.I) == ''
    assert litre.required(r'(?i:foo)x') == 'x'
    assert litre.required('') == ''


def test_the_same_results_as_re():
    rng = random.Random(3)
    atoms = ['a', 'b', 'ab', r'\b', '(a)', '(?:ab)+', '(?:ab)*', 'b?', 'a{2}', 'a{0,2}', '(?:a|b)', '(?:ab|ba)', '[ab]',
             '(?=a)', '(?!b)', '(?<=a)', '(?<!b)', '^', '$', '.', r'\n', '(?i:A)', 'B']
    for _ in range(20000):
        p = ''.join(rng.choice(atoms) for _ in range(rng.randint(1, 5)))
        t = ''.join(rng.choice('abAB \n') for _ in range(rng.randint(0, 7)))
        fl = rng.choice([0, re.M, re.I, re.S])
        assert litre.sub(p, 'X', t, flags=fl) == re.sub(p, 'X', t, flags=fl), (p, t)
        assert litre.subn(p, 'X', t, 1, fl) == re.subn(p, 'X', t, count=1, flags=fl)
        assert litre.findall(p, t, fl) == re.findall(p, t, fl)
        assert [m.span() for m in litre.finditer(p, t, fl)] == [m.span() for m in re.finditer(p, t, fl)]
        a, b = litre.search(p, t, fl), re.search(p, t, fl)
        assert (a and a.span()) == (b and b.span())


def test_the_port_rewrites_use_it():
    assert oaiport.re is litre and litre.escape is re.escape and litre.compile is re.compile
