"""Checks for the thirty open curves, run against a checkout of Adynatos.

From the Adynatos checkout, with its Lean environment:

    lake env python3 -BS ../heldout/open34/check.py . OUT

Checks the transcription of Table 1, writes the 30 controls once Lean has
checked their witnesses, and runs Lean's own tactics on exactly the compiled
statements. OUT must not exist.
"""
import argparse
from collections import Counter
import math
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
# Table 1 of Grechuk and Go, arXiv:2610.18916v1: equations by size.
SIZES = {32: 4, 33: 5, 34: 21}
SEARCHED = 5000
BASELINES = ('grind', 'grind +suggestions', 'aesop')


def monomials(equation):
    """Coefficients of x^a y^b in lhs - rhs, for the declaration grammar used here."""
    out = Counter()
    for side, sign in zip(equation.split('='), (1, -1)):
        for term in filter(None, side.replace('-', '+-').split('+')):
            c, a, b = 1, 0, 0
            for factor in term.split('*'):
                if factor.startswith('-'):
                    c, factor = -c, factor[1:]
                if factor.startswith('x'):
                    a += int(factor[2:]) if '^' in factor else 1
                elif factor.startswith('y'):
                    b += int(factor[2:]) if '^' in factor else 1
                elif factor:
                    c *= int(factor)
            out[(a, b)] += sign * c
    return {k: v for k, v in out.items() if v}


def size(terms):
    """The paper's size: the sum of |a_i| 2^(d_i) over the monomials."""
    return sum(abs(c) * 2 ** (a + b) for (a, b), c in terms.items())


def integer_roots(c):
    """Integer roots of y^3 + c[2] y^2 + c[1] y + c[0], found exactly."""
    f = lambda y: ((y + c[2]) * y + c[1]) * y + c[0]
    bound = 1 + max(map(abs, c))
    cuts = [-bound, bound]
    disc = 4 * c[2] ** 2 - 12 * c[1]
    if disc > 0:
        r = math.isqrt(disc)
        for num in (-2 * c[2] - r, -2 * c[2] + r):
            cuts += [num // 6 - 1, num // 6, num // 6 + 1]
    cuts = sorted({min(max(t, -bound), bound) for t in cuts})
    roots = {y for y in cuts if f(y) == 0}
    for lo, hi in zip(cuts, cuts[1:]):
        flo, fhi = f(lo), f(hi)
        if 0 in (flo, fhi) or (flo < 0) == (fhi < 0):
            continue
        while hi - lo > 1:  # f is monotone between consecutive cuts
            mid = (lo + hi) // 2
            if f(mid) == 0:
                roots.add(mid)
                break
            if (f(mid) < 0) == (flo < 0):
                lo, flo = mid, f(mid)
            else:
                hi = mid
    return roots


def transcription(docs):
    """The sizes must match Table 1, and no equation may have a small solution."""
    sizes = Counter()
    for key, doc in docs.items():
        (equation,) = doc['constraints']
        terms = monomials(equation)
        if terms.get((0, 3)) != 1 or max(b for _, b in terms) != 3:
            raise SystemExit(f'{key}: expected a monic cubic in y')
        sizes[size(terms)] += 1
        for x in range(-SEARCHED, SEARCHED + 1):
            c = [sum(v * x ** a for (a, b), v in terms.items() if b == k) for k in range(3)]
            if integer_roots(c):
                raise SystemExit(f'{key}: x={x} has an integer solution')
    if dict(sizes) != SIZES:
        raise SystemExit(f'sizes {dict(sizes)} differ from Table 1')
    print(f'Transcription: sizes {dict(sorted(sizes.items()))}, no solution with |x| <= {SEARCHED}', flush=True)


def controls(docs):
    """Shift the constant term so that x = y = 1 solves the equation."""
    batch = {}
    for key, doc in docs.items():
        equation, *rest = doc['constraints']
        lhs, rhs = equation.split('=')
        delta = f'({lhs})-({rhs})'
        at_one = re.sub(r'\b[xy]\b', '1', delta)
        batch[key] = dict(doc, constraints=[f'{delta}={at_one}', *rest])
    return batch


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('adynatos', type=Path, help='a checkout of Porismo/Adynatos at the pinned commit')
    parser.add_argument('out', type=Path, help='fresh directory for controls and baseline results')
    args = parser.parse_args()
    root = args.adynatos.resolve()
    sys.path[:0] = [str(root), str(root/'engine')]
    from benchmark import baseline
    from manifest import prepare, read
    from theorems import checked_cmd, tool, tool_env, write_json, require

    args.out.mkdir()
    original = read(HERE/'cases.json')
    transcription(original)
    cases = prepare(original)[0]
    require(len(set(cases.values())) == 30, 'expected 30 distinct statements')
    shifted = controls(original)
    env = tool_env()
    catalogue = next(p for p in (root/'Catalogue.lean', root/'lean/AdynatosCatalogue.lean') if p.exists())
    lines = [s for s in catalogue.read_text().splitlines() if s.startswith('import ')]
    for key, statement in prepare(shifted)[0].items():
        lines.append(f"example : ¬ ({statement}) := fun h => h 1 1 (by decide)")
    with tempfile.TemporaryDirectory() as tmp:
        checked_cmd([tool('lean', env), '--stdin'], tmp, env,
                    input=('\n'.join(lines)+'\n').encode(), stdout=subprocess.PIPE)
    print('Lean checked 30 control witnesses', flush=True)
    write_json(args.out/'controls.json', shifted)
    lean = subprocess.run([tool('lean', env), '--version'], env=env, capture_output=True, text=True).stdout.strip()
    commit = subprocess.run(['git', 'rev-parse', 'HEAD'], cwd=root, capture_output=True, text=True).stdout.strip()
    write_json(args.out/'environment.json', dict(
        adynatos=commit, lean=lean, python=platform.python_version(),
        system=f'{platform.system()} {platform.machine()}', cpus=os.cpu_count()))
    results = {}
    for tactic in BASELINES:
        results[tactic] = sorted(baseline(cases, tactic))
        print(f'{tactic} proved {len(results[tactic])} of 30', flush=True)
    write_json(args.out/'baselines.json', results)


if __name__ == '__main__':
    main()
