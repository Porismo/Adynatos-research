"""Checks for one batch of the size-35 and length-12 curves, run against a checkout of Adynatos.

From the Adynatos checkout, with its Lean environment:

    lake env python3 -BS ../heldout/size35-length12/check.py . a OUT

Checks the batch against batches.json, recomputes each equation's size and length, searches
for small solutions of the batch and of the open equation, writes the controls once Lean
has checked their witnesses, and runs Lean's own tactics on exactly the compiled statements.
OUT must not exist.
"""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

from build import BATCHES, GROUPS, in_group, length_product, monomials, size

HERE = Path(__file__).resolve().parent
SEARCHED = 5000
BASELINES = ('grind', 'grind +suggestions', 'aesop')


def evaluate(c, y):
    v = 0
    for a in reversed(c):
        v = v * y + a
    return v


def root_ceil(v, k):
    """The least r >= 0 with r**k >= v, for v >= 0."""
    r = int(round(v ** (1 / k)))
    while r ** k < v:
        r += 1
    while r and (r - 1) ** k >= v:
        r -= 1
    return r


def brackets(c):
    """Integers k such that every real root of sum(c[i] y^i) lies in some [k, k+1]."""
    n = len(c) - 1
    if n == 0:
        return set()
    if n == 1:
        return {-c[0] // c[1]}
    lead = abs(c[-1])
    # Fujiwara: every root is at most twice the largest |c_i/c_n|^(1/(n-i)) in absolute value.
    bound = 1 + 2 * max(root_ceil(-(-abs(c[i]) // lead), n - i) for i in range(n))
    inner = brackets([i * c[i] for i in range(1, n + 1)])
    cuts = sorted({min(max(t, -bound), bound) for k in inner for t in (k, k + 1)} | {-bound, bound})
    out = set(inner)  # a turning point lies in [k, k+1], and so may roots beside it
    for lo, hi in zip(cuts, cuts[1:]):
        if hi - lo == 1 and lo in inner:
            continue
        flo, fhi = evaluate(c, lo), evaluate(c, hi)
        if flo == 0:
            out.add(lo)
        if fhi == 0:
            out.add(hi)
        if 0 in (flo, fhi) or (flo < 0) == (fhi < 0):
            continue
        while hi - lo > 1:  # the polynomial is monotone between consecutive cuts
            mid = (lo + hi) // 2
            fmid = evaluate(c, mid)
            if fmid == 0:
                lo = mid
                break
            if (fmid < 0) == (flo < 0):
                lo = mid
            else:
                hi = mid
        out.add(lo)
    return out


def integer_roots(c):
    """Integer roots of sum(c[i] y^i), found exactly."""
    c = list(c)
    while c and c[-1] == 0:
        c.pop()
    if not c:
        raise SystemExit('every y solves the equation')
    return {t for k in brackets(c) for t in (k, k + 1) if evaluate(c, t) == 0}


def checked(key, group, doc):
    """The monomials of one equation, once its size and length fit and no small x solves it."""
    (equation,) = doc['constraints']
    terms = monomials(equation)
    if not in_group(group, terms):
        raise SystemExit(f'{key}: size or length does not fit {group}')
    top = max(b for _, b in terms)
    for x in range(-SEARCHED, SEARCHED + 1):
        c = [sum(v * x ** a for (a, b), v in terms.items() if b == k) for k in range(top + 1)]
        if integer_roots(c):
            raise SystemExit(f'{key}: x={x} has an integer solution')
    return terms


def transcription(docs, names):
    """The batch must be the one batches.json names, and no equation may have a small solution."""
    if list(docs) != [n for g in GROUPS for n in names[g]]:
        raise SystemExit('the cases differ from batches.json')
    sizes, longest = Counter(), 0
    for group in GROUPS:
        for key in names[group]:
            terms = checked(key, group, docs[key])
            sizes[group, size(terms)] += 1
            if group == GROUPS[1]:
                longest = max(longest, length_product(terms))
    h35 = sum(v for (g, _), v in sizes.items() if g == 'h_eq_35')
    rest = sorted(h for (g, h) in sizes if g == 'l_le_12')
    print(f'Transcription: {h35} of size 35, {len(docs) - h35} of size {rest[0]} to {rest[-1]} '
          f'with L at most {longest}, no solution with |x| <= {SEARCHED}', flush=True)
    for key, doc in json.loads((HERE/'open.json').read_text()).items():
        checked(key, GROUPS[1], doc)
        print(f'{key}: length at most 12, no solution with |x| <= {SEARCHED}', flush=True)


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
    parser.add_argument('batch', choices=BATCHES)
    parser.add_argument('out', type=Path, help='fresh directory for controls and baseline results')
    args = parser.parse_args()
    root = args.adynatos.resolve()
    sys.path[:0] = [str(root), str(root/'engine')]
    from benchmark import baseline
    from manifest import prepare, read
    from theorems import checked_cmd, tool, tool_env, write_json, require

    args.out.mkdir()
    original = read(HERE/args.batch/'cases.json')
    names = json.loads((HERE/'batches.json').read_text())['batches'][args.batch]
    transcription(original, names)
    cases = prepare(original)[0]
    total = len(original)
    require(len(set(cases.values())) == total, 'expected distinct statements')
    shifted = controls(original)
    env = tool_env()
    catalogue = next(p for p in (root/'Catalogue.lean', root/'lean/AdynatosCatalogue.lean') if p.exists())
    lines = [s for s in catalogue.read_text().splitlines() if s.startswith('import ')]
    for key, statement in prepare(shifted)[0].items():
        lines.append(f"example : ¬ ({statement}) := fun h => h 1 1 (by decide)")
    with tempfile.TemporaryDirectory() as tmp:
        checked_cmd([tool('lean', env), '--stdin'], tmp, env,
                    input=('\n'.join(lines)+'\n').encode(), stdout=subprocess.PIPE)
    print(f'Lean checked {total} control witnesses', flush=True)
    write_json(args.out/'controls.json', shifted)
    lean = subprocess.run([tool('lean', env), '--version'], env=env, capture_output=True, text=True).stdout.strip()
    commit = subprocess.run(['git', 'rev-parse', 'HEAD'], cwd=root, capture_output=True, text=True).stdout.strip()
    write_json(args.out/'environment.json', dict(
        adynatos=commit, lean=lean, python=platform.python_version(),
        system=f'{platform.system()} {platform.machine()}', cpus=os.cpu_count()))
    results = {}
    for tactic in BASELINES:
        results[tactic] = sorted(baseline(cases, tactic))
        print(f'{tactic} proved {len(results[tactic])} of {total}', flush=True)
    write_json(args.out/'baselines.json', results)


if __name__ == '__main__':
    main()
