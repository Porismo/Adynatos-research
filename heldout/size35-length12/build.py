"""Rebuild the batches of this test from the certificates repository.

    python3 -BS build.py CERTIFICATES            # check batches.json, open.json and every opened batch
    python3 -BS build.py CERTIFICATES --open b   # write b/cases.json, once its protocol is committed

CERTIFICATES is a checkout of https://github.com/II-eugene-II/diophantine-certificates at
the commit that batches.json pins. Only the statement files (Challenge.lean) are read.
"""
import argparse
from collections import Counter
import hashlib
import json
from math import prod
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
COMMIT = '324496580cce50ef2f8ea97b92733c2ea1c454e5'
# The folders of the certificates repository that hold equations Adynatos has not seen.
GROUPS = ('h_eq_35', 'l_le_12')
BATCHES = 'abc'
STATEMENT = re.compile(r'^theorem (E\d+_\d+) : ¬ ∃ x y : ℤ, (.+?) ?= ?0 := by$')
COMMENT = re.compile(r'^-- The equation (.+) = 0 has no integer solutions\.$')
# The one two-variable equation of length at most 12 that is still open: the second
# equation of (25) in arXiv:2610.18916v1. The first is now l_le_12/E4110020521477_2.
OPEN = {'open_length12': '4*y^3+y=x^5+x+1'}


def statement(text):
    """Name and polynomial of a Challenge.lean, read from the theorem and from its comment."""
    lines = text.splitlines()
    theorems = [m for m in map(STATEMENT.match, lines) if m]
    comments = [m for m in map(COMMENT.match, lines) if m]
    if len(theorems) != 1 or len(comments) != 1:
        raise SystemExit('expected one theorem and one comment')
    name, poly = theorems[0].groups()
    if comments[0].group(1).replace(' ', '') != poly.replace(' ', ''):
        raise SystemExit(f'{name}: the theorem and its comment differ')
    rest = [s for s in lines if s.strip() and not s.startswith(('import ', '--', 'theorem '))]
    if rest != ['  sorry']:
        raise SystemExit(f'{name}: unexpected lines')
    return name, poly.replace(' ', '')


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
    """The paper's size h: the sum of |a_i| 2^(d_i) over the monomials."""
    return sum(abs(c) * 2 ** (a + b) for (a, b), c in terms.items())


def length_product(terms):
    """The paper's L: the product of |a_i| 2^(d_i). The length l is its logarithm to base 2."""
    return prod(abs(c) * 2 ** (a + b) for (a, b), c in terms.items())


def in_group(group, terms):
    if group == 'h_eq_35':
        return size(terms) == 35
    return size(terms) > 35 and length_product(terms) <= 2 ** 12


def declaration(equation):
    return dict(version=1, unknowns=dict(x='integer', y='integer'),
                constraints=[equation], goal=dict(impossible=True))


def pool(root):
    """{group: {name: equation}} for the two unseen folders."""
    out = {}
    for group in GROUPS:
        out[group] = {}
        for file in sorted((root/group).glob('*/Challenge.lean')):
            name, poly = statement(file.read_text())
            if name != file.parent.name:
                raise SystemExit(f'{file}: the theorem is named {name}')
            if not in_group(group, monomials(poly + '=0')):
                raise SystemExit(f'{name}: size or length does not fit {group}')
            out[group][name] = poly + '=0'
    return out


def split(names):
    """Deal the names of one group to the batches in the order of their SHA-256 digests."""
    order = sorted(names, key=lambda n: hashlib.sha256(n.encode()).hexdigest())
    return {b: sorted(order[i::len(BATCHES)]) for i, b in enumerate(BATCHES)}


def batches(equations):
    dealt = {group: split(names) for group, names in equations.items()}
    return {b: {group: dealt[group][b] for group in GROUPS} for b in BATCHES}


def cases(equations, names):
    return {n: declaration(equations[g][n]) for g in GROUPS for n in names[g]}


def dump(path, data):
    path.write_text(json.dumps(data, indent=1, ensure_ascii=False) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('certificates', type=Path, help='a checkout of the certificates repository')
    parser.add_argument('--open', choices=BATCHES, help='write the cases of this batch')
    parser.add_argument('--init', action='store_true', help='write batches.json')
    args = parser.parse_args()
    head = subprocess.run(['git', 'rev-parse', 'HEAD'], cwd=args.certificates,
                          capture_output=True, text=True).stdout.strip()
    if head != COMMIT:
        raise SystemExit(f'expected the certificates repository at {COMMIT}')
    equations = pool(args.certificates)
    dealt = batches(equations)
    record = dict(source='https://github.com/II-eugene-II/diophantine-certificates',
                  commit=COMMIT, batches=dealt)
    still_open = {name: declaration(equation) for name, equation in OPEN.items()}
    known = {tuple(sorted(monomials(e).items())) for names in equations.values() for e in names.values()}
    if any(tuple(sorted(monomials(e).items())) in known for e in OPEN.values()):
        raise SystemExit('the open equation is among the settled ones')
    if args.init:
        dump(HERE/'batches.json', record)
        dump(HERE/'open.json', still_open)
    if json.loads((HERE/'batches.json').read_text()) != record:
        raise SystemExit('batches.json differs from the certificates repository')
    if json.loads((HERE/'open.json').read_text()) != still_open:
        raise SystemExit('open.json differs')
    if args.open:
        (HERE/args.open).mkdir(exist_ok=True)
        dump(HERE/args.open/'cases.json', cases(equations, dealt[args.open]))
    opened = [b for b in BATCHES if (HERE/b/'cases.json').exists()]
    for b in opened:
        if json.loads((HERE/b/'cases.json').read_text()) != cases(equations, dealt[b]):
            raise SystemExit(f'{b}/cases.json differs from the certificates repository')
    counts = {b: {g: len(v) for g, v in dealt[b].items()} for b in BATCHES}
    print(f'Batches {counts}; opened: {", ".join(opened) or "none"}')


if __name__ == '__main__':
    main()
