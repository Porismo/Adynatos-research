"""The tables of one run of a batch, read from its outputs.

From the Adynatos checkout that made the run:

    python3 -BS ../heldout/size35-length12/results.py . b ../heldout/size35-length12/b/run

Prints, as Markdown, the counts by group and by what the quadratic identity search reads,
the counts by the way each proof was found, and one row for each equation: its result, the
chain of reductions if its proof has one, the identity H*T = U^2 + d*V^2 that the search
found, and the result of its control. Equations named after the run folder are left out of
the counts and marked in the rows.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))  # build.py, also under python3 -I
from build import BATCHES, GROUPS, monomials, size

GROUP = {'h_eq_35': 'Size 35', 'l_le_12': 'Length at most 12'}
ROUTES = ('as written', 'mirror', 'scaling', 'scaling and mirror')


def text(poly, x, y, shown):
    """A polynomial of the search, with the terms in the cubic variable y first."""
    out = ''
    for term, c in sorted(poly.items(), key=lambda tc: (-tc[0].count(y), -tc[0].count(x))):
        factors = [shown[v] if term.count(v) == 1 else f'{shown[v]}^{term.count(v)}'
                   for v in (x, y) if term.count(v)]
        body = '*'.join(([str(abs(c))] if abs(c) != 1 or not factors else []) + factors)
        out += ('-' if c < 0 else '+' if out else '') + body
    return out


def moved(name, factor):
    """The substitution V = factor*v, as TeX."""
    return f'${name.upper()}={"-" if factor < 0 else ""}{abs(factor) if abs(factor) != 1 else ""}{name}$'


def route(factors):
    """The name of a chain from the factors of its substitutions."""
    scaled, mirrored = any(abs(f) != 1 for f in factors), any(f < 0 for f in factors)
    return 'scaling and mirror' if scaled and mirrored else 'scaling' if scaled else 'mirror'


def identity(seed, shown):
    """What a seed found: H, d and the number of candidates of an identity or of a pair of them."""
    if seed.get('method') != 'quadratic_identity':
        return f'by `{seed.get("method")}`', '', ''
    plan = seed['plan']
    parts = [plan['first'], plan['second']] if plan.get('cover') else [plan]
    return (' and '.join(f'`{text(p["H"], plan["x"], plan["y"], shown)}`' for p in parts),
            ' and '.join(str(p['d']) for p in parts), f'{plan["tried"]:,}')


def reading(poly, compose, curve):
    """How the search reads a polynomial: 'as written', the factors of a chain of reductions, or None."""
    if curve(poly):
        return 'as written'
    seen = {compose.shape(poly)}
    frontier = [(poly, {})]
    for _ in range(compose.DEPTH):
        following = []
        for image, factors in frontier:
            for step in compose.images(image, bool(curve(image))):
                if compose.shape(step['image']) in seen:
                    continue
                seen.add(compose.shape(step['image']))
                v = step['variable']
                chain = dict(factors, **{v: factors.get(v, 1) * step['factor']})
                if curve(step['image']):
                    return chain
                following.append((step['image'], chain))
        frontier = following
    return None


def proof(seed):
    """The way a proof was found, its chain, and what the search found in the variables of its image."""
    shown = {v: 'xy'[i] for v, i in zip(seed.get('variables', ''), seed.get('args', ()))}
    if seed.get('method') != 'compose':
        return ('as written', '—') + identity(seed, shown)
    plan = seed['plan']
    inner, image, chain, factors = plan['seed'], {}, [], []
    for own, argument in zip(inner['variables'], plan['arguments']):
        ((letter, factor),) = argument.items()
        image[own] = shown[letter] if factor == 1 else shown[letter].upper()
        if factor != 1:
            chain.append(moved(shown[letter], factor))
            factors.append(factor)
    return (route(factors), ', '.join(chain)) + identity(inner, image)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('adynatos', type=Path, help='the checkout of Porismo/Adynatos that made the run')
    parser.add_argument('batch', choices=BATCHES)
    parser.add_argument('run', type=Path, help='the folder the run wrote')
    parser.add_argument('apart', nargs='*', help='equations to leave out of the counts')
    args = parser.parse_args()
    root = args.adynatos.resolve()
    sys.path[:0] = [str(root), str(root/'engine')]
    import compose
    from quadratic_identity import curve

    load = lambda path: json.loads(path.read_text())
    cases = load(HERE/args.batch/'cases.json')
    names = load(HERE/'batches.json')['batches'][args.batch]
    audit = load(args.run/'proofs'/'audit.json')
    controls = load(args.run/'controls'/'audit.json')['results']
    if not list(audit['results']) == list(controls) == list(cases) == [n for g in GROUPS for n in names[g]]:
        raise SystemExit('the run is not of this batch')
    if set(args.apart) - set(cases):
        raise SystemExit('an equation to leave out is not of this batch')

    rows, inputs, ways = [], Counter(), Counter()
    for group in GROUPS:
        for key in names[group]:
            (equation,) = cases[key]['constraints']
            terms = monomials(equation)
            read = reading({'a' * a + 'b' * b: c for (a, b), c in terms.items()}, compose, curve)
            if read is None:
                degrees = [max(k[i] for k in terms) for i in (0, 1)]
                read = kind = f'No: degree {degrees[0]} in $x$ and {degrees[1]} in $y$'
            elif read == 'as written':
                read, kind = 'as written', 'As written'
            else:
                kind = 'After a ' + route(read.values())
                read = 'after ' + ', '.join(moved('xy'['ab'.index(v)], f) for v, f in sorted(read.items()))
            result = audit['results'][key]
            proved = result['status'] == 'PROVED'
            way, chain, H, d, tried = proof(result['seed']) if proved else ('', '', '—', '', '')
            if key not in args.apart:
                inputs[group, kind] += 1
                inputs[group, kind, 'proved'] += proved
                ways[group, way] += proved
            rows.append((key, equation, size(terms), read, '**PROVED**' if proved else result['status'],
                         chain, H, d, tried, controls[key]['status']))

    scored = [row for row in rows if row[0] not in args.apart]
    print(f'{sum(row[4] == "**PROVED**" for row in scored)} of {len(scored)} proved, '
          f'{sum(row[9] != "UNKNOWN" for row in rows)} of {len(rows)} controls not UNKNOWN, '
          f'Lean {audit["lean"]}, Nanoda {audit["nanoda"]}\n')
    print('| Group | The search reads it | Equations | Proved |\n|---|---|---:|---:|')
    for group in GROUPS:
        for kind in sorted(k[1] for k in inputs if k[0] == group and len(k) == 2):
            print(f'| {GROUP[group]} | {kind} | {inputs[group, kind]} | {inputs[group, kind, "proved"]} |')
    print('\n| Group | Proved | ' + ' | '.join(way.capitalize() for way in ROUTES) + ' |\n|---|---:|' + '---:|' * len(ROUTES))
    for group in GROUPS:
        found = [ways[group, way] for way in ROUTES]
        print(f'| {GROUP[group]} | {sum(found)} | ' + ' | '.join(map(str, found)) + ' |')
    print('\n| Equation | As the certificates repository writes it | Size | The search reads it | Adynatos '
          '| Chain | $H$ | $d$ | Candidates | Control |\n|---|---|---:|---|---|---|---|---:|---:|---|')
    for key, equation, *rest in rows:
        apart = ', apart' if key in args.apart else ''
        print(f'| `{key}`{apart} | `{equation}` | ' + ' | '.join(map(str, rest)) + ' |')


if __name__ == '__main__':
    main()
