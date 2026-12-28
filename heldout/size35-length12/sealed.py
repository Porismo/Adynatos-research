"""Find the equations of this test in other places, so that a sealed batch stays sealed.

    python3 -BS sealed.py CERTIFICATES --equation '2*y^3-y=x^4-4'   # is a made-up equation one of the 180?
    python3 -BS sealed.py CERTIFICATES --files REPOSITORY          # which of the 180 do its tracked files state?
    python3 -BS sealed.py CERTIFICATES --images ADYNATOS PLACE...   # which of the 180 are images of what is stated there?

CERTIFICATES is the checkout that build.py reads. A place is a file, or a git repository,
which stands for its tracked text files. Two polynomials count as one equation when they
differ by an overall sign, by x -> -x or y -> -y, or by the roles of the two variables.
Only names and batches are printed, never an equation.

Both searches read what they can parse: mappings from monomials to integers, as the engine
and its tests write polynomials, and equations in two variables written with ^ and * or as
TeX. They are searches, not proofs that nothing else is there.

--images takes a checkout of Adynatos with the composer. It builds every image of each
polynomial stated in the places under at most compose.DEPTH reductions, whether or not a
method reads it, and reports the images that are another of the 180.
"""
import argparse
import ast
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))  # build.py, also under python3 -I
from build import batches, monomials, pool

SUFFIXES = {'.py', '.md', '.json', '.lean', '.txt', '.toml', '.yaml', '.yml', '.cff', '.sh', '.log'}
MAPPING = re.compile(r'\{[^{}]{3,600}\}')
SIDES = re.compile(r'([0-9A-Za-z_^*+\-() ]+)=([0-9A-Za-z_^*+\-() ]+)')
TOKEN = re.compile(r'\s*(\d+|[A-Za-z_][A-Za-z_0-9]*|[-+*^()])')


def variants(terms):
    """The writings of one equation: both signs, both mirrors of each variable, both roles."""
    out = set()
    for swap in (False, True):
        for sx in (1, -1):
            for sy in (1, -1):
                for s in (1, -1):
                    out.add(tuple(sorted(((b, a) if swap else (a, b), s * c * sx ** a * sy ** b)
                                         for (a, b), c in terms.items())))
    return out


def dealt(certificates):
    """{writing: name} for every writing of the 180, and {name: batch}."""
    equations = pool(certificates)
    where = {n: b for b, groups in batches(equations).items() for names in groups.values() for n in names}
    index = {}
    for names in equations.values():
        for name, equation in names.items():
            for writing in variants(monomials(equation)):
                if index.setdefault(writing, name) != name:
                    raise SystemExit(f'{name} and {index[writing]} are one equation')
    return index, where


def key(terms):
    return tuple(sorted((k, c) for k, c in terms.items() if c))


class Parser:
    """Polynomials from text. With `letters`, every letter is a variable and juxtaposition multiplies."""

    def __init__(self, text, letters):
        text = text.strip()
        self.tokens, at = [], 0
        while at < len(text):
            m = TOKEN.match(text, at)
            if not m:
                raise ValueError
            token, at = m.group(1), m.end()
            self.tokens += list(token) if letters and token[0].isalpha() else [token]
        if letters and any(t[0] == '_' for t in self.tokens):
            raise ValueError
        self.letters, self.at = letters, 0

    def peek(self):
        return self.tokens[self.at] if self.at < len(self.tokens) else None

    def take(self):
        self.at += 1
        return self.tokens[self.at - 1]

    def all(self):
        value = self.sum()
        if self.peek() is not None:
            raise ValueError
        return value

    def sum(self):
        total = self.product()
        while self.peek() in ('+', '-'):
            sign = 1 if self.take() == '+' else -1
            for term, c in self.product().items():
                total[term] = total.get(term, 0) + sign * c
        return total

    def product(self):
        value = self.power()
        while self.peek() == '*' or (self.letters and self.peek() not in (None, '+', '-', ')', '^')):
            if self.peek() == '*':
                self.take()
            value = multiply(value, self.power())
        return value

    def power(self):
        token = self.take() if self.peek() is not None else None
        if token == '-':
            return {term: -c for term, c in self.power().items()}
        if token == '+':
            return self.power()
        if token == '(':
            value = self.sum()
            if self.take() != ')':
                raise ValueError
        elif token is not None and token.isdigit():
            value = {(): int(token)}
        elif token is not None and (token[0].isalpha() or token[0] == '_'):
            value = {((token, 1),): 1}
        else:
            raise ValueError
        if self.peek() == '^':
            self.take()
            exponent = self.take() if self.peek() is not None else ''
            if not exponent.isdigit() or int(exponent) > 12:
                raise ValueError
            result = {(): 1}
            for _ in range(int(exponent)):
                result = multiply(result, value)
            value = result
        return value


def multiply(p, q):
    out = {}
    for s, c in p.items():
        for t, d in q.items():
            powers = dict(s)
            for v, k in t:
                powers[v] = powers.get(v, 0) + k
            term = tuple(sorted(powers.items()))
            out[term] = out.get(term, 0) + c * d
            if len(out) > 400:
                raise ValueError
    return out


def side(text, letters, left):
    """The longest polynomial at the end of the left side, or at the start of the right one.

    A bracket that opens before the equation and closes after it is dropped."""
    words = text.split()
    for cut in range(min(len(words), 16)):
        part = ' '.join(words[cut:] if left else words[:len(words) - cut])
        depth = part.count('(') - part.count(')')
        while left and depth > 0 and part.startswith('('):
            part, depth = part[1:].lstrip(), depth - 1
        while not left and depth < 0 and part.endswith(')'):
            part, depth = part[:-1].rstrip(), depth + 1
        try:
            return Parser(part, letters).all()
        except (ValueError, IndexError):
            continue
    return None


def two_variables(poly):
    """{(a, b): c} for a polynomial in exactly two variables, or None."""
    names = sorted({v for term in poly for v, _ in term})
    if len(names) != 2:
        return None
    out = {}
    for term, c in poly.items():
        powers = dict(term)
        out[powers.get(names[0], 0), powers.get(names[1], 0)] = c
    return out


def equation(text):
    """The polynomials lhs - rhs that a written equation may mean."""
    lhs, _, rhs = text.partition('=')
    for letters in (False, True):
        left, right = side(lhs, letters, True), side(rhs, letters, False)
        if left is None or right is None:
            continue
        for term, c in right.items():
            left[term] = left.get(term, 0) - c
        terms = two_variables(left)
        if terms:
            yield terms


def stated(text):
    """Every two-variable polynomial that a text states in a form this script reads."""
    for m in MAPPING.finditer(text):
        try:
            found = ast.literal_eval(m.group(0))
        except (ValueError, SyntaxError, MemoryError, RecursionError):
            continue
        if not isinstance(found, dict) or not all(type(c) is int for c in found.values()):
            continue
        if all(isinstance(k, str) and (k.isalpha() or not k) for k in found):
            names = sorted({v for k in found for v in k})
            if len(names) == 2:
                yield {(k.count(names[0]), k.count(names[1])): c for k, c in found.items()}
        elif all(isinstance(k, tuple) and len(k) == 2 and all(type(i) is int and i >= 0 for i in k) for k in found):
            yield found
    flat = re.sub(r'\s*:\s*ℤ', '', text).replace('−', '-').replace('\\cdot', '*').replace('·', '*')
    flat = re.sub(r'[${}]|\\[,;!]|\\left|\\right', '', flat)
    for m in SIDES.finditer(flat):
        if '^' in m.group(0) or '*' in m.group(0):
            yield from equation(m.group(0))


def texts(place, skip=()):
    """(name, text) for a file, or for each tracked text file of a repository."""
    if place.is_file():
        yield place.name, place.read_text(errors='replace')
        return
    tracked = subprocess.run(['git', 'ls-files', '-z'], cwd=place, check=True,
                             stdout=subprocess.PIPE).stdout.decode().split('\0')
    for name in filter(None, tracked):
        path = place/name
        if (path.suffix in SUFFIXES and not name.startswith(tuple(skip)) and path.is_file()
                and path.stat().st_size <= 4_000_000):
            yield name, path.read_text(errors='replace')


def report(found, where):
    for name in sorted(found, key=lambda n: (where[n], n)):
        places = sorted(found[name])
        more = f' and {len(places) - 4} more' if len(places) > 4 else ''
        print(f'batch {where[name]}: {name} in ' + ', '.join(places[:4]) + more)
    if not found:
        print('none')


def images(poly, compose):
    """Every image of a polynomial under at most compose.DEPTH reductions, read by a method or not."""
    seen, frontier = {compose.shape(poly)}, [poly]
    for _ in range(compose.DEPTH):
        following = []
        for image in frontier:
            for step in compose.images(image, False):
                if compose.shape(step['image']) not in seen:
                    seen.add(compose.shape(step['image']))
                    following.append(step['image'])
                    yield step['image']
        frontier = following


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('certificates', type=Path, help='a checkout of the certificates repository')
    parser.add_argument('--equation', action='append', default=[], help='a made-up equation in x and y')
    parser.add_argument('--files', type=Path, help='a git repository whose tracked text files are read')
    parser.add_argument('--images', nargs='+', type=Path, metavar='PLACE',
                        help='a checkout of Adynatos, then files or repositories')
    parser.add_argument('--skip', action='append', default=[], help='a path prefix to leave out of a repository')
    args = parser.parse_args()
    index, where = dealt(args.certificates)
    for written in args.equation:
        names = {index[key(terms)] for terms in stated(written) if key(terms) in index}
        print(written + ': ' + (', '.join(f'{n} of batch {where[n]}' for n in sorted(names)) or 'not one of the 180'))
    if args.files:
        found, read = {}, 0
        for name, text in texts(args.files, args.skip):
            for terms in stated(text):
                read += 1
                if key(terms) in index:
                    found.setdefault(index[key(terms)], set()).add(name)
        print(f'{read} polynomials read in {args.files.resolve().name}. Of the 180 they state:')
        report(found, where)
    if args.images:
        root, *places = (p.resolve() for p in args.images)
        sys.path[:0] = [str(root), str(root/'engine')]
        import compose
        found, built, sources = {}, 0, set()
        for place in places:
            for name, text in texts(place, args.skip):
                for terms in stated(text):
                    poly = {'a' * a + 'b' * b: c for (a, b), c in terms.items() if c}
                    if not poly or compose.shape(poly) in sources:
                        continue
                    sources.add(compose.shape(poly))
                    for image in images(poly, compose):
                        built += 1
                        hit = index.get(key({(m.count('a'), m.count('b')): c for m, c in image.items()}))
                        if hit and hit != index.get(key(terms)):
                            found.setdefault(hit, set()).add(f'an image of a polynomial in {name}')
        print(f'{built} images built from {len(sources)} polynomials. Of the 180 they reach:')
        report(found, where)


if __name__ == '__main__':
    main()
