"""Check the universal sets in data/c1_patterns.json. Standard library only.

family "general" (2 <= a,b <= 7): size N^2-3N+a+b-m(a-1)(b-1), m = min(a,b). Universality is
checked with three rules, each valid in every completed grid:
 - the last hidden cell of a row, column or box is determined;
 - if no row or column through a hidden cell of a box has a hidden cell outside that box, then
   the row and the column of each symbol missing from the box are determined from outside,
   so all hidden cells of the box are determined.
family "two-row" (a = 2, 3 <= b <= 10): size (b-1)(4b-3). Here only the shape and the size are
checked. Universality is theorem Gen.c1two in lean/ (all b >= 3), and
supplementary/02_C1/c1_two.py tests small b with a SAT solver.
"""
import json
from pathlib import Path

DATA = Path(__file__).resolve().parent.parent / 'data'


def require(ok, what):
    if not ok:
        raise SystemExit('FAIL: ' + what)


def determined(hidden, a, b):
    n, left = a * b, set(hidden)
    keys = lambda c: (('r', c // n), ('c', c % n), ('b', c // n // a, c % n // b))
    while left:
        by = {}
        for c in left:
            for k in keys(c):
                by.setdefault(k, set()).add(c)
        step = {next(iter(s)) for s in by.values() if len(s) == 1}
        if not step:
            step = next((s for k, s in by.items() if k[0] == 'b'
                         and all(by[r] <= s and by[c] <= s for x in s for r, c, _ in [keys(x)])), None)
        if not step:
            return False
        left -= step
    return True


def two_row(b):
    """hidden cells of PROOF.md section 7, as (band, row in band, stack, column in stack)"""
    T = {(0, j, 0, l) for j in (0, 1) for l in range(b)} | {(0, 0, 1, 0)}
    for i in range(1, b - 1):
        T |= {(i, j, 1, l) for j in (0, 1) for l in (i, i + 1)} | {(i, 0, 0, 0)}
    T |= {(1, 0, 1, 0), (1, 1, 1, 0)}
    T |= {(b - 1, 0, 0, 0), (b - 1, 1, 0, 1), (b - 1, 0, 1, 1), (b - 1, 1, 1, b - 1)}
    return {(2 * i + j) * 2 * b + k * b + l for i, j, k, l in T}


def main():
    count = {'general': set(), 'two-row': set()}
    for d in json.loads((DATA / 'c1_patterns.json').read_text(encoding='utf8')):
        a, b, hidden = d['a'], d['b'], set(d['hidden'])
        n = a * b
        require(len(hidden) == len(d['hidden']) and hidden <= set(range(n * n)), 'cells')
        size = n * n - len(hidden)
        require(size == d['visible'], 'size field')
        if d['family'] == 'general':
            require(size == n*n - 3*n + a + b - min(a, b)*(a-1)*(b-1), 'size formula')
            require(determined(hidden, a, b), 'not determined')
        else:
            require(a == 2 and size == (b - 1) * (4 * b - 3), 'size formula')
            require(hidden == two_row(b), 'shape')
        count[d['family']].add((a, b))
    require(len(count['general']) == 36 and len(count['two-row']) == 8, 'number of patterns')
    print('general family: 36 patterns, universal, sizes OK')
    print('two-row family: 8 patterns, shape and sizes OK (universality: Gen.c1two)')
    print('PASS C1 upper-bound data')


if __name__ == '__main__':
    main()
