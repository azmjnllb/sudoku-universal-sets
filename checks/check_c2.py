"""Check the maximum minimal universal sets stored in data/c2_AxB.json. Standard library only.

For each file: the hidden set has 3N-a-b cells; the visible set is universal because the hidden
cells can be recovered one at a time, each as the last unknown cell of a row, column or box;
every visible cell has a pair of completed grids that differ at that cell and at no other
visible cell. So the visible set is minimal and has N^2-3N+a+b cells.
The matching upper bound for all sizes is Gen.rinne in lean/. This program does not import the
generator in supplementary/.
"""
import json
from pathlib import Path

DATA = Path(__file__).resolve().parent.parent / 'data'
DIGITS = '0123456789abcdefghijklmnopqrstuvwxyz'


def require(ok, what):
    if not ok:
        raise SystemExit('FAIL: ' + what)


def houses(a, b):
    n = a * b
    return ([[r * n + c for c in range(n)] for r in range(n)]
            + [[r * n + c for r in range(n)] for c in range(n)]
            + [[(i * a + j) * n + k * b + l for j in range(a) for l in range(b)]
               for i in range(b) for k in range(a)])


def recoverable(hidden, H):
    left = set(hidden)
    while left:
        single = {t[0] for h in H if len(t := [c for c in h if c in left]) == 1}
        if not single:
            return False
        left -= single
    return True


def main():
    files = sorted(DATA.glob('c2_*.json'))
    require(len(files) == 10, 'expected 10 files')
    for f in files:
        d = json.loads(f.read_text(encoding='utf8'))
        a, b = d['a'], d['b']
        n = a * b
        require(f.name == f'c2_{a}x{b}.json' and min(a, b) >= 2, f.name)
        H, hidden = houses(a, b), set(d['hidden'])
        visible = set(range(n * n)) - hidden
        require(hidden <= set(range(n * n)) and len(hidden) == 3 * n - a - b, 'hidden set')
        require(recoverable(hidden, H), 'recovery order')
        full, seen = set(range(n)), set()
        for w in d['witnesses']:
            g = [DIGITS.index(x) for x in w['grid']]
            values = {g[c] for c in w['swap']}
            require(len(g) == n * n and len(values) == 2, 'witness form')
            x, y = values
            h = list(g)
            for c in w['swap']:
                h[c] = y if g[c] == x else x
            for grid in (g, h):
                require(all({grid[c] for c in u} == full for u in H), 'witness grid not completed')
            diff = {c for c in range(n * n) if g[c] != h[c]}
            require(diff & visible == {w['cell']}, 'witness difference')
            seen.add(w['cell'])
        require(seen == visible, 'a visible cell has no witness')
        require(len(visible) == n * n - 3 * n + a + b, 'size')
        print(f'{a}x{b} boxes, N={n}: minimal universal set of {len(visible)} cells, '
              f'{len(seen)} deletion witnesses OK', flush=True)
    print('PASS C2 data')


if __name__ == '__main__':
    main()
