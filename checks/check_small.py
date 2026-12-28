"""Exhaustive results for the smallest boards. Standard library only.

2x2 boxes (order 4): all 288 completed grids and all 2^16 position sets.
1x3 boxes (Latin squares of order 3): all 12 grids and all 2^9 position sets.
Prints the number of minimal universal sets of each size.
"""
from collections import Counter
from itertools import combinations


def require(ok, what):
    if not ok:
        raise SystemExit('FAIL: ' + what)


def grids(a, b):
    n, g, out = a * b, [], []

    def rec():
        c = len(g)
        if c == n * n:
            out.append(tuple(g))
            return
        r, k = divmod(c, n)
        used = {g[x] for x in range(c)
                if x // n == r or x % n == k or (x // n // a, x % n // b) == (r // a, k // b)}
        for v in range(n):
            if v not in used:
                g.append(v)
                rec()
                g.pop()
    rec()
    return out


def sizes(a, b):
    G, cells = grids(a, b), (a * b) ** 2
    diffs = {sum(1 << i for i in range(cells) if x[i] != y[i]) for x, y in combinations(G, 2)}
    least = []
    for d in sorted(diffs, key=int.bit_count):
        if not any(m & d == m for m in least):
            least.append(d)
    out = Counter()
    for s in range(1 << cells):
        private = 0
        for d in least:
            t = s & d
            if not t:
                break
            if t & (t - 1) == 0:
                private |= t
        else:                       # s meets every difference: universal
            if private == s:        # every cell is needed: minimal
                out[s.bit_count()] += 1
    return len(G), dict(sorted(out.items()))


if __name__ == '__main__':
    r = sizes(2, 2)
    print('2x2 boxes:', r[0], 'grids, minimal universal sets by size', r[1])
    require(r == (288, {5: 32, 6: 224, 7: 128, 8: 32}), '2x2')
    r = sizes(1, 3)
    print('1x3 boxes:', r[0], 'grids, minimal universal sets by size', r[1])
    require(r == (12, {3: 72}), '1x3')
    print('PASS small boards: C1(2,2)=5, C2(2,2)=8, C2(1,3)=3')
