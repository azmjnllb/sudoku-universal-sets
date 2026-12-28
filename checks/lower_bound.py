"""Lower bounds C1(2,3) >= 18 and C1(2,4) >= 39 by exhaustive search. Standard library only.

Usage: python checks/lower_bound.py        (both cases)
       python checks/lower_bound.py 4      (only 2x4 boxes)

A set of hidden cells that contains the difference of two completed grids is not the
complement of a universal set. data/trades_2xb.json lists a few such difference sets, each
with an explicit pair of completed grids. The program
 1. checks every pair (both grids valid, difference non-empty and inside the listed cells),
 2. forms all images of the listed sets under the symmetries of the board used here
    (order of bands, order of the two rows in a band, order of stacks, order of columns in a
    stack), all of which map completed grids to completed grids,
 3. shows that every set of K hidden cells contains one of the images, K = 19 or 26.
Hence at most K-1 cells can be hidden and C1 >= N^2-K+1.
As a control it also runs K-1 and requires that surviving sets are found.

Method of step 3. Each band has two rows, so a hidden set is a tuple of b masks of 4b bits.
Bands may be reordered, so assume sizes p >= q >= r (>= s). Up to symmetry p is the smallest
mask in its orbit, and q is reduced by the stabiliser of p. Sets of masks are Python integers
used as bit sets; `up` closes such a set under adding cells.
This is independent of the C++ programs in supplementary/, which give the same answer.
"""
import itertools, json, sys, time
from pathlib import Path

DATA = Path(__file__).resolve().parent.parent / 'data'


def require(ok, what):
    if not ok:
        raise SystemExit('FAIL: ' + what)


def valid(g, a, b):
    n = a * b
    full = set(range(n))
    return (len(g) == n * n
            and all(set(g[r * n:r * n + n]) == full for r in range(n))
            and all(set(g[c::n]) == full for c in range(n))
            and all({g[(i * a + j) * n + k * b + l] for j in range(a) for l in range(b)} == full
                    for i in range(b) for k in range(a)))


def load(b):
    d = json.loads((DATA / f'trades_2x{b}.json').read_text(encoding='utf8'))
    require((d['a'], d['b']) == (2, b), 'box size')
    out = []
    for t in d['trades']:
        g, h = ([int(x) for x in t[k]] for k in ('grid1', 'grid2'))
        require(valid(g, 2, b) and valid(h, 2, b), 'witness grid is not a completed grid')
        diff = {i for i in range(4 * b * b) if g[i] != h[i]}
        require(diff and diff <= set(t['cells']), 'difference not inside the listed cells')
        out.append(t['cells'])
    return out


class Search:
    def __init__(self, b, trades):
        self.b, n = b, 2 * b
        self.w = w = 2 * n                      # bits per band: 2 rows of n cells
        perms = list(itertools.permutations(range(b)))
        cols = [[x + b * s for x in A] + [x + b * (1 - s) for x in B]
                for A in perms for B in perms for s in (0, 1)]
        # each symmetry of one band as a table for each row half
        self.group = []
        for cp in cols:
            half = [0] * (1 << n)
            for x in range(1, 1 << n):
                low = x & -x
                half[x] = half[x ^ low] | 1 << cp[low.bit_length() - 1]
            self.group.append(half)
        self.n, self.low = n, (1 << n) - 1
        # images of the trades, as tuples of non-empty band masks in every order
        fam = set()
        for cells in trades:
            bands = {}
            for c in cells:
                bands[c // w] = bands.get(c // w, 0) | 1 << c % w
            for half in self.group:
                m = [half[x & self.low] | half[x >> n] << n for x in bands.values()]
                for flips in itertools.product((0, 1), repeat=len(m)):
                    v = [self.flip(x) if f else x for x, f in zip(m, flips)]
                    fam.update(itertools.permutations(v))
        self.images = len(fam)
        size = 1 << w
        self.all = (1 << size) - 1
        # without[i] = set of masks not containing bit i
        self.without = []
        for i in range(w):
            block = (1 << (1 << i)) - 1
            period, x = 2 << i, block
            while period < size:
                x |= x << period
                period *= 2
            self.without.append(x)
        self.by = {k: {} for k in (2, 3, 4)}
        single = 0
        for t in fam:
            if len(t) == 1:
                single |= 1 << t[0]
            else:
                self.by[len(t)].setdefault(t[0], []).append(t[1:])
        self.ok = self.all & ~self.up(single)
        self.size = [0] * (w + 1)
        arr = [bytearray(size // 8) for _ in range(w + 1)]
        for m in range(size):
            arr[m.bit_count()][m >> 3] |= 1 << (m & 7)
        for k in range(w + 1):
            self.size[k] = int.from_bytes(arr[k], 'little') & self.ok
        self.upto = list(itertools.accumulate(self.size, lambda x, y: x | y))
        self.cache = {}

    def flip(self, x):
        return x >> self.n | (x & self.low) << self.n

    def images_of(self, x):
        n, low = self.n, self.low
        for half in self.group:
            y = half[x & low] | half[x >> n] << n
            yield y
            yield self.flip(y)

    def up(self, s):
        for i, m in enumerate(self.without):
            s |= (s & m) << (1 << i)
        return s

    def good(self, p):
        """masks q such that no image using two bands lies in (p, q)"""
        if p not in self.cache:
            s = 0
            for m, rest in self.by[2].items():
                if m & p == m:
                    for t in rest:
                        s |= 1 << t[0]
            self.cache[p] = self.ok & ~self.up(s)
        return self.cache[p]

    def third(self, pairs, q):
        """masks completing an image in three bands; pairs = those with first mask in p"""
        s = 0
        for m, bits in pairs.items():
            if m & q == m:
                s |= bits
        return self.up(s)

    @staticmethod
    def members(s):
        data = s.to_bytes((s.bit_length() + 7) // 8, 'little')
        for i, x in enumerate(data):
            while x:
                yield 8 * i + (x & -x).bit_length() - 1
                x &= x - 1

    def pairs(self, p):
        out = {}
        for m, rest in self.by[3].items():
            if m & p == m:
                for x, y in rest:
                    out[x] = out.get(x, 0) | 1 << y
        return out

    def run(self, K, first=False):
        """number of (p, q) examined and surviving hidden sets of size K"""
        b, found, examined = self.b, [], 0
        for np in range(self.w, (K + b - 1) // b - 1, -1):
            done = set()
            for p in self.members(self.size[np]):
                if p in done:
                    continue
                orbit, stab = set(), []
                for g, y in enumerate(self.images_of(p)):
                    orbit.add(y)
                    if y == p:
                        stab.append(g)
                done |= orbit
                gp, pp = self.good(p), self.pairs(p)
                rest = K - np
                for nq in range(min(np, rest), (rest + b - 2) // (b - 1) - 1, -1):
                    seen = set()
                    for q in self.members(gp & self.size[nq]):
                        if q in seen:
                            continue
                        for g in stab:
                            h = self.group[g // 2]
                            y = h[q & self.low] | h[q >> self.n] << self.n
                            seen.add(self.flip(y) if g % 2 else y)
                        examined += 1
                        left = rest - nq
                        R = gp & self.good(q) & self.upto[min(nq, left)]
                        if not R:
                            continue
                        R &= ~self.third(pp, q)
                        if b == 3:
                            for r in self.members(R & self.size[left]):
                                found.append((p, q, r))
                                if first:
                                    return examined, found
                            continue
                        pq = self.pairs(q)
                        for nr in range(min(nq, left), (left + 1) // 2 - 1, -1):
                            S0 = R & self.size[left - nr]
                            if not S0:
                                continue
                            for r in self.members(R & self.size[nr]):
                                S = S0 & self.good(r)
                                if S:
                                    S &= ~self.third(pp, r) & ~self.third(pq, r)
                                for s in self.members(S):
                                    if any(m & p == m and x & q == x and y & r == y and z & s == z
                                           for m, L in self.by[4].items() for x, y, z in L):
                                        continue
                                    found.append((p, q, r, s))
                                    if first:
                                        return examined, found
        return examined, found


def main(b):
    t0, a = time.time(), 2
    K, N = {3: 19, 4: 26}[b], 2 * b
    trades = load(b)
    s = Search(b, trades)
    print(f'2x{b}: {len(trades)} difference sets with valid grid pairs, {s.images} images', flush=True)
    _, found = s.run(K - 1, first=True)
    require(found, 'control: no surviving set with one cell fewer')
    print(f'2x{b}: control K={K-1}: surviving set found, as expected', flush=True)
    examined, found = s.run(K)
    require(not found, f'surviving set {found[:1]}')
    print(f'2x{b}: every set of {K} hidden cells contains a difference set '
          f'({examined} pairs of bands examined) -> C1(2,{b}) >= {N*N-K+1}  [{time.time()-t0:.0f} s]', flush=True)


if __name__ == '__main__':
    for x in sys.argv[1:] or ('3', '4'):
        require(x in ('3', '4'), 'argument must be 3 or 4')
        main(int(x))
    print('PASS lower bounds')
