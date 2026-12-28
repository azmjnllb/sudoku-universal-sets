#!/usr/bin/env python3
"""りんね予想 C2(a,b)=N^2-3N+a+b (a,b>=2) の構成を、証明どおりに組み立てて検査する。
行=(帯i,j) 帯i<b, j<a / 列=(縦帯k,l) k<a, l<b / 箱=(i,k)。外部ライブラリ不要。
使い方: python3 rinne_construct.py [a b]"""
import sys
sys.setrecursionlimit(100000)

# ---------- Koenig: 二部グラフの辺彩色・マッチング ----------
def match_cover(adj, forced=None, must=()):
    """adj: 左->右リスト。左を全部飽和するマッチング。forced は固定する辺 {左:右}。"""
    forced = forced or {}
    ml = dict(forced); mr = {v: u for u, v in forced.items()}
    assert len(mr) == len(ml)
    fixed = set(forced)
    def aug(u, seen):
        for v in adj[u]:
            if v in seen: continue
            seen.add(v)
            w = mr.get(v)
            if w in fixed: continue
            if w is None or aug(w, seen):
                ml[u] = v; mr[v] = u; return True
        return False
    for u in adj:
        if u not in ml: assert aug(u, set()), "Hall 条件が破れた"
    return ml

def edge_color(edges, delta):
    """最大次数<=deltaの二部グラフの辺(u,v)をdelta色で適正彩色 (Kempe鎖)。"""
    cu, cv, col = {}, {}, {}
    for e in edges:
        u, v = e
        A = cu.setdefault(u, {}); B = cv.setdefault(v, {})
        p = next(c for c in range(delta) if c not in A)
        q = next(c for c in range(delta) if c not in B)
        if p != q:                      # v から p,q 交互路を反転して v で p を空ける
            path = []; side = 'v'; x = v; c = p
            while True:
                tab = cv if side == 'v' else cu
                f = tab[x].get(c)
                if f is None: break
                path.append((f, c)); x = f[0] if side == 'v' else f[1]
                side = 'u' if side == 'v' else 'v'; c = q if c == p else p
            for f, c in path: del cu[f[0]][c]; del cv[f[1]][c]
            for f, c in path:
                d = q if c == p else p
                cu[f[0]][d] = f; cv[f[1]][d] = f; col[f] = d
        A[p] = e; B[p] = e; col[e] = p
    return col

def perm_system(n, m):
    """[n]の置換 n*m 個: 先頭2つは id と (0 1)、各(s,t)をちょうど m 回覆う (n,m>=2)。"""
    I = list(range(n)); T = [1, 0] + I[2:]
    M = [[m - (I[s] == t) - (T[s] == t) for t in range(n)] for s in range(n)]
    out = [I, T]
    while len(out) < n * m:
        mt = match_cover({s: [t for t in range(n) if M[s][t] > 0] for s in range(n)})
        out.append([mt[s] for s in range(n)])
        for s in range(n): M[s][mt[s]] -= 1
    assert all(x == 0 for r in M for x in r)
    return out

# ---------- 補題A: 4マス交換を含む完成盤 ----------
def grid_rect(a, b):
    """x=0,y=1 が 行(0,0),(0,1)×列(0,0),(1,0) で x y / y x となる完成盤。"""
    N = a * b; P = perm_system(a, b)
    B = [[None] * N for _ in range(a)]
    for k in range(a):
        for j in range(a):
            S = [z for z in range(N) if P[z][k] == j]   # x,y が先頭 -> 同じ列 l=0 (k=0,1)
            for l, z in enumerate(S): B[j][k * b + l] = z
    return [[B[r % a][(c // b) * b + (c % b + r // a) % b] for c in range(N)] for r in range(N)]

# ---------- 補題B: 6マス交換を含む完成盤 (a>=3) ----------
def grid_hex(a, b):
    """x: (r,c),(r',C),(R,c')  y: (r',c'),(r,C),(R,c)
    r=(0,0) r'=(0,1) R=(1,0) / c=(0,0) c'=(0,1) C=(1,0)。記号は箱(0,0)のマス j*b+l と同一視。"""
    assert a >= 3 and b >= 2
    N = a * b; x, y = 0, b + 1
    # 記号 -> 行側の置換 pi[z][k]=j, 列側の置換 psi[z][i]=l
    pi, psi = {}, {}
    P, Q = perm_system(a, b), perm_system(b, a)
    for j in range(a):
        idx = [t for t in range(N) if P[t][0] == j]; lab = list(range(b))
        if j == 1: lab[0], lab[1] = 1, 0          # 先頭 (t=1) を y=(1,1) に
        for t, l in zip(idx, lab): pi[j * b + l] = P[t]
    for l in range(b):
        idx = [t for t in range(N) if Q[t][0] == l]; lab = list(range(a))
        if l == 1: lab[0], lab[1] = 1, 0
        for t, j in zip(idx, lab): psi[j * b + l] = Q[t]
    g = [[None] * N for _ in range(N)]
    for z in range(N): g[z // b][z % b] = z
    E = [set() for _ in range(b)]
    for j in range(a):
        S = sorted((z for z in range(N) if pi[z][1] == j), key=lambda z: z not in (x, y))
        for l, z in enumerate(S): g[j][b + l] = z; E[l].add(z)
    assert {x, y} <= E[0]
    for i in range(1, b):                          # 帯 i の箱(i,0),(i,1) を同時に埋める
        adj = {('D', l): [z for z in range(N) if psi[z][i] == l] for l in range(b)}
        adj.update({('E', l): sorted(E[(l + i) % b]) for l in range(b)})
        rows = []
        if i == 1:
            mt = match_cover(adj, {('D', 0): y, ('D', 1): x}); rows.append(mt)
            adj = {u: [z for z in vs if z != mt[u]] for u, vs in adj.items()}
        d = a - len(rows)
        col = edge_color([(u, z) for u in adj for z in adj[u]], d)
        rest = [{} for _ in range(d)]
        for (u, z), c in col.items(): rest[c][u] = z
        for j, mt in enumerate(rows + rest):
            assert len(mt) == 2 * b
            for (t, l), z in mt.items(): g[i * a + j][(0 if t == 'D' else b) + l] = z
    if a > 2:                                      # 縦帯 2..a-1 への拡張
        where = {}
        for i in range(b):
            edges = []
            for j in range(a):
                have = set(g[i * a + j][:2 * b])
                miss = [z for z in range(N) if z not in have]
                for t, z in enumerate(miss): edges.append(((j, t // (a - 2)), z))
            for (u, z), c in edge_color(edges, a - 2).items():
                where.setdefault(c + 2, []).append((i * a + u[0], z))
        for k, ed in where.items():
            for (r, z), l in edge_color(ed, b).items(): g[r][k * b + l] = z
    return g

# ---------- 検査 ----------
def valid(g, a, b):
    N = a * b; full = set(range(N))
    return (all(set(r) == full for r in g)
        and all({g[r][c] for r in range(N)} == full for c in range(N))
        and all({g[i*a+j][k*b+l] for j in range(a) for l in range(b)} == full for i in range(b) for k in range(a)))

def hidden(a, b):
    beta = [0] + [1] * (a - 1); sigma = [1] + [0] * (b - 1)
    H = set(); kind = {}
    for i in range(b):
        for k in range(a):
            if beta[k] == i:    kind[i, k] = 'row'; H |= {(i * a, k * b + l) for l in range(b)}
            elif sigma[i] == k: kind[i, k] = 'col'; H |= {(i * a + j, k * b) for j in range(a)}
            else:               kind[i, k] = 'one'; H.add((i * a, k * b))
    return H, kind, beta, sigma

def peel(H, a, b):
    N = a * b; H = set(H); order = []
    houses = [[(r, c) for c in range(N)] for r in range(N)] + [[(r, c) for r in range(N)] for c in range(N)] + \
             [[(i*a+j, k*b+l) for j in range(a) for l in range(b)] for i in range(b) for k in range(a)]
    go = True
    while go:
        go = False
        for h in houses:
            t = [p for p in h if p in H]
            if len(t) == 1: H.discard(t[0]); order.append(t[0]); go = True
    return order if not H else None

def complete_perm(n, size, pairs):
    """帯(縦帯)と帯内位置を保つ置換: pairs = {標準側: 目標側} を延長。"""
    big = {s // size: t // size for s, t in pairs.items()}
    free = [x for x in range(n // size) if x not in big.values()]
    for x in range(n // size):
        if x not in big: big[x] = free.pop(0)
    out = {}
    for x in range(n // size):
        m = {s % size: t % size for s, t in pairs.items() if s // size == x}
        fr = [u for u in range(size) if u not in m.values()]
        for u in range(size):
            if u not in m: m[u] = fr.pop(0)
            out[x * size + u] = big[x] * size + m[u]
    return out

def transport(g, rp, cp):
    N = len(g); h = [[None] * N for _ in range(N)]
    for r in range(N):
        for c in range(N): h[rp[r]][cp[c]] = g[r][c]
    return h

def T(g): return [list(t) for t in zip(*g)]

def check(a, b):
    N = a * b; H, kind, beta, sigma = hidden(a, b)
    assert len(H) == 3 * N - a - b
    assert peel(H, a, b) is not None
    s = {(r, c) for r in range(N) for c in range(N)} - H
    R, C = grid_rect(a, b), T(grid_rect(b, a))     # R: 行(0,1)同帯×列(0,b) / C: 行(0,a)×列(0,1)同縦帯
    X = None
    if a * b > a + b: X = grid_hex(a, b) if a >= 3 else T(grid_hex(b, a))
    for g in (R, C, X): assert g is None or valid(g, a, b)
    cnt = {4: 0, 6: 0}
    for (r, c) in sorted(s):
        i, k = r // a, c // b; rs = beta[k] * a; cs = sigma[i] * b   # 行線分の行 / 列線分の列
        if kind[i, k] == 'row':   supp, g = [(r, c), (r, cs), (rs, c), (rs, cs)], transport(R, complete_perm(N, a, {0: r, 1: rs}), complete_perm(N, b, {0: c, b: cs}))
        elif kind[i, k] == 'col': supp, g = [(r, c), (r, cs), (rs, c), (rs, cs)], transport(C, complete_perm(N, a, {0: r, a: rs}), complete_perm(N, b, {0: c, 1: cs}))
        else:
            r2, c2 = i * a, k * b
            if r == r2:   supp, g = [(r, c), (r, c2), (rs, c), (rs, c2)], transport(C, complete_perm(N, a, {0: r, a: rs}), complete_perm(N, b, {0: c, 1: c2}))
            elif c == c2: supp, g = [(r, c), (r2, c), (r, cs), (r2, cs)], transport(R, complete_perm(N, a, {0: r, 1: r2}), complete_perm(N, b, {0: c, b: cs}))
            else:
                supp = [(r, c), (r2, c2), (r, cs), (r2, cs), (rs, c), (rs, c2)]
                g = transport(X, complete_perm(N, a, {0: r, 1: r2, a: rs}), complete_perm(N, b, {0: c, 1: c2, b: cs}))
        vals = {g[p][q] for p, q in supp}; assert len(vals) == 2
        u, w = vals; h = [row[:] for row in g]
        for p, q in supp: h[p][q] = w if g[p][q] == u else u
        assert valid(g, a, b) and valid(h, a, b)
        diff = {(p, q) for p in range(N) for q in range(N) if g[p][q] != h[p][q]}
        assert diff & s == {(r, c)}                # 削除証人
        cnt[len(diff)] += 1
    assert len(s) == N * N - 3 * N + a + b
    return len(s), cnt

if __name__ == '__main__':
    if len(sys.argv) == 3: cases = [(int(sys.argv[1]), int(sys.argv[2]))]
    else: cases = [(a, b) for a in range(2, 7) for b in range(2, 7)] + [(2, 8), (8, 2), (3, 8), (7, 7)]
    for a, b in cases:
        n, cnt = check(a, b)
        print(f"{a}x{b} (N={a*b}): |s|={n} = 上界, 全可視マスに証人 OK  (4マス交換 {cnt[4]}, 6マス交換 {cnt[6]})", flush=True)
