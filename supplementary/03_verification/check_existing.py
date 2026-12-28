"""階数の公式の確認と、小さい盤の総当たり (4x4=2x2ブロック, 3x3=1x3ブロック)。"""
import itertools
from fractions import Fraction as F
def houses(a,b):
    N=a*b;H=[]
    for r in range(N):H.append([r*N+c for c in range(N)])
    for c in range(N):H.append([r*N+c for r in range(N)])
    for i in range(b):
        for k in range(a):H.append([(i*a+j)*N+k*b+l for j in range(a) for l in range(b)])
    return H
def rank(M):
    M=[[F(x) for x in r] for r in M];rk=0
    for c in range(len(M[0])):
        p=next((i for i in range(rk,len(M)) if M[i][c]!=0),None)
        if p is None:continue
        M[rk],M[p]=M[p],M[rk]
        for i in range(len(M)):
            if i!=rk and M[i][c]!=0:
                f=M[i][c]/M[rk][c];M[i]=[x-f*y for x,y in zip(M[i],M[rk])]
        rk+=1
    return rk
def inc(a,b,cells):
    hs=[set(h) for h in houses(a,b)];return [[int(c in h) for c in cells] for h in hs]
# all grids
def grids(a,b):
    N=a*b;hs=houses(a,b);of=[[i for i,h in enumerate(hs) if c in h] for c in range(N*N)]
    used=[0]*len(hs);g=[0]*(N*N);out=[]
    def rec(c):
        if c==N*N: out.append(tuple(g));return
        for v in range(N):
            if all(not used[h]>>v&1 for h in of[c]):
                for h in of[c]:used[h]|=1<<v
                g[c]=v;rec(c+1)
                for h in of[c]:used[h]&=~(1<<v)
    rec(0);return out
def analyse(a,b):
    G=grids(a,b);n=(a*b)**2
    D=set()
    for x,y in itertools.combinations(G,2):
        D.add(sum(1<<i for i in range(n) if x[i]!=y[i]))
    mn=[]
    for d in sorted(D,key=lambda z:bin(z).count('1')):
        if not any(m&d==m for m in mn):mn.append(d)
    from collections import Counter
    res=Counter()
    for s in range(1<<n):
        if all(s&d for d in mn):
            # minimal: each v has a d with s&d=={v}
            priv=0
            for d in mn:
                t=s&d
                if t&(t-1)==0:priv|=t
            if priv==s:res[bin(s).count('1')]+=1
    print((a,b),'完成盤',len(G),'極小普遍配置のサイズ別個数',dict(sorted(res.items())),'-> C1 =',min(res),', C2 =',max(res))

if __name__=='__main__':
    for a,b in [(1,3),(2,2),(2,3),(3,2),(3,3),(2,4),(2,5),(3,4)]:
        N=a*b;print((a,b),'接続行列の階数',rank(inc(a,b,range(N*N))),'公式 3N-a-b =',3*N-a-b)
    H=[1,8,9,10,11,13,14,16,22,25,27,30,33]
    print('元ファイルの6x6のH: 列の階数',rank(inc(2,3,H)),'/ |H| =',len(H))
    analyse(2,2);analyse(1,3)
