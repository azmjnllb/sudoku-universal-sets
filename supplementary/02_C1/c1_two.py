#!/usr/bin/env python3
"""2xb ブロック (b>=3) の (b-1)(4b-3) マスの普遍配置。要 python-sat。"""
import sys
from pysat.solvers import Cadical153,Glucose4
import itertools
def universal(a,b,T,Solver=Cadical153):
    """T を隠したとき普遍か: T外で一致し異なる2盤のCNFが充足不能"""
    N=a*b;n=N*N;hs=houses(a,b);V=lambda g,c,v:g*n*N+c*N+v+1;nv=2*n*N
    with Solver() as s:
        for g in (0,1):
            for c in range(n):
                s.add_clause([V(g,c,v) for v in range(N)])
                for v,w in itertools.combinations(range(N),2):s.add_clause([-V(g,c,v),-V(g,c,w)])
            for h in hs:
                for v in range(N):
                    s.add_clause([V(g,c,v) for c in h])
                    for c,d in itertools.combinations(h,2):s.add_clause([-V(g,c,v),-V(g,d,v)])
        D=[]
        for c in range(n):
            if c in T:
                nv+=1;D.append(nv)
                for v in range(N):s.add_clause([-nv,-V(0,c,v),-V(1,c,v)])
            else:
                for v in range(N):s.add_clause([-V(0,c,v),V(1,c,v)]);s.add_clause([V(0,c,v),-V(1,c,v)])
        s.add_clause(D)
        return not s.solve()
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
def hidden2(b):
    N=2*b;T=set()
    T|={(j,l) for j in (0,1) for l in range(b)};T.add((0,b))            # 帯0: 箱(0,0)全部 + 箱(0,1)に1マス
    for i in range(1,b-1):                                              # 帯1..b-2: 箱(i,1)で列 i,i+1 をつなぐ
        T|={(2*i+j,b+l) for j in (0,1) for l in (i,i+1)};T.add((2*i,0))
    T|={(2,b),(3,b)}                                                    # 縦帯1の第0列は帯1にだけ付ける
    T|={(2*b-2,0),(2*b-1,1),(2*b-2,b+1),(2*b-1,b+b-1)}                  # 最後の帯: 4マス
    return T
if __name__=='__main__':
    for b in range(3,int(sys.argv[1])+1):
        T=hidden2(b);N=2*b;s=N*N-len(T);assert s==(b-1)*(4*b-3)
        print(f"2x{b}: {s}マス 普遍={universal(2,b,{r*N+c for r,c in T})}",flush=True)
