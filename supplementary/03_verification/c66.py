"""CP-SATで「指定マスで一致し、別のマスで異なる完成盤ペア」を探す。main は元ファイルの6x6構成(H)の再検査。要 ortools。"""
import itertools,sys,time
from fractions import Fraction as F
from collections import Counter
from ortools.sat.python import cp_model
from check_existing import houses
def pair(a,b,agree=None,differ=None,fixed=None,maxmin=True):
    """agree上で一致する相異なる完成盤ペア(差分最小化)"""
    N=a*b;m=cp_model.CpModel();hs=houses(a,b);n=N*N
    X=[[[m.NewBoolVar('') for v in range(N)] for c in range(n)] for _ in range(2)]
    for G in X:
        for c in range(n):m.AddExactlyOne(G[c])
        for h in hs:
            for v in range(N):m.AddExactlyOne(G[c][v] for c in h)
    d=[m.NewBoolVar('') for _ in range(n)]
    for c in range(n):
        for v in range(N):
            m.Add(X[0][c][v]==X[1][c][v]).OnlyEnforceIf(d[c].Not())
            m.AddBoolOr([X[0][c][v].Not(),X[1][c][v].Not(),d[c].Not()])
    for c in agree:m.Add(d[c]==0)
    if differ is not None:m.Add(d[differ]==1)
    m.AddBoolOr(d);m.Minimize(sum(d))
    s=cp_model.CpSolver();s.parameters.num_workers=2
    r=s.Solve(m)
    if r==cp_model.INFEASIBLE:return None
    assert r==cp_model.OPTIMAL
    return [c for c in range(n) if s.Value(d[c])]
if __name__=='__main__':
    H=[1,8,9,10,11,13,14,16,22,25,27,30,33]
    vis=[c for c in range(36) if c not in H]
    cnt=Counter()
    for v in vis:
        w=pair(2,3,[c for c in vis if c!=v],v);assert w and set(w)&set(vis)=={v};cnt[len(w)]+=1
    print('given 6x6 H: |s|',len(vis),'witness sizes',dict(cnt),'universal:',pair(2,3,vis) is None,flush=True)
