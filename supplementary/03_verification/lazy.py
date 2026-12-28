"""C1下界の別実装(CP-SAT): 交換集合を遅延生成し、隠すマスK個の配置が無いかを調べる。
使い方: python3 lazy.py a b K 秒  例: python3 lazy.py 2 3 19 110  (-> infeasible, C1 >= 18)。要 ortools。"""
import sys,random,time,itertools
from ortools.sat.python import cp_model
from check_existing import houses
a,b,K,lim=map(int,sys.argv[1:5]);N=a*b;n=N*N;random.seed(1);t0=time.time()
def rl(size,num):
    B=random.sample(range(num),num);W=[random.sample(range(size),size) for _ in range(num)]
    return [B[x//size]*size+W[x//size][x%size] for x in range(N)]
fam=set()
def images(U,cap):
    rc=[(c//N,c%N) for c in U];fam.add(frozenset(U));miss=0
    k=0
    while k<cap and miss<3000:
        rp,cp=rl(a,b),rl(b,a);f=frozenset(rp[r]*N+cp[c] for r,c in rc)
        if f in fam:miss+=1
        else:fam.add(f);k+=1;miss=0
def trade(T):
    m=cp_model.CpModel();hs=houses(a,b)
    X=[[[m.NewBoolVar('') for v in range(N)] for c in range(n)] for _ in range(2)]
    for G in X:
        for c in range(n):m.AddExactlyOne(G[c])
        for h in hs:
            for v in range(N):m.AddExactlyOne(G[c][v] for c in h)
    d={c:m.NewBoolVar('') for c in T}
    for c in range(n):
        for v in range(N):
            if c in d:
                m.AddBoolOr([X[0][c][v].Not(),X[1][c][v].Not(),d[c].Not()]);m.AddBoolOr([X[0][c][v].Not(),X[1][c][v],d[c]])
            else:m.Add(X[0][c][v]==X[1][c][v])
    m.AddBoolOr(list(d.values()))
    m.Minimize(sum(d.values()))
    s=cp_model.CpSolver();s.parameters.num_workers=1;s.parameters.max_time_in_seconds=60
    r=s.Solve(m)
    if r==cp_model.INFEASIBLE:return None
    if r==cp_model.UNKNOWN:return 'unk'
    return [c for c in T if s.Value(d[c])]
images([0,N,b,N+b],10**5);images([0,a*N,1,a*N+1],10**5);images([0,N+1,b,N+b,a*N,a*N+1],10**5)
it=0;from collections import Counter;kinds=Counter()
while time.time()-t0<lim:
    m=cp_model.CpModel();x=[m.NewBoolVar('') for _ in range(n)]
    for U in fam:m.AddBoolOr([x[c].Not() for c in U])
    m.Add(sum(x)==K);s=cp_model.CpSolver();s.parameters.num_workers=2;s.parameters.random_seed=it;s.parameters.max_time_in_seconds=max(5,lim-(time.time()-t0))
    r=s.Solve(m)
    if r==cp_model.INFEASIBLE:print((a,b),'|T|=',K,'infeasible -> C1 >=',n-K+1);break
    if r==cp_model.UNKNOWN:print((a,b),'search timeout: |T|=',K,'未決着 (候補なしのまま時間切れ)');break
    T=[c for c in range(n) if s.Value(x[c])];U=trade(T);it+=1
    if U is None:print((a,b),'FOUND |T|=',K,'C1 <=',n-K,T);break
    if U=='unk':print('unk',T,flush=True);continue
    kinds[len(U)]+=1;images(U,4000)
print((a,b),K,'iters',it,'fam',len(fam),dict(kinds),round(time.time()-t0),'s',flush=True)
