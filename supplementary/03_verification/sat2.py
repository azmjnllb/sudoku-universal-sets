"""SAT(CaDiCaL/Glucose)による普遍性判定。main は8x8(2x4ブロック)の39マス配置の検査。要 python-sat。"""
from pysat.solvers import Cadical153,Glucose4
from check_existing import houses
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
if __name__=='__main__':
    T={0,1,2,3,4,8,9,10,11,16,20,21,22,28,29,30,32,36,39,44,47,51,55,56,62}
    for r in range(8):print(' '.join('#' if r*8+c in T else '.' for c in range(8)))
    print(len(T),'universal cadical',universal(2,4,T),'glucose',universal(2,4,T,Glucose4))
    # 対照: 隠すマスを1つ増やすと壊れるか
    print('T+1 universal count',sum(universal(2,4,T|{c}) for c in range(64) if c not in T),'/39')
