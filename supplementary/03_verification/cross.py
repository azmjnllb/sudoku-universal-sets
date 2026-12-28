"""りんね予想の構成(rinne_construct.py)を、別ソルバー(CP-SAT)で再検査。要 ortools。"""
import sys,os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","01_C2_rinne"))
from c66 import pair
from rinne_construct import hidden
for a,b in [(2,3),(3,2),(2,4),(3,3)]:
    N=a*b;H,*_=hidden(a,b);h={r*N+c for r,c in H};vis=[c for c in range(N*N) if c not in h]
    u=pair(a,b,vis) is None
    ok=None
    if N<=6:
        ok=all((w:=pair(a,b,[c for c in vis if c!=v],v)) and set(w)&set(vis)=={v} for v in vis)
    print((a,b),len(vis),'universal(SAT)',u,'minimal(SAT)',ok,flush=True)
