"""6x6(2x3ブロック)のC1下界: 隠すマスがK個の配置が全て交換集合を含むかを、./tri(全探索)とCP-SATの往復で調べる。
使い方: g++ -O3 -o tri tri.cpp; python3 drive.py 19  (-> C1 >= 18)。要 ortools。"""
import itertools,subprocess,sys,time,os
from c66 import pair
K=int(sys.argv[1]);N=6;full=range(36);t0=time.time()
def lp(size,num):
    return [[B[x//size]*size+W[x//size][x%size] for x in range(6)] for B in itertools.permutations(range(num)) for W in itertools.product(itertools.permutations(range(size)),repeat=num)]
RP,CP=lp(2,3),lp(3,2);fam=set()
def orbit(U):
    rc=[(c//6,c%6) for c in U];o=set()
    for rp in RP:
        for cp in CP:o.add(sum(1<<(rp[r]*6+cp[c]) for r,c in rc))
    fam.update(o);return len(o)
for U in ([0,6,3,9],[0,12,1,13],[0,9,13,7,3,12]):   # I, II, III 型
    u=pair(2,3,[c for c in full if c not in U]);assert u and set(u)==set(U);orbit(U)
kinds=[4,4,6]
while True:
    p=subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)),'tri'),str(K),'200'],input='\n'.join(map(str,fam)),capture_output=True,text=True)
    if p.returncode!=0:sys.exit(f'tri が異常終了した (終了コード {p.returncode}): {p.stderr.strip()}')
    L=[int(x) for x in p.stdout.split()];print(round(time.time()-t0),'fam',len(fam),p.stderr.strip(),flush=True)
    if not L:
        # 標準出力が空で、かつ最終行が「survivors 0 classes(listed) 0」のときだけ結論を出す
        last=p.stderr.strip().split('\n')[-1] if p.stderr.strip() else ''
        if p.stdout.strip() or last!='survivors 0 classes(listed) 0':sys.exit('tri の出力が想定と違うので結論を出さない: '+last)
        print('|T|=',K,'は不可能: C1 >=',36-K+1,'trade sizes',sorted(kinds));break
    done=False
    for T in L:
        if any(T&f==f for f in fam):continue
        u=pair(2,3,[c for c in full if not T>>c&1])
        if u is None:print('|T|=',K,'が存在: C1 <=',36-K,[c for c in full if T>>c&1]);done=True;break
        n=orbit(u);kinds.append(len(u));print('  new trade',len(u),'orbit',n,flush=True)
    if done:break
