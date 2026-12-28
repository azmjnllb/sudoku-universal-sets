#!/usr/bin/env python3
"""8x8(2x4ブロック)で C1 >= 39 を確かめる。
(1) trades24.json の14個の集合それぞれについて、そこだけ隠すと普遍でない(=実在する交換集合)ことをSATで確認。
(2) その対称像をすべて ./q24 に渡し、隠すマス26個の配置がどれも交換集合を含むことを全探索で確認。
使い方: g++ -O3 -march=native -o q24 q24.cpp; python3 lb24_check.py  要 python-sat。"""
import itertools,json,subprocess,os,sys
from sat2 import universal
here=os.path.dirname(os.path.abspath(__file__))
base=json.load(open(os.path.join(here,'trades24.json')))
# assert は python -O で無効になるので、明示的に確かめる
if any(universal(2,4,set(U)) for U in base):sys.exit('普遍になる集合がある: 交換集合を含まない')
print('交換集合',len(base),'個: すべて実在 (サイズ',sorted(len(U) for U in base),')',flush=True)
S4=list(itertools.permutations(range(4)))
CP=[[x+4*w for x in A]+[x+4*(1-w) for x in B] for A in S4 for B in S4 for w in (0,1)]
fam=set()
for U in base:                      # 縦帯・列の置換、帯内の行入れ替え、帯の並べ替えによる像
    bands={}
    for c in U:bands.setdefault(c//16,[]).append(c%16)
    B=list(bands.values())
    for cp in CP:
        M=[]
        for X in B:
            y=0
            for c in X:y|=1<<(c//8*8+cp[c%8])
            M.append((y,(y>>8)|((y&255)<<8)))
        for ch in itertools.product((0,1),repeat=len(B)):
            for pm in itertools.permutations([M[i][ch[i]] for i in range(len(B))]):fam.add(pm)
p=subprocess.run([os.path.join(here,'q24'),'26','10','600'],input='\n'.join(f"{len(m)} "+' '.join(map(str,m)) for m in fam),capture_output=True,text=True)
if p.returncode!=0:sys.exit(f'q24 が異常終了した (終了コード {p.returncode}): {p.stderr.strip()}')
last=p.stderr.strip().split('\n')[-1] if p.stderr.strip() else ''
print('像',len(fam),'個 /',last)
ok=last.startswith('COMPLETE') and ' survivors 0 ' in last+' ' and not p.stdout.strip()
print('結論: C1(2,4) >= 39' if ok else '結論が出なかった')
