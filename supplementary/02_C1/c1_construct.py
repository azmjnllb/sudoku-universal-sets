#!/usr/bin/env python3
"""C1(a,b) の上界: 隠すマスを N^2-3N+a+b - min(a,b)(a-1)(b-1) の補数まで増やせることの検査。
剥がし: (1)箱に1マスだけ隠れ→箱で確定 (2)行に1マスだけ→行で確定
(3)全部隠れた箱: その行・列に他の隠れマスがなければ、各数字の行と列が外側から決まる。"""
import sys
def hidden(a,b):
    if a>b: return {(c,r) for r,c in hidden(b,a)}
    T=set()
    for i in range(b):
        for k in range(a):
            if i==k: T|={(i*a+j,k*b+l) for j in range(a) for l in range(b)}   # 対角の箱: 全部
            elif i>=a and k==0: T|={(i*a+j,0) for j in range(a)}              # 余りの帯: 1列分
            else: T.add((i*a,k*b))                                            # その他: 1マス
    return T
def determined(T,a,b):
    N=a*b;T=set(T)
    R=lambda p:('r',p[0]);C=lambda p:('c',p[1]);B=lambda p:('b',p[0]//a,p[1]//b)
    go=True
    while go and T:
        go=False;h={}
        for p in T:
            for f in(R,C,B):h.setdefault(f(p),set()).add(p)
        one={next(iter(s)) for s in h.values() if len(s)==1}
        if one:T-=one;go=True;continue
        for key,s in h.items():
            if key[0]=='b' and all(h[R(p)]<=s and h[C(p)]<=s for p in s):T-=s;go=True;break
    return not T
if __name__=='__main__':
    for a in range(2,8):
        for b in range(a,8):
            N=a*b
            for x,y in {(a,b),(b,a)}:
                T=hidden(x,y);s=N*N-len(T);m=min(a,b)
                assert determined(T,x,y) and s==N*N-3*N+a+b-m*(a-1)*(b-1)
            old=(N-m)*(N-1)
            print(f"{a}x{b}: 普遍配置 {s}マス / 元の予想 {old}",'一致' if s==old else f'→ {old-s}マス小さい(反例)')
    # 6x6 (2x3) だけの例外: 18マスの普遍配置。普遍性は全完成盤28,200,960枚の制限が全て異なることで確認済み
    # (0始まり行優先の隠すマス) 0,1,2,3,6,7,8,13,16,18,21,24,27,28,29,33,34,35
