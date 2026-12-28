// 8x8(2x4ブロック)のC1下界の全探索。入力: 交換集合の帯ごとのマスク。引数: K 出力上限 秒。lb24_check.py から呼ぶ。
// 2x4: 交換集合を含まない |T|=K の全探索。帯=16bit(2行x8列)。
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef bitset<65536> BS;
int main(int argc,char**v){int K=atoi(v[1]);size_t lim=atoi(v[2]);double tl=atof(v[3]);auto t0=chrono::steady_clock::now();
 auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 // input: lines "n m0 m1 .." 正規化済み(帯の順列も全部入っている)
 vector<char> ok(65536,1);vector<vector<int>>A2(65536);vector<vector<array<int,2>>>A3(65536);vector<array<int,4>>F4;int n;
 while(cin>>n){int m[4]={0,0,0,0};for(int i=0;i<n;i++)cin>>m[i];
  if(n==1){for(int p=0;p<65536;p++)if((p&m[0])==m[0])ok[p]=0;}else if(n==2)A2[m[0]].push_back(m[1]);else if(n==3)A3[m[0]].push_back({m[1],m[2]});else F4.push_back({m[0],m[1],m[2],m[3]});}
 static BS NB[16];for(int i=0;i<16;i++)for(int q=0;q<65536;q++)if(!(q>>i&1))NB[i][q]=1;
 auto up=[&](BS&b){for(int i=0;i<16;i++)b|=(b&NB[i])<<(1<<i);};
 static BS OK;for(int p=0;p<65536;p++)if(ok[p])OK[p]=1;
 vector<int> id(65536,-1),L;for(int p=0;p<65536;p++)if(ok[p]){id[p]=L.size();L.push_back(p);}
 vector<BS> good(L.size());vector<int>k2,k3;for(int m=0;m<65536;m++){if(!A2[m].empty())k2.push_back(m);if(!A3[m].empty())k3.push_back(m);}
 for(size_t i=0;i<L.size();i++){int p=L[i];BS b;for(int m:k2)if((p&m)==m)for(int q:A2[m])b[q]=1;up(b);good[i]=OK&~b;}
 vector<BS> sz(17);for(int p:L)sz[__builtin_popcount(p)][p]=1;vector<BS> le(17);for(int i=0;i<17;i++){le[i]=sz[i];if(i)le[i]|=le[i-1];}
 vector<array<unsigned short,512>>G;// group as byte tables
 {vector<array<int,4>>S4;array<int,4>t={0,1,2,3};do S4.push_back(t);while(next_permutation(t.begin(),t.end()));
  for(auto&a:S4)for(auto&b:S4)for(int w=0;w<2;w++)for(int rs=0;rs<2;rs++){int cp[8];for(int i=0;i<4;i++){cp[i]=a[i]+4*w;cp[4+i]=b[i]+4*(1-w);}
   array<unsigned short,512>g;for(int h=0;h<2;h++)for(int x=0;x<256;x++){int y=0;for(int i=0;i<8;i++)if(x>>i&1)y|=1<<(cp[i]+8*(h^rs));g[h*256+x]=y;}G.push_back(g);}}
 auto ap=[&](const array<unsigned short,512>&g,int p){return g[p&255]|g[256+(p>>8)];};
 cerr<<"valid "<<L.size()<<" t="<<el()<<endl;u64 leaf=0,pairs=0;size_t out=0;int reps=0;bool full=true;
 for(int np=16;np>=(K+3)/4&&full;np--)for(int p=sz[np]._Find_first();p<65536&&full;p=sz[np]._Find_next(p)){
  vector<int>st;bool c=1;for(size_t i=0;i<G.size();i++){int y=ap(G[i],p);if(y<p){c=0;break;}if(y==p)st.push_back(i);}if(!c)continue;reps++;
  BS Gp=good[id[p]];
  // 3帯: p を含むもの
  vector<vector<int>> T3(65536);vector<int>kk;for(int m:k3)if((p&m)==m)for(auto&t:A3[m]){if(T3[t[0]].empty())kk.push_back(t[0]);T3[t[0]].push_back(t[1]);}
  auto third=[&](int q){BS b;for(int m:kk)if((q&m)==m)for(int z:T3[m])b[z]=1;up(b);return b;};
  for(int nq=min(np,K-np);nq>=(K-np+2)/3&&full;nq--){BS Q=Gp&sz[nq];
   for(int q=Q._Find_first();q<65536;q=Q._Find_next(q)){bool cq=1;for(int i:st)if(ap(G[i],q)<q){cq=0;break;}if(!cq)continue;pairs++;
    if(el()>tl){full=false;break;}
    int rem=K-np-nq;BS R=Gp&good[id[q]]&le[min(nq,rem)];if(R.none())continue;R&=~third(q);
    for(int nr=min(nq,rem);nr>=(rem+1)/2;nr--){BS Rr=R&sz[nr];if(Rr.none())continue;BS Rs=R&sz[rem-nr];if(Rs.none())continue;
     for(int r=Rr._Find_first();r<65536;r=Rr._Find_next(r)){BS S=Rs&good[id[r]];if(S.none())continue;S&=~third(r);
      for(int s=S._Find_first();s<65536;s=S._Find_next(s)){int b[4]={p,q,r,s};bool bad=0;
       for(int m:k3)if((q&m)==m){for(auto&t:A3[m])if((r&t[0])==t[0]&&(s&t[1])==t[1]){bad=1;break;}if(bad)break;}
       if(!bad)for(auto&t:F4)if((p&t[0])==t[0]&&(q&t[1])==t[1]&&(r&t[2])==t[2]&&(s&t[3])==t[3]){bad=1;break;}
       if(bad)continue;leaf++;if(out<lim&&leaf%7==1){out++;cout<<p<<" "<<q<<" "<<r<<" "<<s<<"\n";}
       if(out>=lim){cerr<<"stopped at lim; reps "<<reps<<" pairs "<<pairs<<" t="<<el()<<endl;return 0;}}}}
   }}}
 cerr<<(full?"COMPLETE":"TIMEOUT")<<" K="<<K<<" reps "<<reps<<" pairs "<<pairs<<" survivors "<<leaf<<" t="<<el()<<endl;}
