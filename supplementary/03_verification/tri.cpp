// 6x6(2x3ブロック)のC1下界の全探索。drive.py から呼ぶ。
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef bitset<4096> BS;
// args: target size; stdin: masks (36bit). 出力: 交換集合を含まない |T|=target の代表
int main(int c,char**v){int K=atoi(v[1]);size_t lim=atoi(v[2]);vector<u64>F;u64 x;while(cin>>x)F.push_back(x);
 vector<char> ok(4096,1);vector<array<int,2>>two;vector<array<int,3>>thr;
 for(u64 m:F){int a=m&4095,b=m>>12&4095,d=m>>24&4095;int n=!!a+!!b+!!d;
  if(n==1){if(a)for(int p=0;p<4096;p++)if((p&a)==a)ok[p]=0;}
  else if(n==2){if(!d)two.push_back({a,b});}else thr.push_back({a,b,d});}
 vector<vector<int>> byA(4096);for(auto&t:two)byA[t[0]].push_back(t[1]);
 vector<BS> good(4096);
 for(int p=0;p<4096;p++)if(ok[p]){vector<char>bad(4096,0);for(int s=p;s;s=(s-1)&p)for(int q:byA[s])bad[q]=1;
  for(int i=0;i<12;i++)for(int q=0;q<4096;q++)if(q>>i&1)bad[q]|=bad[q^(1<<i)];
  for(int q=0;q<4096;q++)good[p][q]=ok[q]&&!bad[q];}
 vector<BS> sz(13);for(int p=0;p<4096;p++)if(ok[p])sz[__builtin_popcount(p)][p]=1;
 // canonical reps under band symmetry
 auto app=[&](int p,const int*cp,int rs){int q=0;for(int r=0;r<2;r++)for(int k=0;k<6;k++)if(p>>(r*6+k)&1)q|=1<<((r^rs)*6+cp[k]);return q;};
 int s3[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};vector<array<int,6>>CP;
 for(auto&A:s3)for(auto&B:s3)for(int w=0;w<2;w++){array<int,6>t;for(int i=0;i<3;i++){t[i]=A[i]+3*w;t[3+i]=B[i]+3*(1-w);}CP.push_back(t);}
 auto canon=[&](int p){int m=p;for(auto&t:CP)for(int r=0;r<2;r++)m=min(m,app(p,t.data(),r));return m;};
 vector<vector<array<int,2>>> thA(4096);for(auto&t:thr)thA[t[0]].push_back({t[1],t[2]});
 u64 cnt=0;size_t out=0;set<u64> seen;
 for(int p=0;p<4096;p++)if(ok[p]&&canon(p)==p){int np=__builtin_popcount(p);if(3*np<K)continue;
  vector<vector<int>> bq(4096);for(int s=p;s;s=(s-1)&p)for(auto&t:thA[s])bq[t[0]].push_back(t[1]);
  for(int q=0;q<4096;q++)if(good[p][q]){int nq=__builtin_popcount(q);int nr=K-np-nq;if(nq>np||nr>nq||nr<0)continue;
   BS R=good[p]&good[q]&sz[nr];if(R.none())continue;
   vector<char>bad(4096,0);bool any=0;for(int s=q;s;s=(s-1)&q)for(int z:bq[s])bad[z]=1,any=1;
   if(any)for(int i=0;i<12;i++)for(int z=0;z<4096;z++)if(z>>i&1)bad[z]|=bad[z^(1<<i)];
   for(int r=R._Find_first();r<4096;r=R._Find_next(r))if(!bad[r]){cnt++;
    if(out<lim){u64 T=0;// canonical by full group
      u64 best=~0ULL;int b[3]={p,q,r};for(auto&t:CP){array<int,3>e;for(int i=0;i<3;i++)e[i]=min(app(b[i],t.data(),0),app(b[i],t.data(),1));sort(e.begin(),e.end());
       best=min(best,(u64)e[0]|(u64)e[1]<<12|(u64)e[2]<<24);}
      if(seen.insert(best).second){out++;cout<<best<<"\n";}}
   }}}
 cerr<<"survivors "<<cnt<<" classes(listed) "<<out<<endl;}
