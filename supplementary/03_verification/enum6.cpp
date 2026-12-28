// 6x6(2x3ブロック)の完成盤28,200,960枚を全列挙し、可視18マスへの制限が単射か(=普遍か)を確認。約0.5GBのメモリを使う。
// 6x6 (2x3) 全完成盤を列挙し、18マスへの制限が単射かを直接確認
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u64;
int g[36],R[6],C[6],B[6];vector<u64>V1,V2;
int T1[]={0,1,2,3,6,7,8,13,16,18,21,24,27,28,29,33,34,35};
vector<int>vis;int drop;
void rec(int p){if(p==36){u64 k=0,k2=0;for(int c:vis){k=k*8+g[c];if(c!=drop)k2=k2*8+g[c];}V1.push_back(k);V2.push_back(k2);return;}
 int r=p/6,c=p%6,b=r/2*2+c/3;for(int v=0;v<6;v++){int m=1<<v;if((R[r]|C[c]|B[b])&m)continue;R[r]|=m;C[c]|=m;B[b]|=m;g[p]=v;rec(p+1);R[r]^=m;C[c]^=m;B[b]^=m;}}
int main(){set<int>T(T1,T1+18);for(int c=0;c<36;c++)if(!T.count(c))vis.push_back(c);drop=vis[0];V1.reserve(29000000);V2.reserve(29000000);rec(0);
 for(auto*V:{&V1,&V2}){size_t n=V->size();sort(V->begin(),V->end());size_t u=unique(V->begin(),V->end())-V->begin();printf("grids %zu distinct restrictions %zu\n",n,u);}}
