// Method 1: certificates modulo a prime.
// For each cubic graph (graph6), find a proper 4-edge-colouring at random and check:
//  (S) the constraint matrix has full row rank mod p -> also over Q (no self-stress);
//  (F) no 'forbidden alignment' form lies in the row space mod p -> nor over Q (no extra alignment).
// Output: graph6 and the colouring (colours of the edges i<j in lexicographic order), for the independent Method 2.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64; typedef __uint128_t u128;
const u64 P=2305843009213693951ULL; // 2^61-1
u64 mulm(u64 a,u64 b){u128 r=(u128)a*b; u64 x=(u64)(r>>61)+(u64)(r&P); if(x>=P)x-=P; return x;}
u64 addm(u64 a,u64 b){u64 x=a+b; if(x>=P)x-=P; return x;}
u64 subm(u64 a,u64 b){return a>=b?a-b:a+P-b;}
u64 powm(u64 a,u64 e){u64 r=1;while(e){if(e&1)r=mulm(r,a);a=mulm(a,a);e>>=1;}return r;}
const int FX[5]={0,1,0,1,1}, FY[5]={0,0,1,1,P==0?0:0}; // f1=x, f2=y, f3=x+y, f4=x-y (FY[4] is -1, see fy)
int n; vector<pair<int,int>> E; vector<vector<int>> adj;
mt19937_64 rng(12345);
bool color(vector<int>&col){ // random backtracking
  int m=E.size(); col.assign(m,0); vector<int> ord(m); iota(ord.begin(),ord.end(),0); shuffle(ord.begin(),ord.end(),rng);
  vector<int> used(n,0); long steps=0;
  function<bool(int)> rec=[&](int k)->bool{ if(++steps>200000) return false; if(k==m) return true; int e=ord[k]; int u=E[e].first,v=E[e].second;
    int c0=rng()%4; for(int t=0;t<4;t++){int c=(c0+t)%4+1; if((used[u]>>c&1)||(used[v]>>c&1))continue; col[e]=c; used[u]|=1<<c; used[v]|=1<<c; if(rec(k+1))return true; used[u]&=~(1<<c); used[v]&=~(1<<c);} return false;};
  return rec(0);
}
u64 fy(int k){ return k==4? P-1 : (k==2||k==3)?1:0; }
bool check(const vector<int>&col){
  int m=E.size(), N=2*n;
  // rows: f_c(p_u)-f_c(p_v)=0 for every edge
  vector<vector<u64>> rows;
  for(int e=0;e<m;e++){ vector<u64> r(N,0); int u=E[e].first,v=E[e].second,c=col[e];
    r[2*u]=FX[c]; r[2*u+1]=fy(c); r[2*v]=subm(0,FX[c]); r[2*v+1]=subm(0,fy(c)); rows.push_back(r);}
  // reduce to echelon form
  vector<int> pivcol; vector<vector<u64>> B;
  for(auto r:rows){ for(size_t i=0;i<B.size();i++){ u64 f=r[pivcol[i]]; if(f){ for(int j=0;j<N;j++) r[j]=subm(r[j],mulm(f,B[i][j])); } }
    int pc=-1; for(int j=0;j<N;j++) if(r[j]){pc=j;break;} if(pc<0) return false; // rank deficient -> self-stress
    u64 iv=powm(r[pc],P-2); for(int j=0;j<N;j++) r[j]=mulm(r[j],iv);
    for(size_t i=0;i<B.size();i++){ u64 f=B[i][pc]; if(f) for(int j=0;j<N;j++) B[i][j]=subm(B[i][j],mulm(f,r[j])); }
    B.push_back(r); pivcol.push_back(pc);}
  // colour of each adjacent pair
  vector<vector<int>> ec(n,vector<int>(n,0)); for(int e=0;e<m;e++){ec[E[e].first][E[e].second]=col[e]; ec[E[e].second][E[e].first]=col[e];}
  for(int u=0;u<n;u++) for(int w=u+1;w<n;w++) for(int k=1;k<=4;k++){ if(ec[u][w]==k) continue;
    vector<u64> r(N,0); r[2*u]=FX[k]; r[2*u+1]=fy(k); r[2*w]=subm(r[2*w],FX[k]); r[2*w+1]=subm(r[2*w+1],fy(k));
    for(size_t i=0;i<B.size();i++){ u64 f=r[pivcol[i]]; if(f) for(int j=0;j<N;j++) r[j]=subm(r[j],mulm(f,B[i][j])); }
    bool nz=false; for(int j=0;j<N;j++) if(r[j]){nz=true;break;} if(!nz) return false; }
  return true;
}
int main(){ string s; long tot=0, fail=0; 
  while(getline(cin,s)){ if(s.empty())continue; n=s[0]-63; adj.assign(n,{}); E.clear(); int bit=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++,bit++){ int c=s[1+bit/6]-63; if(c>>(5-bit%6)&1){ adj[i].push_back(j); adj[j].push_back(i); } }
    for(int i=0;i<n;i++) for(int j:adj[i]) if(i<j) E.push_back({i,j}); sort(E.begin(),E.end());
    tot++; bool ok=false; vector<int> col; int tries=0;
    for(tries=0;tries<2000&&!ok;tries++){ if(!color(col)) continue; ok=check(col); }
    if(!ok){ fail++; fprintf(stderr,"FAILED %s\n",s.c_str()); continue; }
    printf("%s ",s.c_str()); for(int c:col) printf("%d",c); printf("\n"); }
  fprintf(stderr,"%ld graphs, %ld failed\n",tot,fail); }
