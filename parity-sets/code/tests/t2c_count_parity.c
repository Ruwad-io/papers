/* For each graph (graph6 on stdin), compute N(A,h) = #{x : x_i((Ax)_i+h_i)=0 for all i}
   for every bias vector h, by brute force over x.  Report per-n statistics:
   min_h N, min N(A,0) (= Q(G;4)/2^n), min N(A,1) (odd induced subgraphs),
   and print every (graph, h) attaining the global minimum F(n) (option -e). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n; static unsigned adj[32];
static int parse(const char *s){ n = s[0]-63; memset(adj,0,sizeof adj); int k=0; const char*p=s+1; int bit=6; int v=0;
  for(int j=1;j<n;j++) for(int i=0;i<j;i++){ if(bit==6){v=*p++-63;bit=0;} int b=(v>>(5-bit))&1; bit++; if(b){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++;}
  return n;}
int main(int argc,char**argv){ int eq = argc>1 && !strcmp(argv[1],"-e"); long long F; char line[256];
  static unsigned Ax[1<<12]; static int Nh[1<<12]; long long cnt=0; int gmin=1<<30, g0=1<<30, g1=1<<30; long long neq=0, neqh=0;
  while(fgets(line,sizeof line,stdin)){ if(line[0]=='>')continue; line[strcspn(line,"\n")]=0; parse(line); cnt++;
    int M=1<<n; for(int x=0;x<M;x++){unsigned u=0; for(int i=0;i<n;i++) if(__builtin_popcount(adj[i]&x)&1) u|=1u<<i; Ax[x]=u;}
    int best=1<<30, nb=0;
    for(int h=0;h<M;h++){ int c=0; for(int x=0;x<M;x++) c += (((Ax[x]^h)&x)==0); Nh[h]=c; if(c<best){best=c;nb=0;} if(c==best)nb++; }
    if(best<gmin)gmin=best; if(Nh[0]<g0)g0=Nh[0]; if(Nh[M-1]<g1)g1=Nh[M-1];
    F = (n%2==0)? (1LL<<(n/2)) : 3LL*(1LL<<((n-3)/2));
    if(best<F){printf("COUNTEREXAMPLE %s N=%d F=%lld\n",line,best,F);}
    if(best==F){neq++; neqh+=nb; if(eq){printf("EQ %s h:",line); for(int h=0;h<M;h++) if(Nh[h]==F) printf(" %x",h); printf("\n");}}
  }
  F = (n%2==0)? (1LL<<(n/2)) : 3LL*(1LL<<((n-3)/2));
  printf("n=%d graphs=%lld  min_h N=%d  F(n)=%lld  min N(A,0)=%d  min N(A,1)=%d  graphs attaining F=%lld (pairs (G,h): %lld)\n",n,cnt,gmin,F,g0,g1,neq,neqh);
  return 0;}
