/* t10_lc_random.c -- random search for a counterexample to
   "m(G) = min_l N_l(G) is invariant under local complementation" (Question on LC
   invariance), n = 8..11.  For each random graph G without isolated vertices and each
   vertex i, compares m(G) with m(G*i).  Also checks m(G) >= F(n).
   usage: ./t10_lc_random n samples seed */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n; static unsigned adj[12];
static unsigned long long s[2];
static unsigned long long rnd(void){ unsigned long long a=s[0], b=s[1]; s[0]=b; a^=a<<23; s[1]=a^b^(a>>17)^(b>>26); return s[1]+b; }
static int cnt[2048]; static unsigned par[2048];
static long long F(int k){ return (k%2==0)? (1LL<<(k/2)) : 3*(1LL<<((k-3)/2)); }
static int mval(const unsigned *a){
  unsigned NS=1u<<n, full=NS-1;
  par[0]=0;
  for(unsigned S=1;S<NS;S++){ int v=__builtin_ctz(S); unsigned col=0; /* column v: vertices adjacent to v */
    col=a[v]; par[S]=par[S&(S-1)]^col; }
  memset(cnt,0,sizeof(int)*NS);
  for(unsigned S=0;S<NS;S++){ unsigned base=par[S]&S, C=full&~S, T=C; for(;;){ cnt[base|T]++; if(!T) break; T=(T-1)&C; } }
  int mn=1<<30; for(unsigned l=0;l<NS;l++) if(cnt[l]<mn) mn=cnt[l];
  return mn;
}
int main(int argc,char**argv){
  n=atoi(argv[1]); long samples=atol(argv[2]); s[0]=strtoull(argv[3],0,10)*2654435761ULL+1; s[1]=88172645463325252ULL;
  for(int t=0;t<20;t++) rnd();
  long done=0, fail=0, pairs=0, extremal=0; int hist[64]; memset(hist,0,sizeof hist);
  while(done<samples){
    int thr = 10 + (int)(rnd()%55);       /* edge probability thr/100 */
    memset(adj,0,sizeof adj);
    for(int u=0;u<n;u++) for(int v=u+1;v<n;v++) if((int)(rnd()%100)<thr){ adj[u]|=1u<<v; adj[v]|=1u<<u; }
    int iso=0; for(int v=0;v<n;v++) if(!adj[v]) iso=1;
    if(iso) continue;
    done++;
    int m0=mval(adj);
    if(m0<F(n)){ printf("BOUND VIOLATED\n"); return 1; }
    if(m0==F(n)) extremal++;
    for(int i=0;i<n;i++){
      if(__builtin_popcount(adj[i])<2) continue;
      unsigned b[12]; memcpy(b,adj,sizeof b);
      for(int u=0;u<n;u++) if(adj[i]>>u&1) b[u]^= adj[i]&~(1u<<u);
      int m1=mval(b); pairs++;
      if(m1!=m0){ fail++; if(fail<=5){ printf("COUNTEREXAMPLE n=%d i=%d m(G)=%d m(G*i)=%d adj:",n,i,m0,m1); for(int v=0;v<n;v++) printf(" %u",adj[v]); printf("\n"); } }
    }
  }
  printf("n=%d random graphs=%ld (m(G)=F(n) for %ld of them) LC pairs tested=%ld mismatches=%ld\n",n,done,extremal,pairs,fail);
  return 0;
}
