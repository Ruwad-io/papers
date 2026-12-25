/* t9_exhaustive.c -- exhaustive checks over ALL labelled graphs without isolated
   vertices on n = 2..7 vertices, all prescriptions l.
   A1  N_0 <= 2^{n-1}+1, equality iff G = K_n, a star, or 2K_2
   A2  l != 0: N_l <= 2^{n-1}, equality iff n = 2, or (K_n, l = 1), or (star, l = e_centre)
   A3  l != 0: N_0 - N_l >= (3/2)^{n-1-d}, d = min degree over supp(l)
   A4  n even: N_1 = 2^{n/2}  iff  G is a corona H o K_1
   A5  n odd : (exists w: G-w corona, N(w) nonempty inside the core)  =>  N_1 = F(n);
       counts the extremal graphs outside this family
   B   m(G) = min_l N_l(G) is invariant under local complementation (n <= 7)
   usage: ./t9_exhaustive nmax */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n, adj[8], deg[8];
static long long F(int k){ if(k==0) return 1; return (k%2==0)? (1LL<<(k/2)) : 3*(1LL<<((k-3)/2)); }
static int pc(unsigned x){ return __builtin_popcount(x); }

/* corona test on the vertex set W (bitmask) of the current graph, induced subgraph;
   returns 1 iff G[W] has no isolated vertex and every vertex of degree >= 2 has exactly
   one leaf neighbour.  If forb != 0: additionally there must be a choice of core such
   that forb is inside the core (forb = N(w) cap W). */
static int corona(unsigned W, unsigned forb){
  int d[8];
  for(int v=0; v<n; v++) if(W>>v&1){ d[v]=pc(adj[v]&W); if(d[v]==0) return 0; }
  for(int v=0; v<n; v++) if((W>>v&1) && d[v]>=2){
    int c=0; for(int u=0; u<n; u++) if((adj[v]&W)>>u&1 && d[u]==1) c++;
    if(c!=1) return 0;
  }
  if(forb){
    for(int v=0; v<n; v++) if((W>>v&1) && d[v]==1 && (forb>>v&1)){
      /* a leaf adjacent to w: allowed only if its neighbour is a leaf too (K_2 component)
         and that neighbour is not adjacent to w */
      int u=__builtin_ctz(adj[v]&W);
      if(d[u]!=1 || (forb>>u&1)) return 0;
    }
  }
  return 1;
}

int main(int argc,char**argv){
  int nmax = argc>1? atoi(argv[1]) : 7;
  for(n=2; n<=nmax; n++){
    int ne=n*(n-1)/2, eu[21], ev[21], k=0, eid[8][8];
    for(int u=0;u<n;u++) for(int v=u+1;v<n;v++){ eu[k]=u; ev[k]=v; eid[u][v]=eid[v][u]=k; k++; }
    unsigned NS=1u<<n, full=NS-1;
    unsigned char *mtab = malloc(1u<<ne);   /* m(G), 0 if isolated vertex */
    long long ngraphs=0, failA1=0, failA2=0, failA3=0, failA4=0, failA5=0, eqA1=0, eqA2=0, ext1=0, ext1fam=0, ncor=0;
    long long minratio_num=1, minratio_den=0; /* track min of (N0-Nl)/(3/2)^{n-1-d} */
    double minratio=1e18;
    static int cnt[128]; static unsigned par[128];
    for(unsigned m=0; m<(1u<<ne); m++){
      memset(adj,0,sizeof adj);
      for(int e=0;e<ne;e++) if(m>>e&1){ adj[eu[e]]|=1<<ev[e]; adj[ev[e]]|=1<<eu[e]; }
      int iso=0; for(int v=0;v<n;v++){ deg[v]=pc(adj[v]); if(!deg[v]) iso=1; }
      if(iso){ mtab[m]=0; continue; }
      ngraphs++;
      for(unsigned S=0;S<NS;S++){ unsigned p=0; for(int v=0;v<n;v++) if(pc(adj[v]&S)&1) p|=1u<<v; par[S]=p; }
      memset(cnt,0,sizeof(int)*NS);
      for(unsigned S=0;S<NS;S++){
        unsigned base=par[S]&S, C=full&~S, T=C;
        for(;;){ cnt[base|T]++; if(!T) break; T=(T-1)&C; }
      }
      int mn=1<<30; for(unsigned l=0;l<NS;l++) if(cnt[l]<mn) mn=cnt[l];
      mtab[m]=(unsigned char)mn;
      if(mn < F(n)) { printf("BOUND VIOLATED n=%d m=%u\n",n,m); return 1; }
      int isK=1, centre=-1, isStar=0, is2K2=(n==4);
      for(int v=0;v<n;v++){ if(deg[v]!=n-1) isK=0; if(deg[v]!=1) is2K2=0; }
      { int big=0, ones=0; for(int v=0;v<n;v++){ if(deg[v]==n-1){big++; centre=v;} if(deg[v]==1) ones++; }
        isStar = (n==2) || (big==1 && ones==n-1); }
      long long up=(1LL<<(n-1));
      /* A1 */
      if(cnt[0] > up+1) failA1++;
      if((cnt[0]==up+1) != (isK||isStar||is2K2)) failA1++;
      if(cnt[0]==up+1) eqA1++;
      /* A2, A3 */
      for(unsigned l=1;l<NS;l++){
        if(cnt[l]>up) failA2++;
        int expect = (n==2) || (isK && l==full) || (isStar && n>=3 && l==(1u<<centre));
        if((cnt[l]==up)!=expect) failA2++;
        if(cnt[l]==up) eqA2++;
        int d=99; for(int v=0;v<n;v++) if((l>>v&1) && deg[v]<d) d=deg[v];
        long long lhs=(long long)(cnt[0]-cnt[l])<<(n-1-d), rhs=1; for(int t=0;t<n-1-d;t++) rhs*=3;
        if(lhs<rhs) failA3++;
        double r=(double)lhs/(double)rhs; if(r<minratio) minratio=r;
      }
      /* A4, A5 */
      int cor=corona(full,0);
      if(n%2==0){
        if(cor) ncor++;
        if((cnt[full]==F(n))!=cor) failA4++;
        if(cnt[full]==F(n)) ext1++;
      } else {
        int fam=0;
        for(int w=0;w<n && !fam;w++){ unsigned W=full&~(1u<<w); if(corona(W,adj[w])) fam=1; }
        if(fam && cnt[full]!=F(n)) failA5++;
        if(cnt[full]==F(n)){ ext1++; if(fam) ext1fam++; }
      }
    }
    /* B: local complementation invariance of m(G) */
    long long failB=0, pairsB=0;
    for(unsigned m=0; m<(1u<<ne); m++){
      if(!mtab[m]) continue;
      memset(adj,0,sizeof adj);
      for(int e=0;e<ne;e++) if(m>>e&1){ adj[eu[e]]|=1<<ev[e]; adj[ev[e]]|=1<<eu[e]; }
      for(int i=0;i<n;i++){
        unsigned m2=m;
        for(int u=0;u<n;u++) for(int v=u+1;v<n;v++) if((adj[i]>>u&1)&&(adj[i]>>v&1)) m2^=1u<<eid[u][v];
        pairsB++; if(mtab[m2]!=mtab[m]) failB++;
      }
    }
    printf("n=%d labelled graphs(delta>=1)=%lld | A1 fail=%lld (equality cases %lld) | A2 fail=%lld (equality cases %lld) | A3 fail=%lld (min ratio %.4f) | A4 fail=%lld | A5 fail=%lld | l=1 extremal labelled=%lld (coronas %lld, odd family %lld) | B fail=%lld of %lld\n",
      n, ngraphs, failA1, eqA1, failA2, eqA2, failA3, minratio, failA4, failA5, ext1, ncor, ext1fam, failB, pairsB);
    fflush(stdout);
    free(mtab);
  }
  return 0;
}
