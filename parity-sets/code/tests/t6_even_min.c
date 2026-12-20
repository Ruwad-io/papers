/* Theorem 5.3 test: e(G) = # induced subgraphs with all degrees even (= Q(G;4)/2^n).
   For every graph without isolated vertices on n vertices (graph6, stdin), compute e(G) by a Gray-code
   walk, and report min e(G), the lower bound L(n) = sum_k C(n,k) 2^{-min(k,n-k)}, and the number
   of graphs with e(G) = L(n) (only possible when L(n) is an integer). */
#include <stdio.h>
#include <string.h>
static int n; static unsigned adj[32];
static void parse(const char *s){ n = s[0]-63; memset(adj,0,sizeof adj); const char*p=s+1; int bit=6, v=0;
  for(int j=1;j<n;j++) for(int i=0;i<j;i++){ if(bit==6){v=*p++-63;bit=0;} int b=(v>>(5-bit))&1; bit++; if(b){adj[i]|=1u<<j;adj[j]|=1u<<i;}}}
int main(){ char line[256]; long long cnt=0; long mn=1L<<40; long long nmin=0, neqL=0; double L=0; char ex[64]="";
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\n")]=0; parse(line); cnt++;
    if(cnt==1){ double c=1; for(int k=0;k<=n;k++){ L += c / (double)(1u<<(k<n-k?k:n-k)); c = c*(n-k)/(k+1);} }
    unsigned x=0, ax=0; long e=1; /* x=0 counted */
    for(unsigned g=1; g < (1u<<n); g++){ int i=__builtin_ctz(g); x ^= 1u<<i; ax ^= adj[i]; if((ax & x)==0) e++; }
    if(e<mn){mn=e;nmin=0;strcpy(ex,line);} if(e==mn)nmin++;
    if((double)e < L - 1e-9) printf("VIOLATION %s e=%ld L=%f\n",line,e,L);
    if((double)e > L-1e-9 && (double)e < L+1e-9) neqL++; }
  printf("n=%d graphs=%lld  min e(G)=%ld (attained by %lld graphs, e.g. %s)  L(n)=%.4f  (3/2)^n=%.4f  graphs with e=L(n): %lld\n",
         n,cnt,mn,nmin,ex,L, __builtin_powi(1.5,n), neqL);
  return 0;}
