/* For each graph G (graph6 on stdin): compute, for every sigma in {X,Y,Z}^n,
   c(G,sigma) = #{v in F_2^n : for all i, (v_i,(Av)_i) != sigma_i}, X=(1,0), Y=(1,1), Z=(0,1).
   c is the number of stabilizer elements of the graph state avoiding sigma_i at qubit i;
   sigma in {X,Y}^n is exactly N(A,h) with h_i = [sigma_i = X].
   Output: min over {X,Y}^n, min over {X,Y,Z}^n; count of graphs where they differ. */
#include <stdio.h>
#include <string.h>
static int n; static unsigned adj[32];
static void parse(const char *s){ n = s[0]-63; memset(adj,0,sizeof adj); const char*p=s+1; int bit=6, v=0;
  for(int j=1;j<n;j++) for(int i=0;i<j;i++){ if(bit==6){v=*p++-63;bit=0;} int b=(v>>(5-bit))&1; bit++; if(b){adj[i]|=1u<<j;adj[j]|=1u<<i;}}}
int main(){ char line[256]; static unsigned Av[1<<12]; long long cnt=0, diff=0; int gXY=1<<30, gAll=1<<30;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\n")]=0; parse(line); cnt++; int M=1<<n;
    for(int v=0;v<M;v++){unsigned u=0; for(int i=0;i<n;i++) if(__builtin_popcount(adj[i]&v)&1) u|=1u<<i; Av[v]=u;}
    int S=1; for(int i=0;i<n;i++) S*=3; int mXY=1<<30, mAll=1<<30;
    for(int s=0;s<S;s++){ /* digit 0=X,1=Y,2=Z */ unsigned fx=0,fz=0,isZ=0; int t=s, xy=1;
      for(int i=0;i<n;i++){int d=t%3;t/=3; if(d==0){fx|=1u<<i;} else if(d==1){fx|=1u<<i; fz|=1u<<i;} else {fz|=1u<<i; isZ|=1u<<i; xy=0;}}
      int c=0; for(int v=0;v<M;v++){ unsigned x=v, z=Av[v];
        /* position i bad if (x_i,z_i)==sigma_i : x_i==fx_i and z_i==fz_i and sigma_i != I */
        unsigned bad = ~(x^fx) & ~(z^fz) & ((1u<<n)-1); c += (bad==0); }
      if(c<mAll)mAll=c; if(xy && c<mXY)mXY=c; }
    if(mXY!=mAll) diff++; if(mXY<gXY)gXY=mXY; if(mAll<gAll)gAll=mAll; }
  printf("n=%d graphs=%lld  min over {X,Y}^n=%d  min over {X,Y,Z}^n=%d  graphs where the two minima differ=%lld\n",n,cnt,gXY,gAll,diff);}
