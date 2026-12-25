// Polynomials f with L f=-mu f nearly, f=1 on x+y=1, x=I1/c, y=I2/c, L=1/2(a_ij d_ij + b_i d_i) (quadruple precision, no proof needed: the errors are bounded later)
// Usage: E1=.. E2=.. make_functions cor.txt c 0 M z1 z2 ...   (z>0: mu=z^2/2, z<0: mu=-z^2/2). Output: fam.txt
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <algorithm>
#include <quadmath.h>
#include <omp.h>
using namespace std;typedef __float128 Q;typedef vector<Q> V;
#ifndef DD
#define DD 78
#endif
const int D=DD;inline int ix(int i,int j){return (i+j)*(i+j+1)/2+j;}const int S=(D+1)*(D+2)/2;
struct T{int w,i,j;Q v;};vector<T> co;Q cc,E1=0,E2=0;/* added drift: L+E1 d1+E2 d2 */
// phi_l(mu): L phi=-mu phi in units of c, harmonic seed of degree l
V phi(int l,Q mu){V f(S,0);if(l==0)f[0]=1;
 for(int d=0;d<D;d++){V r(d+1,0);for(int j=0;j<=d;j++)r[j]=-mu*f[ix(d-j,j)];
  // nonlinear terms: 1/2 a_w d_w etc., degree>0
  for(auto&t:co){int n=t.i+t.j;int dd=t.w<3?2:1;int src=d-n+dd;if(src<0||src>d)continue;
   for(int j=0;j<=src;j++){int i=src-j;Q u=f[ix(i,j)];if(u==0)continue;int a=i,b=j;Q k=t.v/2;if(t.w==0){k*=i*(i-1);a-=2;}else if(t.w==1){k*=2*i*j;a--;b--;}else if(t.w==2){k*=j*(j-1);b-=2;}else if(t.w==3){k*=i;a--;}else{k*=j;b--;}if(k==0)continue;r[b+t.j]-=k*u;}}
  // solve L0 (s q)=r, q homogeneous of degree d; L0 x^i y^j=2i^2 x^{i-1}y^j+2j^2 x^i y^{j-1}
  // s q: g_j=q_j+q_{j-1} (index = power of y); L0: r_j=2(d+1-j)^2 g_j+2(j+1)^2 g_{j+1}
  V lo(d+1),di(d+1),up(d+1),q(d+1);for(int j=0;j<=d;j++){Q A=2*Q(d+1-j)*(d+1-j)+E1*(d+1-j),B=2*Q(j+1)*(j+1)+E2*(j+1);lo[j]=j?A:0;di[j]=A+B;up[j]=j<d?B:0;}
  for(int j=1;j<=d;j++){Q m=lo[j]/di[j-1];di[j]-=m*up[j-1];r[j]-=m*r[j-1];}for(int j=d;j>=0;j--)q[j]=(r[j]-(j<d?up[j]*q[j+1]:0))/di[j];
  for(int j=0;j<=d;j++){f[ix(d+1-j,j)]+=q[j];f[ix(d-j,j+1)]+=q[j];}
  if(d+1==l){Q b=1;for(int j=0;j<=l;j++){f[ix(l-j,j)]+=b;if(j<l)b*=-(2*Q(l-j)*(l-j)+E1*(l-j))/(2*Q(j+1)*(j+1)+E2*(j+1));}}}
 return f;}
Q ev(const V&f,Q x,Q y){Q s=0,px=1;V X(D+1),Y(D+1);X[0]=Y[0]=1;for(int i=1;i<=D;i++)X[i]=X[i-1]*x,Y[i]=Y[i-1]*y;(void)px;for(int d=D;d>=0;d--)for(int j=0;j<=d;j++)s+=f[ix(d-j,j)]*X[d-j]*Y[j];return s;}
int M;
double detv(Q mu,V*out,double*ratio){int n=M+1;vector<V>B(n,V(n)),F(n);for(int l=0;l<n;l++){F[l]=phi(l,mu);for(int p=0;p<n;p++){Q t=(1-cosq(M_PIq*(p+Q(.5))/n))/2;B[p][l]=ev(F[l],1-t,t);}}
 auto A=B;int sg=1;double lg=0;for(int k=0;k<n;k++){int p=k;for(int i=k;i<n;i++)if(fabsq(A[i][k])>fabsq(A[p][k]))p=i;if(p!=k)swap(A[p],A[k]),sg=-sg;if(A[k][k]<0)sg=-sg;lg+=log((double)fabsq(A[k][k])+1e-300);for(int i=k+1;i<n;i++){Q m=A[i][k]/A[k][k];for(int j=k;j<n;j++)A[i][j]-=m*A[k][j];}}
 if(out){ // null vector by inverse iteration
  V x(n,1);for(int it=0;it<3;it++){auto G=B;V r=x;for(int k=0;k<n;k++){int p=k;for(int i=k;i<n;i++)if(fabsq(G[i][k])>fabsq(G[p][k]))p=i;swap(G[p],G[k]);swap(r[p],r[k]);if(G[k][k]==0)G[k][k]=1e-30Q;for(int i=k+1;i<n;i++){Q m=G[i][k]/G[k][k];for(int j=k;j<n;j++)G[i][j]-=m*G[k][j];r[i]-=m*r[k];}}for(int k=n-1;k>=0;k--){for(int j=k+1;j<n;j++)r[k]-=G[k][j]*x[j];x[k]=r[k]/G[k][k];}Q m=0;for(Q u:x)if(fabsq(u)>fabsq(m))m=u;for(Q&u:x)u/=m;}
  *out=V(S,0);for(int l=0;l<n;l++)for(int i=0;i<S;i++)(*out)[i]+=x[l]*F[l][i];if(ratio)*ratio=(double)x[0];}
 return sg*exp(lg/n);}
int main(int c,char**v){cc=strtoflt128(v[2],0);E1=strtoflt128(getenv("E1")?getenv("E1"):"0",0);E2=strtoflt128(getenv("E2")?getenv("E2"):"0",0);double jmax=atof(v[3]);M=atoi(v[4]);FILE*f=fopen(v[1],"r");char s[300],nm[9],a[99],b[99];int e[4];while(fgets(s,300,f)){sscanf(s,"%s %d %d %d %d %s %s",nm,e,e+1,e+2,e+3,a,b);if(nm[0]>'Z'){int w=nm[0]=='a'?(!strcmp(nm,"a11")?0:!strcmp(nm,"a12")?1:2):(nm[1]=='1'?3:4);Q x=strtoflt128(a,0);int n=e[0]+e[1];if(n<=(w<3?1:0)||x==0)continue;co.push_back({w,e[0],e[1],x*powq(cc,n-(w<3?1:0))});}}

 // family: L f=-mu f, f=1 on x+y=1; next arguments: z>0 -> mu=z^2/2, z<0 -> mu=-z^2/2
 vector<double>zs;for(int i=5;i<c;i++)zs.push_back(atof(v[i]));vector<V>out(zs.size());vector<double>er(zs.size());int n=M+1;
 #pragma omp parallel for schedule(dynamic)
 for(int k=0;k<(int)zs.size();k++){Q mu=Q(zs[k])*zs[k]/2;if(zs[k]<0)mu=-mu;vector<V>B(n,V(n)),F(n);V r(n,1);for(int l=0;l<n;l++){F[l]=phi(l,mu);Q m=ev(F[l],1,0);for(Q&u:F[l])u/=m;for(int p=0;p<n;p++){Q t=(1-cosq(M_PIq*(p+Q(.5))/n))/2;B[p][l]=ev(F[l],1-t,t);}}
  for(int a=0;a<n;a++){int p=a;for(int i=a;i<n;i++)if(fabsq(B[i][a])>fabsq(B[p][a]))p=i;swap(B[p],B[a]);swap(r[p],r[a]);for(int i=a+1;i<n;i++){Q m=B[i][a]/B[a][a];for(int j=a;j<n;j++)B[i][j]-=m*B[a][j];r[i]-=m*r[a];}}
  for(int a=n-1;a>=0;a--){for(int j=a+1;j<n;j++)r[a]-=B[a][j]*r[j];r[a]/=B[a][a];}
  out[k]=V(S,0);for(int l=0;l<n;l++)for(int i=0;i<S;i++)out[k][i]+=r[l]*F[l][i];er[k]=0;for(int p=0;p<=60;p++){Q t=Q(p)/60;er[k]=max(er[k],(double)fabsq(ev(out[k],1-t,t)-1));}}
 FILE*g=fopen("fam.txt","w");{char p[64],q[64];quadmath_snprintf(p,64,"%.20Qe",E1);quadmath_snprintf(q,64,"%.20Qe",E2);fprintf(g,"DRIFT %s %s\n",p,q);}for(size_t k=0;k<zs.size();k++){printf("z=%g f(0)=%.4e edge-1 %.1e\n",zs[k],(double)out[k][0],er[k]);char t[64];Q mu=Q(zs[k])*zs[k]/2;if(zs[k]<0)mu=-mu;quadmath_snprintf(t,64,"%.34Qe",mu);fprintf(g,"MODE %s\n",t);for(int i=0;i<=D;i++)for(int j=0;i+j<=D;j++)if(out[k][ix(i,j)]!=0){quadmath_snprintf(t,64,"%.34Qe",out[k][ix(i,j)]);fprintf(g,"%d %d %s\n",i,j,t);}}}
