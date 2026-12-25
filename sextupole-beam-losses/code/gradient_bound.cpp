// Proves |grad I_i|^2 <= kap_i (I_i+eps) for |z|<=R, I1<=c1(1+d), I2<=Y(1+d). Tree of cubes in dimension 4, expansion at the centre.
// Usage: gradient_bound R c1 Y d kap1 kap2 eps hmin/R
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <vector>
#include <algorithm>
#include <omp.h>
using namespace std;
struct Mo{int e[4];double r,i;};vector<Mo>mo[2];double tail[2]={0,0},M2[2]={0,0},R,a,c1,Y,d,sg,zq,mq;int T;double C1,S1,C2,S2;const int dG=12;
static void ev(const double*z,int w,double&f,double*g){double P[4][dG+1][2];double q[2][2]={{z[0],-z[1]},{z[2],-z[3]}};for(int k=0;k<2;k++){P[2*k][0][0]=P[2*k+1][0][0]=1;P[2*k][0][1]=P[2*k+1][0][1]=0;for(int j=1;j<=dG;j++){double x=P[2*k][j-1][0],y=P[2*k][j-1][1];double u=x*q[k][0]-y*q[k][1],v=x*q[k][1]+y*q[k][0];P[2*k][j][0]=P[2*k+1][j][0]=u;P[2*k][j][1]=v;P[2*k+1][j][1]=-v;}}
 // F=Re sum c A(z1,b1)B(z2,b2); d/dx=D+Db, d/dp=-i(D-Db)
 f=0;g[0]=g[1]=g[2]=g[3]=0;auto mul=[](const double*x,const double*y,double*o){double r=x[0]*y[0]-x[1]*y[1],i=x[0]*y[1]+x[1]*y[0];o[0]=r;o[1]=i;};
 for(auto&m:mo[w]){double A[2],B[2],c[2]={m.r,m.i},t[2],s[2];mul(P[0][m.e[0]],P[1][m.e[1]],A);mul(P[2][m.e[2]],P[3][m.e[3]],B);mul(c,B,t);mul(A,t,s);f+=s[0];double D[2]={0,0},E[2]={0,0};
  if(m.e[0]){mul(P[0][m.e[0]-1],P[1][m.e[1]],D);D[0]*=m.e[0];D[1]*=m.e[0];}if(m.e[1]){mul(P[0][m.e[0]],P[1][m.e[1]-1],E);E[0]*=m.e[1];E[1]*=m.e[1];}double u[2]={D[0]+E[0],D[1]+E[1]},v[2]={D[1]-E[1],-(D[0]-E[0])};mul(u,t,s);g[0]+=s[0];mul(v,t,s);g[1]+=s[0];
  mul(c,A,t);D[0]=D[1]=E[0]=E[1]=0;if(m.e[2]){mul(P[2][m.e[2]-1],P[3][m.e[3]],D);D[0]*=m.e[2];D[1]*=m.e[2];}if(m.e[3]){mul(P[2][m.e[2]],P[3][m.e[3]-1],E);E[0]*=m.e[3];E[1]*=m.e[3];}double u2[2]={D[0]+E[0],D[1]+E[1]},v2[2]={D[1]-E[1],-(D[0]-E[0])};mul(u2,t,s);g[2]+=s[0];mul(v2,t,s);g[3]+=s[0];}}

double kap[2],eps,G1[2]={0,0},tg[2]={0,0};
static void rec(const double*z,double h,long&n,long&bad,double hmin,int todo){n++;double rho=2*h,n2=0;for(int i=0;i<4;i++)n2+=z[i]*z[i];if(sqrt(n2)-rho>R)return;
 if(sqrt(n2)+rho<=R*1.05){double f[2],g[2][4],e[2],L[2];for(int w=0;w<2;w++){ev(z,w,f[w],g[w]);double l=0,q=0;for(double t:g[w])l+=fabs(t),q+=t*t;L[w]=sqrt(q);e[w]=l*h+M2[w]*rho*rho/2+tail[w]+1e-11;if(f[w]-e[w]>(w?Y:c1)*(1+d))return;}
  // |grad I|<= L+M2 rho+tg: I(z)>=f-L rho-M2 rho^2/2-tail
  for(int w=0;w<2;w++)if(todo>>w&1){double u=L[w]+M2[w]*rho+tg[w];
   // P=kap(I+eps)-|grad|^2, |grad P|<=u(kap+2 M2)
   double P=kap[w]*(f[w]-tail[w]+eps)-(L[w]+tg[w])*(L[w]+tg[w])-u*(kap[w]+2*M2[w])*rho-1e-11;if(P>=0)todo&=~(1<<w);}
  if(!todo)return;}
 if(h<hmin){bad++;return;}
 for(int m=0;m<16;m++){double y[4];for(int i=0;i<4;i++)y[i]=z[i]+((m>>i&1)?h/2:-h/2);rec(y,h/2,n,bad,hmin,todo);}}
// 64-bit FNV-1a fingerprint of a file: ties contact.txt, grad.txt and maj.txt to the same inv.txt
static unsigned long long empreinte(const char*fn){FILE*f=fopen(fn,"rb");if(!f)abort();unsigned long long h=14695981039346656037ull;int c;while((c=getc(f))!=EOF){h^=c;h*=1099511628211ull;}fclose(f);return h;}
int main(int c,char**v){R=atof(v[1]);c1=atof(v[2]);Y=atof(v[3]);d=atof(v[4]);kap[0]=atof(v[5]);kap[1]=atof(v[6]);eps=atof(v[7]);double hmin=R*atof(v[8]);
 FILE*g=fopen("inv.txt","r");char s[300],nm[9],x[99],y[99];int e[4];double Rp=R*1.05;while(fgets(s,300,g)){sscanf(s,"%s %d %d %d %d %s %s",nm,e,e+1,e+2,e+3,x,y);int w=nm[1]-'1',t=e[0]+e[1]+e[2]+e[3];double k=(e[0]==e[1]&&e[2]==e[3])?1:2,r=k*atof(x),i=k*atof(y),A=hypot(r,i)*(1+1e-12);M2[w]+=A*t*(t-1)*pow(Rp,t-2);if(t>dG){tail[w]+=A*pow(Rp,t);tg[w]+=A*t*pow(Rp,t-1);}else mo[w].push_back({{e[0],e[1],e[2],e[3]},r,i});}
 const int K=16;double H=R/K;long n=0,bad=0;
 #pragma omp parallel for schedule(dynamic,8) reduction(+:n,bad)
 for(int i=0;i<K*K*K*K;i++){double z[4]={-R+H*(2*(i%K)+1),-R+H*(2*(i/K%K)+1),-R+H*(2*(i/K/K%K)+1),-R+H*(2*(i/K/K/K)+1)};rec(z,H,n,bad,hmin,3);}
 printf("nodes %ld, failures %ld\n",n,bad);if(bad)return 1;g=fopen("grad.txt","w");fprintf(g,"%.17g %.17g %.17g %.17g %.17g %016llx\n",kap[0],kap[1],eps,c1*(1+d),Y*(1+d),empreinte("inv.txt"));return 0;}
