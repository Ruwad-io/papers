// Contact lemma. For every z with c1<=I1(z)<=c1(1+d), I2(z)<=Y(1+d), |z|<=R: there is k<=T with |x_k|>a, with probability >= 1-p,
// for the noisy orbit z_{j+1}=F(z_j)+sigma xi_j. Tree of cubes in dimension 4, orbit of the centre + differential + quadratic remainder.
// Usage: contact nu_x nu_y R a c1/a^2 Y/a^2 d sigma zq T hmin/a mq/sigma packets packet pmax
// p = (1-Phi(zq)) + P(sup_j |M_j|>mq sigma), et P(sup|M_j|>r sigma)<=(v/4)^2 e^{2-v/2}, v=r^2/sum N^2 (Doob, dimension 4).
// u_k = J_k u_0 + J_k M_k + r_k, M_k=sum J_j^{-1} sigma xi_j, |r_k|<=N_k sum_{j<k} N_{j+1}|u_j|^2, N_j>=|J_j|=|J_j^{-1}| (F symplectic, quadratic part of F: |Q(u)|<=|u|^2).
// Rounding margins (double precision, u=1.1e-16), justified in the paper (section on the contact lemma): 1e-9 on x_k, 1e-12 added to the noise, factor 1+1e-5 on N
// (ill-conditioned when J is close to an isometry), 1e-11 on the polynomials. They assume coordinates <=0.1 and N<=2: a cube whose orbit leaves this range is refused.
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
struct St{long n=0,ok=0,fail=0,orb=0;int kmax=0;double nmax=0,smax=0;};
static bool orbite(const double*z0,double h,St&s){double z[4]={z0[0],z0[1],z0[2],z0[3]},J[4][4]={{1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1}},N=1,rho=2*h,S=0,r=0,V=0;s.orb++;
 for(int k=0;k<=T;k++){double row=0,l1=0;for(int i=0;i<4;i++){row+=J[0][i]*J[0][i];l1+=fabs(J[0][i]);}
  double sd=sg*sqrt(row*V);if(fabs(z[0])-l1*h-r-zq*sd-1e-9>a){s.kmax=max(s.kmax,k);s.nmax=max(s.nmax,N);s.smax=max(s.smax,V);return true;}
  if(k==T||r>.1*a)break;double u=N*(rho+mq+1e-12)+r;
  double x=z[0],y=z[2],P=z[1]+x*x-y*y,Q=z[3]-2*x*y;z[0]=C1*x+S1*P;z[1]=C1*P-S1*x;z[2]=C2*y+S2*Q;z[3]=C2*Q-S2*y;double F=0;
  for(int i=0;i<4;i++){double X=J[0][i],YY=J[2][i],p=J[1][i]+2*x*X-2*y*YY,q=J[3][i]-2*y*X-2*x*YY;J[0][i]=C1*X+S1*p;J[1][i]=C1*p-S1*X;J[2][i]=C2*YY+S2*q;J[3][i]=C2*q-S2*YY;}
  for(auto&w:J)for(double t:w)F+=t*t;double A=max(2.,F-2);N=sqrt((A+sqrt(A*A-4))/2)*(1+1e-5);if(N>2)return false;for(double t:z)if(!(fabs(t)<=.1))return false;S+=N*u*u;r=N*S;V+=N*N;}
 return false;}
static void rec(const double*z,double h,St&s,double hmin,FILE*ff){s.n++;double rho=2*h,f,g[4],n2=0;for(int i=0;i<4;i++)n2+=z[i]*z[i];if(sqrt(n2)-rho>R)return;if(fabs(z[0])-h>a)return; // already lost
 bool in=sqrt(n2)+rho<=R*1.05;
 if(in)for(int w=0;w<2;w++){ev(z,w,f,g);double l=0;for(double t:g)l+=fabs(t);double e=l*h+M2[w]*rho*rho/2+tail[w]+1e-11;if(f+e<(w?-1:c1)||f-e>(w?Y:c1)*(1+d))return;}
 if(h<.1*a&&orbite(z,h,s)){s.ok++;return;}
 if(h<hmin){s.fail++;
  #pragma omp critical
  if(ff){ev(z,0,f,g);double f1=f;ev(z,1,f,g);fprintf(ff,"%g %g %g %g  %g %g\n",z[0],z[1],z[2],z[3],f1/a/a,f/a/a);}
  return;}
 for(int m=0;m<16;m++){double y[4];for(int i=0;i<4;i++)y[i]=z[i]+((m>>i&1)?h/2:-h/2);rec(y,h/2,s,hmin,ff);}}
// 64-bit FNV-1a fingerprint of a file: ties contact.txt, grad.txt and maj.txt to the same inv.txt
static unsigned long long empreinte(const char*fn){FILE*f=fopen(fn,"rb");if(!f)abort();unsigned long long h=14695981039346656037ull;int c;while((c=getc(f))!=EOF){h^=c;h*=1099511628211ull;}fclose(f);return h;}
int main(int c,char**v){double n1=atof(v[1]),n2=atof(v[2]);R=atof(v[3]);a=atof(v[4]);c1=atof(v[5])*a*a;Y=atof(v[6])*a*a;d=atof(v[7]);sg=atof(v[8]);zq=atof(v[9]);T=atoi(v[10]);double hmin=a*atof(v[11]);mq=atof(v[12])*sg;int div=c>13?atoi(v[13]):1,res=c>14?atoi(v[14]):0;double pmax=c>15?atof(v[15]):1;C1=cos(2*M_PI*n1);S1=sin(2*M_PI*n1);C2=cos(2*M_PI*n2);S2=sin(2*M_PI*n2);
 FILE*g=fopen("inv.txt","r");char s[300],nm[9],x[99],y[99];int e[4];double Rp=R*1.05;while(fgets(s,300,g)){sscanf(s,"%s %d %d %d %d %s %s",nm,e,e+1,e+2,e+3,x,y);int w=nm[1]-'1',t=e[0]+e[1]+e[2]+e[3];double k=(e[0]==e[1]&&e[2]==e[3])?1:2,r=k*atof(x),i=k*atof(y),A=hypot(r,i)*(1+1e-12);M2[w]+=A*t*(t-1)*pow(Rp,t-2);if((e[2]+e[3])&1){puts("symmetry");return 2;}if(t>dG)tail[w]+=A*pow(Rp,t);else mo[w].push_back({{e[0],e[1],e[2],e[3]},r,i});}
 printf("M2 %.3f %.3f tails %.1e %.1e, monomials %zu %zu\n",M2[0],M2[1],tail[0],tail[1],mo[0].size(),mo[1].size());
 const int K=24;double H=R/K;long tot=0;St S;FILE*ff=div>1?0:fopen("failures.txt","w");double t0=omp_get_wtime();
 #pragma omp parallel
 {St s;
 #pragma omp for schedule(dynamic,8)
 for(int i=0;i<K*K*K*K;i++){if(i%div!=res||i/K/K/K<K/2)continue; // symmetry (y,q)->(-y,-q): q>=0 is enough
  double z[4]={-R+H*(2*(i%K)+1),-R+H*(2*(i/K%K)+1),-R+H*(2*(i/K/K%K)+1),-R+H*(2*(i/K/K/K)+1)};rec(z,H,s,hmin,ff);}
 #pragma omp critical
 {S.n+=s.n;S.ok+=s.ok;S.fail+=s.fail;S.orb+=s.orb;S.kmax=max(S.kmax,s.kmax);S.nmax=max(S.nmax,s.nmax);S.smax=max(S.smax,s.smax);}}
 // failure probability p of the two events (the sum of N^2 is the maximum over the cubes of the packet)
 double vd=mq*mq/sg/sg/(S.smax*(1+1e-9)),p=(erfc(zq/sqrt(2.))/2+(vd>=4?vd*vd/16*exp(2-vd/2):1))*(1+1e-9);bool bon=S.fail==0&&S.n>0&&p<=pmax;
 (void)tot;printf("PARAM nu1=%s nu2=%s R=%s a=%s c1=%s Y=%s d=%s sigma=%s zq=%s T=%s mq=%s inv=%016llx\n",v[1],v[2],v[3],v[4],v[5],v[6],v[7],v[8],v[9],v[10],v[12],empreinte("inv.txt"));
 printf("packet %d/%d: nodes %ld, certified cubes %ld, orbits %ld, FAILURES %ld ; k max %d, |J| max %.3f, sum N^2 max %.1f ; p <= %.3e %s ; %.0fs\n",res,div,S.n,S.ok,S.orb,S.fail,S.kmax,S.nmax,S.smax,p,bon?"OK":"REFUSED",omp_get_wtime()-t0);return !bon;}
