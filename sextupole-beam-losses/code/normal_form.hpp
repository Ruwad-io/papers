// Polynomials in (z1,b1,z2,b2), z=x-ip, b=conj(z); F = rotation o kick, kick: px+=x^2-y^2, py+=-2xy
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <array>
#include <algorithm>
#include <functional>
#include <quadmath.h>
#include <omp.h>
using namespace std;
template<class T>struct C{T r,i;};
template<class T>inline C<T> operator+(C<T>a,C<T>b){return{a.r+b.r,a.i+b.i};}
template<class T>inline C<T> operator*(C<T>a,C<T>b){return{a.r*b.r-a.i*b.i,a.r*b.i+a.i*b.r};}
inline double Sn(double x){return sin(x);}inline double Cs(double x){return cos(x);}inline __float128 Sn(__float128 x){return sinq(x);}inline __float128 Cs(__float128 x){return cosq(x);}
struct Ix{int D;vector<array<signed char,4>>e;vector<int>beg;vector<int>id;int S;
 Ix(int D):D(D){S=D+1;id.assign((size_t)S*S*S*S,-1);for(int d=0;d<=D;d++){beg.push_back(e.size());for(int a=0;a<=d;a++)for(int b=0;a+b<=d;b++)for(int c=0;a+b+c<=d;c++){int q=d-a-b-c;id[at(a,b,c,q)]=e.size();e.push_back({(signed char)a,(signed char)b,(signed char)c,(signed char)q});}}beg.push_back(e.size());}
 size_t at(int a,int b,int c,int d)const{return ((size_t(a)*S+b)*S+c)*S+d;}
 int g(int a,int b,int c,int d)const{return id[at(a,b,c,d)];}};
template<class T>struct NF{typedef C<T> K;typedef vector<K> P;int N;Ix X;T w1,w2;double maj=0;
 NF(int N,int D,T n1,T n2):N(N),X(D){T pi=T(M_PIq);w1=2*pi*n1;w2=2*pi*n2;}
 int size(){return X.e.size();}
 K ph(int j,int k){T a=w1*j+w2*k;return{Cs(a),Sn(a)};}
 // S <- S*Q (Q=Q1 or Q2), S has degrees in [l0,l1]
 void mulQ(P&S,int l0,int&l1,int q){P R(S.size(),K{0,0});int hi=min(l1,X.D-2);
  static const int t1[6][5]={{2,0,0,0,1},{1,1,0,0,2},{0,2,0,0,1},{0,0,2,0,-1},{0,0,1,1,-2},{0,0,0,2,-1}},t2[4][5]={{1,0,1,0,-2},{1,0,0,1,-2},{0,1,1,0,-2},{0,1,0,1,-2}};
  if(hi>=l0)for(int i=X.beg[l0];i<X.beg[hi+1];i++){K c=S[i];if(c.r==0&&c.i==0)continue;auto&e=X.e[i];int n=q==1?6:4;for(int k=0;k<n;k++){const int*t=q==1?t1[k]:t2[k];int j=X.g(e[0]+t[0],e[1]+t[1],e[2]+t[2],e[3]+t[3]);T f=T(t[4])/4;R[j].r+=c.r*f;R[j].i+=c.i*f;}}
  S.swap(R);l1=min(l1+2,X.D);}
 // D_a = -i d/dz_a + i d/db_a
 P der(const P&S,int l,int a){P R(S.size(),K{0,0});for(int i=X.beg[l];i<X.beg[l+1];i++){K c=S[i];if(c.r==0&&c.i==0)continue;auto e=X.e[i];int u=2*a,v=2*a+1;if(e[u]){auto f=e;f[u]--;int j=X.g(f[0],f[1],f[2],f[3]);T m=e[u];R[j].r+=c.i*m;R[j].i-=c.r*m;}if(e[v]){auto f=e;f[v]--;int j=X.g(f[0],f[1],f[2],f[3]);T m=e[v];R[j].r-=c.i*m;R[j].i+=c.r*m;}}return R;}
 // R += (homogeneous part l of I) o F
 void addF(P&R,const P&I,int l){P G(size(),K{0,0});bool nz=false;for(int i=X.beg[l];i<X.beg[l+1];i++){auto&e=X.e[i];G[i]=I[i]*ph(e[0]-e[1],e[2]-e[3]);nz|=I[i].r!=0||I[i].i!=0;}if(!nz)return;
  int J=min(l,X.D-l);vector<P> col(J+1);{P H=G;for(int j=0;j<=J;j++){col[j]=H;if(j<J){H=der(H,l-j,0);for(auto&c:H){c.r/=j+1;c.i/=j+1;}}}}
  vector<P> in(J+1);
  #pragma omp parallel for schedule(dynamic,1)
  for(int j1=0;j1<=J;j1++){int J2=J-j1;vector<P> t(J2+1);P H=col[j1];for(int j=0;j<=J2;j++){t[j]=H;if(j<J2){H=der(H,l-j1-j,1);for(auto&c:H){c.r/=j+1;c.i/=j+1;}}}
   P S=t[J2];int lo=l-j1-J2,hi=lo;for(int j=J2-1;j>=0;j--){mulQ(S,lo,hi,2);int a=X.beg[l-j1-j],b=X.beg[l-j1-j+1];for(int i=a;i<b;i++)S[i]=S[i]+t[j][i];hi=max(hi,l-j1-j);}
   int lo2=max(0,l-j1-J2);for(int k=0;k<j1;k++)mulQ(S,lo2,hi,1),lo2=lo2;in[j1]=S;}
  for(auto&S:in)for(int i=0;i<size();i++)R[i]=R[i]+S[i];}
 // solves X o F - X + rhs = 0 degree by degree; the resonant part is left to the callback reso
 double small=1e-9;double thr=0;int L=99;
 void solve(P&Y,P&R,int l0,int M,function<void(int,P&)> reso){for(int l=l0;l<=M;l++){reso(l,R);for(int i=X.beg[l];i<X.beg[l+1];i++){auto&e=X.e[i];int j=e[0]-e[1],k=e[2]-e[3];if(!j&&!k)continue;K f=ph(j,k);f.r-=1;T d=f.r*f.r+f.i*f.i;if((double)d<small||(l>=L&&(double)d<thr*thr))continue;K a=R[i];Y[i]={-(a.r*f.r+a.i*f.i)/d,-(a.i*f.r-a.r*f.i)/d};}
   addF(R,Y,l);for(int i=X.beg[l];i<X.beg[l+1];i++){R[i].r-=Y[i].r;R[i].i-=Y[i].i;}}}
 double absum(const P&R,double r1,double r2){double s=0;for(int i=0;i<size();i++){auto&e=X.e[i];s+=hypot((double)R[i].r,(double)R[i].i)*pow(r1,e[0]+e[1])*pow(r2,e[2]+e[3]);}return s;}
 double bnorm(const P&R,double r){double s=0;for(int i=0;i<size();i++){auto&e=X.e[i];double p=e[0]+e[1],q=e[2]+e[3],t=p+q;if(t==0){s+=fabs((double)R[i].r);continue;}double w=pow(r,t);if(p>0)w*=pow(p/t,p/2);if(q>0)w*=pow(q/t,q/2);s+=hypot((double)R[i].r,(double)R[i].i)*w;}return s;}
 P inv(int a,P&R){P I(size(),K{0,0});R.assign(size(),K{0,0});I[X.g(a==0,a==0,a==1,a==1)]={1,0};addF(R,I,2);for(int i=X.beg[2];i<X.beg[3];i++)R[i]=R[i]+K{-I[i].r,-I[i].i};solve(I,R,3,N,[](int,P&){});return I;}
};
