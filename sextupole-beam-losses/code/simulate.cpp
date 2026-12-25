// Simulation (no proof): loss |x|>a, with the sextupole and for the linear map, same noise. Usage: simulate sigma turns particles
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <omp.h>
int main(int c,char**v){const int L=32;float s=atof(v[1]);const float a=.045f;long n=atol(v[2]),N=atol(v[3])/L;float c1=cos(2*M_PI*.31),s1=sin(2*M_PI*.31),c2=cos(2*M_PI*.32),s2=sin(2*M_PI*.32);long h[2][10]={{0}};
#pragma omp parallel for reduction(+:h) schedule(dynamic,4)
for(long k=0;k<N;k++){alignas(64) float z[2][4][L]={{{0}}};alignas(64) uint32_t g[4][L];alignas(64) int t[2][L];for(int l=0;l<L;l++){t[0][l]=t[1][l]=0;uint64_t q=k*L+l+1;for(int j=0;j<4;j++){q+=0x9e3779b97f4a7c15ull;uint64_t w=q;w=(w^(w>>30))*0xbf58476d1ce4e5b9ull;w=(w^(w>>27))*0x94d049bb133111ebull;g[j][l]=(uint32_t)(w^(w>>31))|1;}}
 for(long i=0;i<n;i++){alignas(64) float b[4][L];
  // xoshiro128+; law 0,+-sqrt3 (probabilities 2/3,1/6,1/6), Gaussian moments up to order 5
  for(int j=0;j<4;j++)for(int l=0;l<L;l++){uint32_t r=g[0][l]+g[3][l],u=g[1][l]<<9;g[2][l]^=g[0][l];g[3][l]^=g[1][l];g[1][l]^=g[2][l];g[0][l]^=g[3][l];g[2][l]^=u;g[3][l]=(g[3][l]<<11)|(g[3][l]>>21);b[j][l]=(r<715827883u)?1.7320508f:(r>=3579139413u?-1.7320508f:0.f);}
  for(int m=0;m<2;m++){float K=m?0.f:1.f;for(int l=0;l<L;l++){float x=z[m][0][l],p=z[m][1][l],y=z[m][2][l],q=z[m][3][l];float P=p+K*(x*x-y*y),Q=q-K*2*x*y;x=c1*x+s1*P+s*b[0][l];p=c1*P-s1*z[m][0][l]+s*b[1][l];float Y=c2*y+s2*Q+s*b[2][l];q=c2*Q-s2*y+s*b[3][l];int d=t[m][l]!=0;int out=fabsf(x)>a;t[m][l]=d?t[m][l]:(out?(int)i+1:0);d|=out;/* lost particle: reset to 0 */float f=d?0.f:1.f;z[m][0][l]=x*f;z[m][1][l]=p*f;z[m][2][l]=Y*f;z[m][3][l]=q*f;}}}
 for(int m=0;m<2;m++)for(int l=0;l<L;l++)if(t[m][l])for(int j=0;j<10;j++)if(t[m][l]<=n*(j+1)/10)h[m][j]++;}
 double M=N*L;for(int j=3;j<10;j++){double A=h[0][j]/M,B=h[1][j]/M;printf("sigma^2 n=%.3e a^2/(2 sigma^2 n)=%.2f  sextupole %.3e +- %.1e  linear %.3e +- %.1e  ratio %.3f\n",s*s*n*(j+1)/10.,a*a/(2.*s*s*n*(j+1)/10),A,sqrt(A/M),B,sqrt(B/M),A/B);}}
