// A posteriori verification in dimension 4. Reads inv.txt and cor.txt (fixed coefficients), recomputes everything, writes maj.txt (proved bounds).
// Usage: verify_invariants nu_x nu_y R a grid   (with DUMP=1 the coefficients of I_k o F are also written, for check_delta.py)
// Arithmetic: __float128 (2^-113). Each computed coefficient is a sum of at most 1e7 products; the rounding error
// in norm is at most 1e-24 (the norm of the same computation with absolute values is < 10), and EPS is added everywhere.
#include "normal_form.hpp"
#include <cstring>
#include <map>
#include <string>
typedef __float128 Q;typedef C<Q> K;typedef vector<K> P;const double EPS=1e-24,UP=1+1e-10,HAUT=1+1e-7,BAS=1-1e-7;// outward rounding when writing
struct Sp{Ix X;Sp(int D):X(D){}int n(){return X.e.size();}P z(){return P(X.e.size(),K{0,0});}};
P comp(NF<Q>&F,const P&I,int N){auto&X=F.X;int S=X.e.size();P G(S,K{0,0});for(int i=0;i<X.beg[N+1];i++){auto&e=X.e[i];G[i]=I[i]*F.ph(e[0]-e[1],e[2]-e[3]);}
 // Taylor: sum_{j1,j2} Q1^j1 Q2^j2 D1^j1 D2^j2 G/(j1! j2!), D_a=-i d/dz_a+i d/db_a ; exact (degree 2N)
 auto der=[&](const P&A,int a){P R(S,K{0,0});for(int i=0;i<X.beg[N+1];i++){K c=A[i];if(c.r==0&&c.i==0)continue;auto e=X.e[i];int u=2*a,v=u+1;if(e[u]){auto f=e;f[u]--;auto&t=R[X.g(f[0],f[1],f[2],f[3])];Q m=e[u];t.r+=c.i*m;t.i-=c.r*m;}if(e[v]){auto f=e;f[v]--;auto&t=R[X.g(f[0],f[1],f[2],f[3])];Q m=e[v];t.r-=c.i*m;t.i+=c.r*m;}}return R;};
 vector<P>col(N+1);col[0]=G;for(int j=1;j<=N;j++){col[j]=der(col[j-1],0);for(auto&c:col[j]){c.r/=j;c.i/=j;}}for(auto&c:col)c.resize(X.beg[N+1]);
 vector<P>in(N+1);
 #pragma omp parallel for schedule(dynamic,1)
 for(int j1=0;j1<=N;j1++){int J=N-j1;vector<P>t(J+1);P A=col[j1];A.resize(S,K{0,0});for(int j=0;j<=J;j++){t[j]=P(A.begin(),A.begin()+X.beg[J-j+1]);if(j<J){A=der(A,1);for(auto&c:A){c.r/=j+1;c.i/=j+1;}}}
  P R=t[J];R.resize(S,K{0,0});int hi=0;for(int j=J-1;j>=0;j--){F.mulQ(R,0,hi,2);hi=max(hi,J-j);for(size_t i=0;i<t[j].size();i++)R[i]=R[i]+t[j][i];}R.resize(X.beg[min(X.D,max(hi,0))+1]);in[j1]=R;}
 P R=in[N];R.resize(S,K{0,0});int hi=0;for(int j=N-1;j>=0;j--){F.mulQ(R,0,hi,1);for(size_t i=0;i<in[j].size();i++)R[i]=R[i]+in[j][i];while(hi<X.D&&X.beg[hi+1]<(int)in[j].size())hi++;}
 return R;}
// 64-bit FNV-1a fingerprint of a file: ties contact.txt, grad.txt and maj.txt to the same inv.txt
static unsigned long long empreinte(const char*fn){FILE*f=fopen(fn,"rb");if(!f)abort();unsigned long long h=14695981039346656037ull;int c;while((c=getc(f))!=EOF){h^=c;h*=1099511628211ull;}fclose(f);return h;}
int main(int c,char**v){Q n1=strtoflt128(v[1],0),n2=strtoflt128(v[2],0);double R=atof(v[3]);int N=0;
 struct L{array<int,4>e;K z;};map<string,vector<L>>f;for(const char*fn:{"inv.txt","cor.txt"}){FILE*g=fopen(fn,"r");char s[300],nm[9],a[99],b[99];int e[4];while(fgets(s,300,g)){if(sscanf(s,"%s %d %d %d %d %s %s",nm,e,e+1,e+2,e+3,a,b)!=7)abort();K z{strtoflt128(a,0),strtoflt128(b,0)};f[nm].push_back({{e[0],e[1],e[2],e[3]},z});if(nm[0]=='I')N=max(N,e[0]+e[1]+e[2]+e[3]);}}
 auto load=[&](Ix&X,const string&n,int cut){P A(X.e.size(),K{0,0});for(auto&l:f[n]){auto&e=l.e;if(e[0]+e[1]+e[2]+e[3]>cut)continue;A[X.g(e[0],e[1],e[2],e[3])]=l.z;if(e[0]!=e[1]||e[2]!=e[3])A[X.g(e[1],e[0],e[3],e[2])]=K{l.z.r,-l.z.i};else if(l.z.i!=0)abort();}return A;};
 auto w=[&](array<signed char,4>e){double p=e[0]+e[1],q=e[2]+e[3],t=p+q,x=pow(R,t);if(p>0)x*=pow(p/t,p/2);if(q>0)x*=pow(q/t,q/2);return x*UP;};auto md=[](K z){return hypot((double)z.r,(double)z.i)*(1+1e-14);};
 FILE*o=fopen("maj.txt","w");fprintf(o,"R %.17g\nN %d\nINV %016llx\nCOR %016llx\n",R,N,empreinte("inv.txt"),empreinte("cor.txt"));
 vector<vector<double>>nb(2);// ball norm by degree
 {NF<Q>F(1,2*N,n1,n2);auto&X=F.X;P I[2];for(int k=0;k<2;k++){I[k]=load(X,k?"I2":"I1",N);if(I[k][0].r!=0)abort();for(int i=X.beg[1];i<X.beg[3];i++){auto&e=X.e[i];bool d=e[2*k]==1&&e[2*k+1]==1;if(I[k][i].r!=(d?1:0)||I[k][i].i!=0)abort();}
   P r=comp(F,I[k],N);double s=0,rr=0;
   if(getenv("DUMP")){char fn[9];sprintf(fn,"r%d.bin",k+1);FILE*h=fopen(fn,"wb");for(int i=0;i<(int)r.size();i++){int e[4];for(int j=0;j<4;j++)e[j]=X.e[i][j];double t[6];Q q=r[i].r;for(int j=0;j<3;j++){t[j]=(double)q;q-=t[j];}q=r[i].i;for(int j=3;j<6;j++){t[j]=(double)q;q-=t[j];}fwrite(e,4,4,h);fwrite(t,8,6,h);}fclose(h);}
   for(int i=0;i<(int)r.size();i++){K d=K{r[i].r-I[k][i].r,r[i].i-I[k][i].i};s+=md(d)*w(X.e[i]);}s=s*UP+EPS;fprintf(o,"DEL%d %.9e\n",k+1,s*HAUT);printf("delta%d <= %.3e\n",k+1,s);fflush(stdout);
   nb[k].assign(N+1,0);vector<double>pd(N+1,0);double k0=0,k1=0,k2=0;for(int i=0;i<X.beg[N+1];i++){auto&e=X.e[i];int d=e[0]+e[1]+e[2]+e[3],p=e[2*k]+e[2*k+1];double m=md(I[k][i]);nb[k][d]+=m*w(e);pd[d]+=m*pow(R,d);if(d>2){if(p==0)k0+=m*pow(R,d);else if(p==1)k1+=m*pow(R,d-1);else k2+=m*pow(R,d-2);}}
   (void)rr;if(!(k2<1))abort();double eta=(k1*k1/4/(1-k2)+k0)*UP;printf("  I%d >= -%.2e\n",k+1,eta);fprintf(o,"ETA%d %.9e\n",k+1,eta*HAUT);fprintf(o,"POLY%d",k+1);for(double x:pd)fprintf(o," %.10e",x*HAUT);fprintf(o,"\n");}
  // star-shaped: r d_r G >= (2 - sum) r^2
  double s=0;for(int i=X.beg[3];i<X.beg[N+1];i++){auto&e=X.e[i];K g=I[0][i]+I[1][i];s+=md(g)*w(e)*(e[0]+e[1]+e[2]+e[3]);}s=2-s/R/R*UP;printf("r dG/dr >= %.4f r^2\n",s);if(!(s>0))abort();fprintf(o,"STAR %.12e\n",s*BAS);
  // geometry: grid + correction h^2/8 per direction; terms of degree > dG are bounded
  int dG=10;struct Mo{array<signed char,4>e;double a,b;};vector<Mo>mo;double ta=0;for(int i=0;i<X.beg[N+1];i++){auto&e=X.e[i];K g=I[0][i]+I[1][i];if(g.r==0&&g.i==0)continue;int d=e[0]+e[1]+e[2]+e[3];if(d>dG){ta+=md(g)*w(e);continue;}int a=e[0]-e[1],b=e[2]-e[3];if(a<0||(a==0&&b<0))continue;double m=(a||b)?2:1;mo.push_back({e,m*(double)g.r,m*(double)g.i});}
  auto M=[&](int k){double t=0;for(int i=0;i<X.beg[dG+1];i++){auto&e=X.e[i];int d=e[0]+e[1]+e[2]+e[3];if(d<k)continue;double q=1;for(int j=0;j<k;j++)q*=d-j;t+=md(I[0][i]+I[1][i])*q*pow(R*1.0001,d-k);}return t*UP;};double M1=M(1),M2=M(2);
  auto G=[&](double x,double p,double y,double q){C<double>z[2]={{x,-p},{y,-q}},pw[4][11];for(int k=0;k<2;k++){pw[2*k][0]=pw[2*k+1][0]={1,0};for(int j=1;j<=dG;j++){pw[2*k][j]=pw[2*k][j-1]*z[k];pw[2*k+1][j]={pw[2*k][j].r,-pw[2*k][j].i};}}double s=0;for(auto&m:mo){auto t=(pw[0][m.e[0]]*pw[1][m.e[1]])*(pw[2][m.e[2]]*pw[3][m.e[3]]);s+=t.r*m.a-t.i*m.b;}return s;};
  double a=atof(v[4]);double H=sqrt(R*R-a*a);int nt=atoi(v[5]);int np=(int)(2*H/(2*M_PI*a/nt))+1;double ht=2*M_PI/nt,hp=2*H/np,mn=1e9;
  // cylinder x=a cos t, y=a sin t, |p|,|q|<=H (a box containing the useful region)
  // the box leaves the ball of radius R slightly: derivatives and bounded terms are taken at radius Rb
  double Rb=sqrt(a*a+2*H*H),sc=pow(Rb/R,N);(void)sc;double tb=0;for(int i=X.beg[dG+1];i<X.beg[N+1];i++){auto&e=X.e[i];tb+=md(I[0][i]+I[1][i])*w(e)*pow(Rb/R,e[0]+e[1]+e[2]+e[3]);}double sR=Rb/R;double M1b=M1*pow(sR,dG-1),M2b=M2*pow(sR,dG-2);
  #pragma omp parallel for reduction(min:mn)
  for(int i=0;i<nt;i++)for(int j=0;j<=np;j++)for(int k=0;k<=np;k++)mn=min(mn,G(a*cos(ht*i),-H+hp*j,a*sin(ht*i),-H+hp*k));
  double cmin=mn-((M2b*a*a+M1b*a)*ht*ht+2*M2b*hp*hp)/8-tb-1e-15;printf("min G on the cylinder: grid %.8f, proved >= %.8f (c/a^2=%.5f)\n",mn,cmin,cmin/a/a);fprintf(o,"A %.17g\nCMAX %.12e\n",a,cmin*BAS);
  // sphere |z|=R: z=R(cos u e^{i s}, sin u e^{i t})
  int nu=nt/6,ns=nt/2;double hu=M_PI/2/nu,hs=2*M_PI/ns;mn=1e9;
  #pragma omp parallel for reduction(min:mn)
  for(int i=0;i<=nu;i++)for(int j=0;j<ns;j++)for(int k=0;k<ns;k++)mn=min(mn,G(R*cos(hu*i)*cos(hs*j),R*cos(hu*i)*sin(hs*j),R*sin(hu*i)*cos(hs*k),R*sin(hu*i)*sin(hs*k)));
  double sph=mn-(M2*R*R+M1*R)*(hu*hu+2*hs*hs)/8-ta-1e-15;printf("min G on the sphere R: grid %.8f, proved >= %.8f\n",mn,sph);fprintf(o,"SPH %.12e\n",sph*BAS);fflush(stdout);}
 // correctors: space of degree DA
 {const int DA=max(32,N);NF<Q>F(1,DA,n1,n2);auto&X=F.X;int S=X.e.size();P I[2]={load(X,"I1",DA),load(X,"I2",DA)};
  auto mul=[&](const P&A,const P&B){vector<int>t;for(int i=0;i<S;i++)if(B[i].r!=0||B[i].i!=0)t.push_back(i);vector<P>U(4,P(S,K{0,0}));
   #pragma omp parallel for num_threads(4) schedule(dynamic,16)
   for(int q=0;q<S;q++){if(A[q].r==0&&A[q].i==0)continue;auto&u=U[omp_get_thread_num()];auto&e=X.e[q];int de=e[0]+e[1]+e[2]+e[3];for(int y:t){auto&g=X.e[y];if(de+g[0]+g[1]+g[2]+g[3]>DA)break;auto&z=u[X.g(e[0]+g[0],e[1]+g[1],e[2]+g[2],e[3]+g[3])];K p=A[q]*B[y];z.r+=p.r;z.i+=p.i;}}
   for(int k=1;k<4;k++)for(int i=0;i<S;i++)U[0][i]=U[0][i]+U[k][i];return U[0];};
  auto dd=[&](const P&A,int u){P T(S,K{0,0});for(int i=0;i<S;i++){auto e=X.e[i];if(!e[u])continue;Q m=e[u];e[u]--;auto&t=T[X.g(e[0],e[1],e[2],e[3])];t.r+=A[i].r*m;t.i+=A[i].i*m;}return T;};
  // norms by degree of the derivatives (all of I, degree N<=DA)
  if(N>DA)abort();auto nd=[&](const P&A){vector<double>n(DA+1,0);for(int i=0;i<S;i++){auto&e=X.e[i];n[e[0]+e[1]+e[2]+e[3]]+=md(A[i])*w(e);}return n;};
  auto cv=[&](const vector<double>&a,const vector<double>&b,int cap){vector<double>r(cap+1,0);for(size_t i=0;i<a.size();i++)for(size_t j=0;j<b.size();j++)r[min<int>(i+j,cap)]+=a[i]*b[j]*UP;return r;};
  auto tail=[&](const vector<double>&a){double s=0;for(size_t i=DA+1;i<a.size();i++)s+=a[i];return s;};
  int Kp=0;const char*na[5]={"a11","a12","a22","b1","b2"},*nA[5]={"A11","A12","A22","B1","B2"};for(auto n:na)for(auto&l:f[n])if(l.z.r!=0)Kp=max(Kp,l.e[0]+l.e[1]);
  P bar[5];double tb[5]={0},sa[5]={0};for(auto&b:bar)b=P(S,K{0,0});vector<vector<double>>n2(2);for(int k=0;k<2;k++)n2[k]=nd(I[k]);
  vector<P>row(Kp+1);vector<vector<double>>rn(Kp+1);P one(S,K{0,0});one[0]={1,0};P Ia=one;vector<double>na_(1,1);
  for(int a=0;a<=Kp;a++){P W=Ia;auto nn=na_;for(int b=0;a+b<=Kp;b++){if(b){W=mul(W,I[1]);nn=cv(nn,n2[1],400);}for(int q=0;q<5;q++)for(auto&l:f[na[q]])if(l.e[0]==a&&l.e[1]==b&&l.z.r!=0){for(int i=0;i<S;i++){bar[q][i].r+=l.z.r*W[i].r;bar[q][i].i+=l.z.r*W[i].i;}double s=0;for(double x:nn)s+=x;tb[q]+=fabs((double)l.z.r)*tail(nn);sa[q]+=fabs((double)l.z.r)*s;}}if(a<Kp){Ia=mul(Ia,I[0]);na_=cv(na_,n2[0],400);}}
  P D[2][4];for(int k=0;k<2;k++)for(int u=0;u<4;u++)D[k][u]=dd(I[k],u);
  for(int q=0;q<5;q++){P g(S,K{0,0});double t=tb[q]/2;if(q<3){int i=q==2,j=q>0;for(int u=0;u<4;u++){P x=mul(D[i][u],D[j][u^1]);t+=tail(cv(nd(D[i][u]),nd(D[j][u^1]),400));for(int k=0;k<S;k++)g[k]=g[k]+x[k];}}else for(int u=0;u<4;u+=2){P x=dd(D[q-3][u],u+1);for(int k=0;k<S;k++){g[k].r+=2*x[k].r;g[k].i+=2*x[k].i;}}
   for(int k=0;k<S;k++){g[k].r-=bar[q][k].r/2;g[k].i-=bar[q][k].i/2;}
   P A=load(X,nA[q],DA);int dA=0;for(int i=0;i<S;i++)if(A[i].r!=0||A[i].i!=0){auto&e=X.e[i];dA=e[0]+e[1]+e[2]+e[3];}if(2*dA>DA)abort();
   // alpha = A - g; polydisc bounds by degree (for the derivatives), plus the tail of g
   vector<double>pa(DA+1,0);for(int i=0;i<S;i++){auto&e=X.e[i];int d=e[0]+e[1]+e[2]+e[3];pa[d]+=md(K{A[i].r-g[i].r,A[i].i-g[i].i})*pow(R,d);}
   Ix&XX=X;(void)XX;P r(S,K{0,0});{ // exact composition of A (degree dA<=DA/2)
     r=comp(F,A,dA);}
   double s=0;for(int i=0;i<S;i++)s+=md(K{r[i].r-A[i].r+g[i].r,r[i].i-A[i].i+g[i].i})*w(X.e[i]);s=(s+t)*UP+EPS;double a0=(double)(A[0].r-g[0].r);printf("%s: residual <= %.3e (tail %.1e)  value at 0: %.2e\n",nA[q],s,t,a0);fflush(stdout);fprintf(o,"D%s %.9e\nZ%s %.17e\nP%s",nA[q],s*HAUT,nA[q],a0,nA[q]);for(double x:pa)fprintf(o," %.10e",x*HAUT);fprintf(o," %.10e\n",t*HAUT);}}
 fclose(o);}
