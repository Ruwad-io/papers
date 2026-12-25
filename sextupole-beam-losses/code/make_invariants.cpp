// Quasi-invariants I1,I2 (degree N), averaged diffusion a_ij,b_i and correctors A_ij,B_i (degree NA). Output: inv.txt, cor.txt.
// This program only proposes coefficients; verify_invariants.cpp proves the bounds. Usage: make_invariants nu_x nu_y N NA
#include "normal_form.hpp"
typedef __float128 Q;typedef vector<C<Q>> P;
int main(int c,char**v){Q n1=strtoflt128(v[1],0),n2=strtoflt128(v[2],0);int N=atoi(v[3]),NA=atoi(v[4]);char b[2][64];P I[2],R;
 {NF<Q>F(N,N+4,n1,n2);FILE*f=fopen("inv.txt","w");for(int k=0;k<2;k++){I[k]=F.inv(k,R);fprintf(stderr,"I%d residual (partial), ball .09 : %.2e  .1 : %.2e\n",k+1,F.bnorm(R,.09),F.bnorm(R,.1));
  for(int i=0;i<F.size();i++){auto&e=F.X.e[i];int a=e[0]-e[1],g=e[2]-e[3];if((a<0)||(a==0&&g<0))continue;auto z=I[k][i];if(z.r==0&&z.i==0)continue;if(!a&&!g)z.i=0;quadmath_snprintf(b[0],64,"%.34Qe",z.r);quadmath_snprintf(b[1],64,"%.34Qe",z.i);fprintf(f,"I%d %d %d %d %d %s %s\n",k+1,e[0],e[1],e[2],e[3],b[0],b[1]);}}fclose(f);
  // correctors, in a space of degree NA
  NF<Q>G(NA,NA,n1,n2);auto&X=G.X;P J[2];for(int k=0;k<2;k++){J[k].assign(X.e.size(),C<Q>{0,0});for(int i=0;i<(int)X.e.size();i++){auto&e=X.e[i];J[k][i]=I[k][F.X.g(e[0],e[1],e[2],e[3])];}}
  auto dd=[&](const P&S,int u){P T(S.size(),C<Q>{0,0});for(int i=0;i<(int)S.size();i++){auto e=X.e[i];if(!e[u])continue;Q m=e[u];e[u]--;auto&t=T[X.g(e[0],e[1],e[2],e[3])];t.r+=S[i].r*m;t.i+=S[i].i*m;}return T;};
  auto mul=[&](const P&S,const P&T,int D){vector<int>s,t;for(int i=0;i<X.beg[D+1];i++){if(S[i].r!=0||S[i].i!=0)s.push_back(i);if(T[i].r!=0||T[i].i!=0)t.push_back(i);}vector<P>U(4,P(S.size(),C<Q>{0,0}));
   #pragma omp parallel for num_threads(4) schedule(dynamic,16)
   for(int q=0;q<(int)s.size();q++){auto&u=U[omp_get_thread_num()];auto&e=X.e[s[q]];int de=e[0]+e[1]+e[2]+e[3];for(int w:t){auto&g=X.e[w];if(de+g[0]+g[1]+g[2]+g[3]>D)break;auto&o=u[X.g(e[0]+g[0],e[1]+g[1],e[2]+g[2],e[3]+g[3])];auto p=S[s[q]]*T[w];o.r+=p.r;o.i+=p.i;}}
   for(int k=1;k<4;k++)for(int i=0;i<(int)S.size();i++)U[0][i]=U[0][i]+U[k][i];return U[0];};
  int K=NA/2;vector<vector<P>>W(K+1,vector<P>(K+1));W[0][0]=P(X.e.size(),C<Q>{0,0});W[0][0][0]={1,0};for(int s=1;s<=K;s++)for(int a=0;a<=s;a++)W[a][s-a]=a?mul(W[a-1][s-a],J[0],NA):mul(W[0][s-1],J[1],NA);
  fprintf(stderr,"powers done\n");f=fopen("cor.txt","w");P D[2][4];for(int k=0;k<2;k++)for(int u=0;u<4;u++)D[k][u]=dd(J[k],u);
  const char*nm[5]={"A11","A12","A22","B1","B2"},*na[5]={"a11","a12","a22","b1","b2"};
  for(int w=0;w<5;w++){P S(X.e.size(),C<Q>{0,0});if(w<3){int i=w==2,j=w>0;for(int u=0;u<4;u++){P t=mul(D[i][u],D[j][u^1],NA);for(size_t k=0;k<S.size();k++)S[k]=S[k]+t[k];}}else for(int u=0;u<4;u+=2){P t=dd(D[w-3][u],u+1);for(size_t k=0;k<S.size();k++)S[k]=S[k]+C<Q>{2*t[k].r,2*t[k].i};}
   // S = half of the bracket: (1/2) grad.grad = sum dz db ; (1/2) lap = 2 dz db
   P Y(X.e.size(),C<Q>{0,0});int top=w<3?NA-2:NA-4;auto reso=[&](int l,P&R){if(l&1)return;for(int a=0;a<=l/2;a++){int b_=l/2-a;Q co=R[X.g(a,a,b_,b_)].r;char t[64];quadmath_snprintf(t,64,"%.34Qe",2*co);if(l<=top)fprintf(f,"%s %d %d 0 0 %s 0\n",na[w],a,b_,t);auto&M=W[a][b_];for(size_t k=0;k<R.size();k++){R[k].r-=co*M[k].r;R[k].i-=co*M[k].i;}}};
   reso(0,S);G.solve(Y,S,1,top,reso);double s=0;P Z=S;for(int i=X.beg[top+1];i<(int)Z.size();i++)Z[i]={0,0};fprintf(stderr,"%s low residual %.1e, high (partial) %.2e\n",nm[w],G.bnorm(Z,.1),G.bnorm(S,.1));
   for(int i=0;i<X.beg[top+1];i++){auto&e=X.e[i];int a=e[0]-e[1],g=e[2]-e[3];if((a<0)||(a==0&&g<0))continue;auto z=Y[i];if(z.r==0&&z.i==0)continue;quadmath_snprintf(b[0],64,"%.34Qe",z.r);quadmath_snprintf(b[1],64,"%.34Qe",z.i);fprintf(f,"%s %d %d %d %d %s %s\n",nm[w],e[0],e[1],e[2],e[3],b[0],b[1]);}}
  fclose(f);}}
