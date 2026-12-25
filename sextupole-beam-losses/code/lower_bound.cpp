// Lower bound of I1 on the ball R (completes verify_invariants, replaces ETA1 in maj.txt). Usage: lower_bound R grid level_of_I2
// I1 is strongly convex in zeta1 (constant m). For each zeta2 of a grid and any point p:
//   min_{zeta1} I1 >= I1(p,zeta2)-|grad_{zeta1} I1(p,zeta2)|^2/(2m).
// zeta2 -> min_{zeta1} I1 is an infimum of functions with second derivatives <= M: between the nodes at most 2*M h^2/8 is lost.
#include "normal_form.hpp"
#include <cstring>
#include <string>
int main(int c,char**v){double R=atof(v[1]);int n=atoi(v[2]),dG=16;struct Mo{int a,b,d,e;double r,i;};vector<Mo>mo;double y1c=atof(v[3]),kk=0,m=2,M=0,tv=0,tg=0,Rp=R*1.01;
 FILE*g=fopen("inv.txt","r");char s[300],nm[9],x[99],y[99];int e[4];while(fgets(s,300,g)){sscanf(s,"%s %d %d %d %d %s %s",nm,e,e+1,e+2,e+3,x,y);bool un=!strcmp(nm,"I1");double r=atof(x),i=atof(y),k=(e[0]==e[1]&&e[2]==e[3])?1:2,A=k*hypot(r,i)*(1+1e-12);int p=e[0]+e[1],q=e[2]+e[3],t=p+q;
  if(!un){if(t>2){if(q<2)return 2;kk+=A*pow(R,t-2);}continue;}
  if(t>2){if(p>1)m-=A*p*(p-1)*pow(Rp,t-2);}if(q>1)M+=A*q*(q-1)*pow(Rp,t-2);
  if(t>dG){tv+=A*pow(Rp,t);if(p)tg+=A*p*pow(Rp,t-1);continue;}mo.push_back({e[0],e[1],e[2],e[3],k*r,k*i});}
 if(!(m>0)){puts("convexity not proved");return 1;}typedef C<double> K;double h=2*Rp/n,mn=1e9;int hors=0;// hors: point p left the disc |zeta1|<=Rp where convexity is proved
 if(!(kk<1))return 3;double rho=sqrt(y1c/(1-kk))*(1+1e-9),mr=1e9;// I2>=(1-kk)|zeta2|^2 : I2<=y1c implies |zeta2|<=rho
 #pragma omp parallel for reduction(min:mn,mr) reduction(max:hors) schedule(dynamic,8)
 for(int u=0;u<=n;u++)for(int w=0;w<=n;w++){K z{-Rp+h*u,-Rp+h*w};if(z.r*z.r+z.i*z.i>pow(Rp+2*h,2))continue;K Z[17],B[17];Z[0]=B[0]={1,0};for(int j=1;j<=dG;j++){Z[j]=Z[j-1]*z;B[j]={Z[j].r,-Z[j].i};}
  // coefficients in zeta1: I1=Re sum c_ab p^a pb^b
  K co[17][17];memset(co,0,sizeof co);for(auto&t:mo){K q=K{t.r,t.i}*(Z[t.d]*B[t.e]);co[t.a][t.b]=co[t.a][t.b]+q;}
  K p{0,0};double val=0,gr=0;for(int it=0;it<25;it++){K P[17],Q[17];P[0]=Q[0]={1,0};for(int j=1;j<=dG;j++){P[j]=P[j-1]*p;Q[j]={P[j].r,-P[j].i};}double f=0;K G{0,0};
   for(int a=0;a<=dG;a++)for(int b=0;a+b<=dG;b++){K q=co[a][b];if(q.r==0&&q.i==0)continue;f+=(q*(P[a]*Q[b])).r;if(a){K d=q*(P[a-1]*Q[b]);G.r+=a*d.r;G.i-=a*d.i;}if(b){K d=q*(P[a]*Q[b-1]);G.r+=b*d.r;G.i+=b*d.i;}}
   // real gradient of Re F(p,pb) = d_x+i d_y = conj(F_p)+F_pb
   val=f;gr=hypot(G.r,G.i);if(it<24){p.r-=G.r/2;p.i-=G.i/2;}}
  gr+=tg;double t=val-gr*gr/(2*m);mn=min(mn,t);if(z.r*z.r+z.i*z.i<=pow(rho+2*h,2))mr=min(mr,t);if(!(p.r*p.r+p.i*p.i<Rp*Rp*.999))hors=1;}
 if(hors){puts("point p outside the disc");return 4;}
 auto fin=[&](double x){return max(0.,-(x-tv-2*M*h*h/8-1e-15))*(1+1e-7);};double eta=fin(mn),er=fin(mr);printf("I2<=%.4e: |zeta2|<=%.4f, I1 >= -%.3e\n",y1c,rho,er);printf("m=%.4f M=%.4f grid %.3e, I1 >= -%.3e\n",m,M,mn,eta);
 string o;FILE*f=fopen("maj.txt","r");static char L[100000];while(fgets(L,sizeof L,f)){if(!strncmp(L,"PETIT",5))continue;if(!strncmp(L,"ETA1",4))sprintf(L,"ETA1 %.9e\n",eta);o+=L;}fclose(f);f=fopen("maj.txt","w");fputs(o.c_str(),f);fprintf(f,"PETIT %.9e %.9e\n",y1c,er);fclose(f);}
