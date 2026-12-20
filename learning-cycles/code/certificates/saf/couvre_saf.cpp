// Relations de recouvrement (Zgliczynski-Gidea) pour l'application de retour du systeme de
// Sato-Akiyama-Farmer (eps_x = 1/2, eps_y = -1/2), champ corrige en coordonnees log-rapports :
//   w = (log x1/x3, log x2/x3, log y1/y3, log y2/y3),
//   w' = (DA y, DB x) - cc (H(w) - h) grad H(w),   H = sum log x_i + sum log y_j.
// Section : hyperplan affine (w - ws).nrm = 0, traverse dans le sens MinusPlus ; P^k = k-ieme traversee.
// Coordonnees sur la section : v = w prive de la coordonnee i0 (|nrm_i0| maximal) ; la coordonnee i0 est
// recalculee exactement (en intervalles) a partir de l'equation de l'hyperplan.
// h-ensemble : v = z + B xi, xi in [-1,1]^3 (xi_0 = direction instable, xi_1, xi_2 stables).
// Entree (stdin) : ligne "z0 z1 z2 B00 B01 B02 B10 ... B22" (source), meme ligne (cible), puis des boites
//   "a0 b0 a1 b1 a2 b2" (coordonnees normalisees de la source). Sortie par boite :
//   "OK lo0 hi0 lo1 hi1 lo2 hi2" (coordonnees normalisees de la cible de l'image P^k) ou "ECHEC raison".
// Arguments : k ordre fichier_parametres
//   fichier_parametres : "ws0..ws3 nrm0..nrm3 h cc DA00..DA12 DB00..DB12" (doubles exacts, 4+4+2+6+6 nombres).
#include <iostream>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>
#include "capd/capdlib.h"
using namespace capd; using namespace std;

int main(int argc, char** argv){
  cout.precision(17);
  int K = atoi(argv[1]); int order = atoi(argv[2]);
  ifstream pf(argv[3]); double ws[4], nr[4], h, cc, DA[6], DB[6];
  for(int a=0;a<4;++a) pf>>ws[a]; for(int a=0;a<4;++a) pf>>nr[a]; pf>>h>>cc; for(int a=0;a<6;++a) pf>>DA[a]; for(int a=0;a<6;++a) pf>>DB[a];
  double tmax = argc>4 ? atof(argv[4]) : 400.;
  string F =
    "par:a0,a1,a2,a3,a4,a5,b0,b1,b2,b3,b4,b5,h,cc;var:w1,w2,w3,w4;"
    "fun:"
    "(a0*exp(w3)+a1*exp(w4)+a2)/(1+exp(w3)+exp(w4)) - cc*(w1+w2-3*log(1+exp(w1)+exp(w2))+w3+w4-3*log(1+exp(w3)+exp(w4))-h)*(1-3*exp(w1)/(1+exp(w1)+exp(w2))),"
    "(a3*exp(w3)+a4*exp(w4)+a5)/(1+exp(w3)+exp(w4)) - cc*(w1+w2-3*log(1+exp(w1)+exp(w2))+w3+w4-3*log(1+exp(w3)+exp(w4))-h)*(1-3*exp(w2)/(1+exp(w1)+exp(w2))),"
    "(b0*exp(w1)+b1*exp(w2)+b2)/(1+exp(w1)+exp(w2)) - cc*(w1+w2-3*log(1+exp(w1)+exp(w2))+w3+w4-3*log(1+exp(w3)+exp(w4))-h)*(1-3*exp(w3)/(1+exp(w3)+exp(w4))),"
    "(b3*exp(w1)+b4*exp(w2)+b5)/(1+exp(w1)+exp(w2)) - cc*(w1+w2-3*log(1+exp(w1)+exp(w2))+w3+w4-3*log(1+exp(w3)+exp(w4))-h)*(1-3*exp(w4)/(1+exp(w3)+exp(w4)));";
  IMap f(F);
  const char* an[6]={"a0","a1","a2","a3","a4","a5"}; const char* bn[6]={"b0","b1","b2","b3","b4","b5"};
  for(int a=0;a<6;++a){ f.setParameter(an[a], interval(DA[a])); f.setParameter(bn[a], interval(DB[a])); }
  f.setParameter("h", interval(h)); f.setParameter("cc", interval(cc));
  IOdeSolver solver(f, order);
  IVector WS(4), NR(4); for(int a=0;a<4;++a){ WS[a]=ws[a]; NR[a]=nr[a]; }
  IAffineSection section(WS, NR);
  IPoincareMap pm(solver, section, poincare::MinusPlus);
  pm.setMaxReturnTime(tmax);
  int i0=0; for(int a=1;a<4;++a) if(fabs(nr[a])>fabs(nr[i0])) i0=a;
  int J[3]; { int q=0; for(int a=0;a<4;++a) if(a!=i0) J[q++]=a; }
  // Phi(v) = W0 + M v : point de la section de coordonnees v (exact en intervalles)
  IMatrix M(4,3); IVector W0(4);
  for(int q=0;q<3;++q){ M[J[q]][q]=1.; M[i0][q] = -NR[J[q]]/NR[i0]; }
  W0[i0] = WS[i0]; for(int q=0;q<3;++q) W0[i0] += NR[J[q]]*WS[J[q]]/NR[i0];
  auto readH = [&](double* z, double B[3][3]){ string l; getline(cin,l); istringstream is(l); for(int a=0;a<3;++a) is>>z[a]; for(int a=0;a<3;++a) for(int b=0;b<3;++b) is>>B[a][b]; };
  double zs[3], Bs[3][3], zt[3], Bt[3][3]; readH(zs,Bs); readH(zt,Bt);
  // cible : A = [Bt^{-1} D ; nrm^T] (4x4), Ystar = Phi(zt)
  IMatrix IBt(3,3); for(int a=0;a<3;++a) for(int b=0;b<3;++b) IBt[a][b]=Bt[a][b];
  IMatrix Bti = capd::matrixAlgorithms::gaussInverseMatrix(IBt);
  IVector Zt(3); for(int a=0;a<3;++a) Zt[a]=zt[a];
  IVector Ystar = W0 + M*Zt;
  // A : lignes 0..2 = Bt^{-1} D Pi, Pi = I - V n^T/(n^T V) (projection sur la section le long du champ en Ystar) ;
  // pour tout point y de la section, Pi (y - Ystar) = y - Ystar, donc ces lignes donnent exactement les
  // coordonnees normalisees de la cible ; le choix de V (double) ne joue que sur la finesse des enclosures.
  IVector Vs = f(Ystar); DVector V(4); for(int a=0;a<4;++a) V[a]=Vs[a].mid().leftBound();
  double nv=0; for(int a=0;a<4;++a) nv+=nr[a]*V[a];
  IMatrix Pi(4,4); for(int a=0;a<4;++a) for(int b=0;b<4;++b) Pi[a][b] = (a==b?interval(1.):interval(0.)) - interval(V[a])*NR[b]/interval(nv);
  IMatrix DBt(3,4); for(int a=0;a<3;++a) for(int q=0;q<3;++q) DBt[a][J[q]] = Bti[a][q];
  IMatrix DBP = DBt*Pi;
  IMatrix A(4,4); for(int a=0;a<3;++a) for(int b=0;b<4;++b) A[a][b] = DBP[a][b];
  for(int b=0;b<4;++b) A[3][b]=NR[b];
  IMatrix IBs(3,3); for(int a=0;a<3;++a) for(int b=0;b<3;++b) IBs[a][b]=Bs[a][b];
  IMatrix MB = M*IBs;   // 4x3
  string line;
  while(getline(cin,line)){
    if(line.empty()) continue;
    istringstream is(line); double lo[3], hi[3]; for(int a=0;a<3;++a) is>>lo[a]>>hi[a];
    try{
      IVector xm(3), r(3);
      for(int a=0;a<3;++a){ double m=0.5*(lo[a]+hi[a]), hw=0.5*(hi[a]-lo[a]); if(m-hw!=lo[a] || m+hw!=hi[a]) throw runtime_error("boite non dyadique"); xm[a]=m; r[a]=hw; }
      IVector v0(3); for(int a=0;a<3;++a){ v0[a]=zs[a]; for(int b=0;b<3;++b) v0[a]+=interval(Bs[a][b])*xm[b]; }
      IVector p0 = W0 + M*v0;            // centre (intervalle etroit)
      IMatrix C(4,4); IVector r0(4); IVector x(4);
      for(int a=0;a<4;++a) for(int b=0;b<3;++b) C[a][b] = interval((MB[a][b]*r[b]).mid().leftBound());
      for(int b=0;b<3;++b) r0[b]=interval(-1.,1.);
      for(int a=0;a<4;++a){ x[a]=p0[a]; for(int b=0;b<3;++b) x[a] += (MB[a][b]*r[b]-C[a][b])*interval(-1.,1.); }
      IVector xc(4), xr(4); for(int a=0;a<4;++a){ xc[a]=interval(x[a].mid().leftBound()); xr[a]=x[a]-xc[a]; }
      C0Rect2Set s(xc, C, r0, xr);
      interval T;
      IVector w = pm(s, Ystar, A, T, K);
      cout<<"OK"; for(int a=0;a<3;++a) cout<<" "<<w[a].leftBound()<<" "<<w[a].rightBound(); cout<<" T "<<T.leftBound()<<" "<<T.rightBound()<<endl;
    } catch(std::exception& e){ string mm=e.what(); for(char& ch:mm) if(ch=='\n') ch=' '; cout<<"ECHEC "<<mm.substr(0,120)<<endl; }
  }
}
