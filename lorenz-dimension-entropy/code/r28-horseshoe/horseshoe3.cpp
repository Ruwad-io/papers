// Certification du fer a cheval de Lorenz (sigma=10, r=28, b=8/3), piste Palmer C1, version 2 (forme de la valeur moyenne).
// Branche i : F_i = S^e o P^{m_i}, P = premier retour descendant sur z = 27, S(x,y,z) = (-x,-y,z).
// Carte de la section : p(sigma, nu) = sigma*(1, 5/4) + nu*(-5/4, 1) ; inverse (sigma, nu) = (16/41)(x + 5y/4, -5x/4 + y).
// Rectangle R_i = { p(sigma, h(sigma) + w) : sigma in [lo_i, hi_i], |w| <= eps }, h polynome fixe.
// Pour chaque morceau X (parallelogramme convexe contenant un morceau du rectangle) :
//   A P(X) inclus dans A P(x0) + (A DP(X) C) (r0 - mid r0)           (valeur moyenne, X convexe)
//   w'(P X) inclus dans w'(P x0) + [(A_nu - h'(Sig) A_sig) DP(X) C] (r0 - mid r0)
// Bornes C^1 : |det DF| = exp(-(41/3) T) |zdot(x)| / |zdot(Fx)|, sigma_min = |det| / sigma_max, sigma_max <= norme de Frobenius.
#include <iostream>
#include <fstream>
#include <vector>
#include <string>
#include <functional>
#include <cmath>
#include "capd/capdlib.h"
using namespace capd;
using namespace std;

static vector<double> hc;
static int MAXDEPTH=8; static int NW=1; static bool DIAG=false;
interval hpoly(interval s){ interval r(0.0); for(double a: hc) r = r*s + interval(a); return r; }
interval dhpoly(interval s){ interval r(0.0); int n=hc.size(); for(int i=0;i<n-1;i++) r = r*s + interval(hc[i])*interval(double(n-1-i)); return r; }

struct Branch { string name; int m; double lo, hi; int npieces; };

int main(int argc, char** argv){
  if(argc<2){ cerr<<"usage: horseshoe2 params.txt"<<endl; return 2; }
  ifstream in(argv[1]);
  if(argc>2) MAXDEPTH=atoi(argv[2]);
  if(argc>3) NW=atoi(argv[3]);
  if(argc>4) DIAG=true;
  int nh; in>>nh; hc.resize(nh); for(int i=0;i<nh;i++) in>>hc[i];
  double eps, eta, tol, pmtol; int order; in>>eps>>eta>>order>>tol>>pmtol;
  int nb; in>>nb; vector<Branch> br(nb);
  for(int i=0;i<nb;i++) in>>br[i].name>>br[i].m>>br[i].lo>>br[i].hi>>br[i].npieces;
  cout.precision(12);

  IMap vf("par:q;var:x,y,z;fun:10*(y-x),x*(28-z)-y,x*y-q*z;");
  vf.setParameter("q", interval(8.0)/interval(3.0));
  IOdeSolver solver(vf, order);
  solver.setAbsoluteTolerance(tol); solver.setRelativeTolerance(tol);
  ICoordinateSection section(3,2,interval(27.0));
  IPoincareMap pm(solver, section, poincare::PlusMinus, pmtol);

  IMatrix C(3,3); C[0][0]=1; C[0][1]=-1.25; C[1][0]=1.25; C[1][1]=1; C[2][2]=1;
  interval k = interval(16.0)/interval(41.0);
  IMatrix A(3,3); A[0][0]=k; A[0][1]=1.25*k; A[1][0]=-1.25*k; A[1][1]=k; A[2][2]=1;
  IVector zero(3);

  // piece of the chart region sigma in sig, w in wr  ->  x + C r0 (contains it), convex parallelogram
  auto makeSet = [&](interval sig, interval wr, IVector& x, IVector& r0){
    double sm = sig.mid().leftBound();
    interval hm = hpoly(interval(sm));
    x = IVector(3); x[0] = interval(sm) - 1.25*hm; x[1] = 1.25*interval(sm) + hm; x[2] = interval(27.0);
    r0 = IVector(3); r0[0] = sig - interval(sm); r0[1] = hpoly(sig) - hm + wr; r0[2] = 0;
  };

  struct Img { interval sig, w, T; int flip; double amin, smax; bool zok; };
  auto image = [&](const Branch& b, interval sig, interval wr)->Img{
    Img out; IVector x, r0; makeSet(sig, wr, x, r0);
    IVector rm = midVector(r0); IVector dr = r0 - rm;
    // centre (thin) : C^0 image
    IVector x0 = x + C*rm;
    C0HORect2Set s0(x0); interval T0;
    IVector y0 = pm(s0, zero, A, T0, b.m);
    // C^1 on X
    C1Rect2Set s1(x, C, r0);
    IMatrix M(3,3); interval T;
    IVector y = pm(s1, M, T, b.m);
    IMatrix DP = pm.computeDP(y, M, T);
    IMatrix G = A*DP*C;
    IVector Ay = A*y;
    int fs = (y0[1] > 0) ? 1 : ((y0[1] < 0) ? -1 : 0);
    out.flip = fs;
    interval sgn = (fs<0)? interval(-1.0) : interval(1.0);
    // sigma' and nu' by mean value, intersected with direct hull
    interval sig1 = y0[0] + G[0][0]*dr[0] + G[0][1]*dr[1];
    interval nu1  = y0[1] + G[1][0]*dr[0] + G[1][1]*dr[1];
    { interval t1, t2; if(intersection(sig1, Ay[0], t1)) sig1=t1; else out.flip=0; if(intersection(nu1, Ay[1], t2)) nu1=t2; else out.flip=0; }
    if(!(Ay[1] > 0 || Ay[1] < 0)) out.flip = 0;
    interval S = sgn*sig1;               // reduced sigma'
    // w' = sgn*nu' - h(sgn*sigma') ; gradient row: sgn*(G_nu - h'(S) G_sig)   (d/d(input))
    interval hp = dhpoly(S);
    interval g0 = sgn*(G[1][0] - hp*G[0][0]);
    interval g1 = sgn*(G[1][1] - hp*G[0][1]);
    interval w0 = sgn*y0[1] - hpoly(sgn*y0[0]);
    out.sig = S; out.w = w0 + g0*dr[0] + g1*dr[1]; out.T = T;
    // C^1 bounds
    interval fro2 = sqr(DP[0][0])+sqr(DP[0][1])+sqr(DP[1][0])+sqr(DP[1][1]);
    out.smax = sqrt(fro2).rightBound();
    IVector xin = x + C*r0;
    interval zin = xin[0]*xin[1] - interval(72.0);
    interval zout = y[0]*y[1] - (interval(8.0)/interval(3.0))*interval(27.0);
    out.zok = (zin.rightBound()<0 && zout.rightBound()<0);
    interval det = exp(-(interval(41.0)/interval(3.0))*interval(T.rightBound())) * interval((-zin).leftBound()) / interval((-zout).rightBound());
    out.amin = (det / interval(out.smax)).leftBound();
    return out;
  };

  bool allok = true;
  for(auto& b: br){
    double ds = (b.hi-b.lo)/b.npieces;
    // ---- covering: pieces of R_i, adaptive bisection (depth <= maxdepth)
    bool okcover=true, okflip=true; double wmax=0, w0max=0; int flip0=0; interval span; bool first=true; interval Tall;
    long nleaf=0, nfail=0; int maxdepth=MAXDEPTH;
    std::function<void(interval,int)> rec = [&](interval sig, int d){
      // image of the piece = union over NW slices in w ; sig/w/T hulls, flip must agree
      Img im; bool firstw=true;
      for(int q=0;q<NW;q++){
        double wl=-eps+2*eps*q/NW, wh=(q+1==NW)? eps : -eps+2*eps*(q+1)/NW;
        Img iq = image(b, sig, interval(wl,wh));
        if(firstw){ im=iq; firstw=false; }
        else { if(iq.flip!=im.flip) im.flip=0; im.sig=intervalHull(im.sig,iq.sig); im.T=intervalHull(im.T,iq.T);
               // w test is done per slice below: keep worst bound
               double lo=std::min<double>(im.w.leftBound(),iq.w.leftBound()), hi=std::max<double>(im.w.rightBound(),iq.w.rightBound());
               im.w=interval(lo,hi); }
      }
      if(DIAG && d==0){ IVector x,r0; cout<<"D "<<b.name<<" "<<sig.mid().leftBound()<<" "<<im.sig.mid().leftBound()<<" "<<im.sig.rightBound()-im.sig.leftBound()<<" "<<im.w.leftBound()<<" "<<im.w.rightBound()<<" "<<im.flip<<endl; }
      if(im.flip==0){ if(d<maxdepth){ rec(interval(sig.leftBound(),sig.mid().leftBound()),d+1); rec(interval(sig.mid().leftBound(),sig.rightBound()),d+1); return; } okflip=false; nfail++; return; }
      bool meets=false, good=true;
      for(auto& t: br) if(!(im.sig.rightBound() < t.lo || im.sig.leftBound() > t.hi)){ meets=true; if(!(im.w.leftBound() > -eps && im.w.rightBound() < eps)) good=false; }
      if(meets && !good && d<maxdepth){ rec(interval(sig.leftBound(),sig.mid().leftBound()),d+1); rec(interval(sig.mid().leftBound(),sig.rightBound()),d+1); return; }
      nleaf++;
      if(flip0==0) flip0=im.flip; else if(im.flip!=flip0) okflip=false;
      if(first){span=im.sig; Tall=im.T; first=false;} else {span=intervalHull(span,im.sig); Tall=intervalHull(Tall,im.T);}
      if(meets){ if(!good){okcover=false; nfail++;}
        wmax = std::max<double>(wmax, std::max<double>(fabs(im.w.leftBound()), fabs(im.w.rightBound()))); }
    };
    for(int e=0;e<b.npieces;e++){
      interval sig(b.lo+e*ds, e+1==b.npieces? b.hi : b.lo+(e+1)*ds);
      rec(sig,0);
    }
    cout<<b.name<<" cover leaves="<<nleaf<<" fails="<<nfail<<endl;
    // ---- edges
    double tlo=1e9, thi=-1e9; for(auto& t: br){ tlo=std::min<double>(tlo,t.lo); thi=std::max<double>(thi,t.hi); }
    Img eL = image(b, interval(b.lo), interval(-eps,eps));
    Img eR = image(b, interval(b.hi), interval(-eps,eps));
    bool okedge = (eL.flip==flip0 && eR.flip==flip0) &&
       ((eL.sig.rightBound() < tlo && eR.sig.leftBound() > thi) || (eR.sig.rightBound() < tlo && eL.sig.leftBound() > thi));
    cout<<b.name<<" edges: lo->"<<eL.sig<<" hi->"<<eR.sig<<" (targets hull ["<<tlo<<","<<thi<<"]) ok="<<okedge<<endl;
    cout<<b.name<<" cover: flip="<<flip0<<" flip_const="<<okflip<<" ok="<<okcover<<" max|w'|="<<wmax<<" (eps="<<eps<<") span="<<span<<" T="<<Tall<<endl;
    allok = allok && okflip && okcover && okedge;
    // ---- intermediate returns
    bool okint=true;
    for(int kk=1; kk<b.m; kk++){
      Branch bk=b; bk.m=kk; double lo2=b.lo-eta, hi2=b.hi+eta, ds2=(hi2-lo2)/b.npieces; interval sp; bool f1=true;
      for(int e=0;e<b.npieces;e++){
        interval sig(lo2+e*ds2, e+1==b.npieces? hi2 : lo2+(e+1)*ds2);
        IVector x, r0; makeSet(sig, interval(-eps-eta,eps+eta), x, r0);
        C0HORect2Set s(x, C, r0); interval T; IVector y = pm(s, zero, A, T, kk);
        int fs = (y[1]>0)?1:((y[1]<0)?-1:0); if(fs==0){okint=false; continue;}
        interval S = (fs<0)? -y[0] : y[0];
        if(f1){sp=S; f1=false;} else sp=intervalHull(sp,S);
        for(auto& t: br) if(!(S.rightBound() < t.lo-eta || S.leftBound() > t.hi+eta)) okint=false;
      }
      cout<<b.name<<" intermediate "<<kk<<": span="<<sp<<" avoids_all="<<okint<<endl;
    }
    allok = allok && okint;
    // ---- C^1 bounds on the enlarged rectangle
    double lo2=b.lo-eta, hi2=b.hi+eta, ds2=(hi2-lo2)/b.npieces;
    double amin=1e9, smaxmax=0, Tmax=0; bool okz=true;
    for(int e=0;e<b.npieces;e++){
      interval sig(lo2+e*ds2, e+1==b.npieces? hi2 : lo2+(e+1)*ds2);
      Img im = image(b, sig, interval(-eps-eta,eps+eta));
      amin=std::min<double>(amin,im.amin); smaxmax=std::max<double>(smaxmax,im.smax); Tmax=std::max<double>(Tmax,im.T.rightBound()); okz = okz && im.zok;
    }
    cout<<b.name<<" C1(enlarged): a_min="<<amin<<" log(1/a)="<<-log(amin)<<" smax="<<smaxmax<<" Tmax="<<Tmax<<" zdot_ok="<<okz<<endl;
    allok = allok && okz && amin>0;
  }
  cout<<"ALL_OK="<<allok<<endl;
  return allok?0:1;
}
