// Copie du rapporteur de wald_seg.cpp (fichier original non modifié).
// Différences :
//  * variable d'environnement RAP_HULL=1 : le gradient de phi = sdir*r*sqrt(q) est encadré sur l'enveloppe
//    convexe de la boîte ET du centre c (u -> hull(u,0), v -> hull(v,0)), comme l'exige la forme de la
//    valeur moyenne phi(c+Mw) = phi(c) + grad(xi).Mw, xi sur [c, c+Mw]. RAP_HULL absent/0 : formule originale.
//  * mode "rem" : n'intègre pas ; imprime pth0d, cu, cv, rem (bornes) pour contrôle externe en précision
//    multiple.
//  * variable RAP_NOCOL=1 : supprime la « colonne theta » de A (pour tester son effet).
#include <iostream>
#include <sstream>
#include <string>
#include <cstdlib>
#include <algorithm>
#include "capd/capdlib.h"
using namespace capd;
using namespace std;

static const char* VF = "par:L,B,E2;var:r,th,pr,pth;fun:"
  "(1-2/r)*pr,"
  "pth/(r^2),"
  "-(pr^2/r^2 - pth^2/r^3 + E2/(r^2*(1-2/r)^2) + (L/(r*sin(th))-B*r*sin(th))*(-L/(r^2*sin(th))-B*sin(th))),"
  "-((L/(r*sin(th))-B*r*sin(th))*(-L*cos(th)/(r*sin(th)^2)-B*r*cos(th)));";

int main(int argc, char* argv[]){
  cout.precision(17);
  string mode = argc > 1 ? argv[1] : "c0";
  bool hullFix = getenv("RAP_HULL") && atoi(getenv("RAP_HULL")) == 1;
  bool noCol = getenv("RAP_NOCOL") && atoi(getenv("RAP_NOCOL")) == 1;
  long Ln, Ld, Bn, Bd, En, Ed; int order;
  cin >> Ln >> Ld >> Bn >> Bd >> En >> Ed >> order;
  long Ld_ = Ld;
  string line; getline(cin, line);
  bool useC1 = (mode == "c1");
  bool remOnly = (mode == "rem");
  interval L = interval(Ln)/interval(Ld), B = interval(Bn)/interval(Bd), E2 = interval(En)/interval(Ed);
  IMap vf(VF); vf.setParameter("L", L); vf.setParameter("B", B); vf.setParameter("E2", E2);
  IOdeSolver solver(vf, order);
  while (getline(cin, line)) {
    if (line.empty()) continue;
    istringstream is(line);
    string id; long san, sad, tan_, tad; int sdir, tdir;
    double ul, uh, vl, vh, cr, cp, m11, m12, m21, m22, dr, dp, a11, a12, a21, a22;
    is >> id >> san >> sad >> sdir >> tan_ >> tad >> tdir >> ul >> uh >> vl >> vh >> cr >> cp >> m11 >> m12 >> m21 >> m22 >> dr >> dp >> a11 >> a12 >> a21 >> a22;
    try {
      interval th0 = interval::pi()/2 + interval(san)/interval(sad);
      interval th1 = interval::pi()/2 + interval(tan_)/interval(tad);
      interval s0 = sin(th0);
      interval u(ul, uh), v(vl, vh);
      interval r = interval(cr) + interval(m11)*u + interval(m12)*v;
      interval pr = interval(cp) + interval(m21)*u + interval(m22)*v;
      auto qfun = [&](interval rr, interval pp) { interval ff = 1 - 2/rr; interval WW = L/(rr*s0) - B*rr*s0; return E2/ff - 1 - WW*WW - ff*pp*pp; };
      auto grad = [&](interval rr, interval pp, interval& gr, interval& gp) {
        interval ff = 1 - 2/rr, fp = 2/(rr*rr), WW = L/(rr*s0) - B*rr*s0, Wp = -L/(rr*rr*s0) - B*s0;
        interval qq = E2/ff - 1 - WW*WW - ff*pp*pp;
        interval qr = -E2*fp/(ff*ff) - 2*WW*Wp - fp*pp*pp, qp = -2*ff*pp;
        interval sq = sqrt(qq);
        gr = interval(sdir)*(sq + rr*qr/(2*sq)); gp = interval(sdir)*(rr*qp/(2*sq));
      };
      interval q = qfun(r, pr);
      if (!(q.leftBound() > 0)) { cout << id << " FAIL energie" << endl; continue; }
      // Enveloppe utilisée pour le gradient
      interval ug = u, vg = v;
      if (hullFix) { ug = interval(std::min(ul, 0.0), std::max(uh, 0.0)); vg = interval(std::min(vl, 0.0), std::max(vh, 0.0)); }
      interval rg = interval(cr) + interval(m11)*ug + interval(m12)*vg;
      interval prg = interval(cp) + interval(m21)*ug + interval(m22)*vg;
      if (!(qfun(rg, prg).leftBound() > 0)) { cout << id << " FAIL energie_hull" << endl; continue; }
      interval rc = interval(cr), pc = interval(cp);
      interval qc = qfun(rc, pc);
      if (!(qc.leftBound() > 0)) { cout << id << " FAIL energie_c" << endl; continue; }
      interval phic = interval(sdir)*rc*sqrt(qc);
      interval gbr, gbp, gcr, gcp;
      grad(rg, prg, gbr, gbp); grad(rc, pc, gcr, gcp);
      interval Gu_box = gbr*interval(m11) + gbp*interval(m21), Gv_box = gbr*interval(m12) + gbp*interval(m22);
      double cu = (gcr*interval(m11) + gcp*interval(m21)).mid().leftBound();
      double cv = (gcr*interval(m12) + gcp*interval(m22)).mid().leftBound();
      double pth0d = phic.mid().leftBound();
      interval rem = (phic - interval(pth0d)) + (Gu_box - interval(cu))*u + (Gv_box - interval(cv))*v;
      if (remOnly) {
        cout << id << " REM " << pth0d << " " << cu << " " << cv << " " << rem.leftBound() << " " << rem.rightBound() << endl;
        continue;
      }
      double th0d = th0.mid().leftBound();
      IVector mid0(4); mid0[0] = interval(cr); mid0[1] = interval(th0d); mid0[2] = interval(cp); mid0[3] = interval(pth0d);
      IMatrix C(4,4); C[0][0] = m11; C[0][2] = m12; C[2][0] = m21; C[2][2] = m22; C[1][1] = 1; C[3][3] = 1;
      C[3][0] = cu; C[3][2] = cv;
      IVector r0(4); r0[0] = u; r0[1] = th0 - interval(th0d); r0[2] = v; r0[3] = rem;
      IVector d(4); d[0] = interval(dr); d[1] = th1; d[2] = interval(dp);
      interval n11(a11), n12(a12), n21(a21), n22(a22);
      interval det = n11*n22 - n12*n21;
      if (det.contains(0.0)) { cout << id << " FAIL det" << endl; continue; }
      IMatrix A(4,4); A[0][0] = n22/det; A[0][2] = -n12/det; A[2][0] = -n21/det; A[2][2] = n11/det;
      if (!noCol) {
        double Ldd = double(Ln)/Ld_, Bd_ = double(Bn)/Bd, E2d = double(En)/Ed;
        double th1d = th1.mid().leftBound(), s1 = sin(th1d), rr = dr, pp = dp, ff = 1 - 2/rr;
        double WW = Ldd/(rr*s1) - Bd_*rr*s1, Wr = -Ldd/(rr*rr*s1) - Bd_*s1;
        double qq = E2d/ff - 1 - WW*WW - ff*pp*pp;
        if (qq > 0) {
          double pth = tdir * rr * sqrt(qq);
          double f0 = ff*pp, f1 = pth/(rr*rr);
          double f2 = -(pp*pp/(rr*rr) - pth*pth/(rr*rr*rr) + E2d/(rr*rr*ff*ff) + WW*Wr);
          double a00 = A[0][0].mid().leftBound(), a02 = A[0][2].mid().leftBound();
          double a20 = A[2][0].mid().leftBound(), a22 = A[2][2].mid().leftBound();
          A[0][1] = interval(-(a00*f0 + a02*f2)/f1);
          A[2][1] = interval(-(a20*f0 + a22*f2)/f1);
        }
      }
      ICoordinateSection sec(4, 1, th1);
      IPoincareMap pm(solver, sec, tdir > 0 ? poincare::MinusPlus : poincare::PlusMinus);
      interval T; IVector y;
      if (useC1) { C1HORect2Set set(mid0, C, r0); y = pm(set, d, A, T); }
      else { C0HOTripletonSet set(mid0, C, r0); y = pm(set, d, A, T); }
      cout << id << " OK " << y[0].leftBound() << " " << y[0].rightBound() << " "
           << y[2].leftBound() << " " << y[2].rightBound() << " "
           << T.leftBound() << " " << T.rightBound() << endl;
    } catch (exception& e) {
      string w = e.what(); for (auto& ch : w) if (ch=='\n') ch=' ';
      cout << id << " FAIL " << w.substr(0, 80) << endl;
    }
  }
  return 0;
}
