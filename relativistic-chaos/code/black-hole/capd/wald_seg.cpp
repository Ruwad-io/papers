// Applications de passage entre sections (CAPD), particule chargée autour de Schwarzschild
// dans le champ uniforme de Wald (M = 1, masse 1, b = qB/2, H = -1/2).
// Sections S(a, dir) = {theta = pi/2 + a, signe(p_theta) = dir}, a rationnel (a_num/a_den), coordonnées (r, p_r).
// Sur une section, p_theta = dir * r * sqrt(q),
//   q = E2/f - 1 - W^2 - f p_r^2,  W = L/(r s0) - b r s0,  s0 = sin(theta0), f = 1 - 2/r.
// Usage : wald_seg num   (calcul flottant)  |  wald_seg c0 / c1   (rigoureux, ensembles C0 / C1 de CAPD)
// En-tête : L_num L_den B_num B_den E2_num E2_den order
// Ligne (num) : id sa_num sa_den sdir ta_num ta_den tdir r pr
//   sortie : id r' pr' T
// Ligne (c0/c1) : id sa_num sa_den sdir ta_num ta_den tdir u_lo u_hi v_lo v_hi c_r c_pr m11 m12 m21 m22 d_r d_pr a11 a12 a21 a22
//   boîte source x = c + M (u, v) sur la section source ; sortie (U, V) = N^{-1}(x' - d) encadrée, N = [[a11,a12],[a21,a22]] :
//   "id OK Ulo Uhi Vlo Vhi Tlo Thi" ou "id FAIL raison".
#include <iostream>
#include <sstream>
#include <string>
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
  long Ln, Ld, Bn, Bd, En, Ed; int order;
  cin >> Ln >> Ld >> Bn >> Bd >> En >> Ed >> order;
  long Ld_ = Ld;
  string line; getline(cin, line);
  if (mode == "num") {
    double L = double(Ln)/Ld, B = double(Bn)/Bd, E2 = double(En)/Ed;
    DMap vf(VF); vf.setParameter("L", L); vf.setParameter("B", B); vf.setParameter("E2", E2);
    DOdeSolver solver(vf, order);
    while (getline(cin, line)) {
      if (line.empty()) continue;
      istringstream is(line); string id; long san, sad, tan_, tad; int sdir, tdir; double r, pr;
      is >> id >> san >> sad >> sdir >> tan_ >> tad >> tdir >> r >> pr;
      try {
        double th0 = M_PI/2 + double(san)/sad, th1 = M_PI/2 + double(tan_)/tad;
        double s0 = sin(th0), f = 1 - 2/r, W = L/(r*s0) - B*r*s0;
        double q = E2/f - 1 - W*W - f*pr*pr;
        if (q <= 0) { cout << id << " FAIL energie" << endl; continue; }
        DVector x(4); x[0] = r; x[1] = th0; x[2] = pr; x[3] = sdir * r * sqrt(q);
        DCoordinateSection sec(4, 1, th1);
        DPoincareMap pm(solver, sec, tdir > 0 ? poincare::MinusPlus : poincare::PlusMinus);
        double T = 0; DVector y = pm(x, T);
        cout << id << " " << y[0] << " " << y[2] << " " << T << endl;
      } catch (exception& e) { cout << id << " FAIL" << endl; }
    }
    return 0;
  }
  bool useC1 = (mode == "c1");
  interval L = interval(Ln)/interval(Ld), B = interval(Bn)/interval(Bd), E2 = interval(En)/interval(Ed);
  IMap vf(VF); vf.setParameter("L", L); vf.setParameter("B", B); vf.setParameter("E2", E2);
  IOdeSolver solver(vf, order);
  // Tolérances (facultatif) : variable d'environnement WALD_TOL (absolue = relative)
  if (getenv("WALD_TOL")) { double tol = atof(getenv("WALD_TOL")); solver.setAbsoluteTolerance(tol); solver.setRelativeTolerance(tol); }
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
      // p_theta = phi(r, pr) = sdir * r sqrt(q) sur le niveau d'énergie, forme de la valeur moyenne autour de c.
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
      interval rc = interval(cr), pc = interval(cp);
      interval qc = qfun(rc, pc);
      if (!(qc.leftBound() > 0)) { cout << id << " FAIL energie_c" << endl; continue; }
      interval phic = interval(sdir)*rc*sqrt(qc);
      interval gbr, gbp, gcr, gcp;
      // Forme de la valeur moyenne : le gradient doit être encadré sur le segment [c, x] pour tout x de la boîte,
      // donc sur l'enveloppe de la boîte et du centre c (u = v = 0), pas sur la seule boîte
      // (correction du 19 déc. 2026 après le rapport du rapporteur : A0 ne contient pas son centre).
      interval uH(std::min(ul, 0.0), std::max(uh, 0.0)), vH(std::min(vl, 0.0), std::max(vh, 0.0));
      interval rH = interval(cr) + interval(m11)*uH + interval(m12)*vH;
      interval prH = interval(cp) + interval(m21)*uH + interval(m22)*vH;
      if (!(qfun(rH, prH).leftBound() > 0)) { cout << id << " FAIL energie_enveloppe" << endl; continue; }
      grad(rH, prH, gbr, gbp); grad(rc, pc, gcr, gcp);
      interval Gu_box = gbr*interval(m11) + gbp*interval(m21), Gv_box = gbr*interval(m12) + gbp*interval(m22);
      double cu = (gcr*interval(m11) + gcp*interval(m21)).mid().leftBound();
      double cv = (gcr*interval(m12) + gcp*interval(m22)).mid().leftBound();
      double pth0d = phic.mid().leftBound();
      interval rem = (phic - interval(pth0d)) + (Gu_box - interval(cu))*u + (Gv_box - interval(cv))*v;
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
      // Colonne theta de A : sur la section cible, theta - theta1 = 0 exactement pour l'image vraie, donc
      // n'importe quel coefficient y est permis. On le choisit pour annuler (au premier ordre) la composante
      // du champ de vecteurs au point d : l'incertitude sur le temps de retour ne se propage plus dans (U, V).
      {
        double Ld = double(Ln)/Ld_, Bd_ = double(Bn)/Bd, E2d = double(En)/Ed;
        double th1d = th1.mid().leftBound(), s1 = sin(th1d), c1 = cos(th1d), rr = dr, pp = dp, ff = 1 - 2/rr;
        double WW = Ld/(rr*s1) - Bd_*rr*s1, Wr = -Ld/(rr*rr*s1) - Bd_*s1;
        double qq = E2d/ff - 1 - WW*WW - ff*pp*pp;
        if (qq > 0) {
          double pth = tdir * rr * sqrt(qq);
          double f0 = ff*pp, f1 = pth/(rr*rr);
          double f2 = -(pp*pp/(rr*rr) - pth*pth/(rr*rr*rr) + E2d/(rr*rr*ff*ff) + WW*Wr);
          (void)c1;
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
