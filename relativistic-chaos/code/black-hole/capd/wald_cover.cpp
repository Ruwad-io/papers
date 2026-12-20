// Application de premier retour rigoureuse (CAPD) pour une particule chargée
// autour d'un trou noir de Schwarzschild dans le champ uniforme de Wald.
// Unités M = 1, masse 1 ; b = qB/2 ; énergie E, moment L ; H = -1/2.
// Section Sigma = {theta = pi/2, p_theta > 0}, coordonnées (r, p_r).
//
// Entrée (stdin) : une ligne d'en-tête (puis voir le format des lignes plus bas)
//   L_num L_den B_num B_den E2_num E2_den order niter   (on calcule P^niter)
// puis des lignes "id u_lo u_hi v_lo v_hi  c_r c_pr m11 m12 m21 m22  d_r d_pr a11 a12 a21 a22" :
// la boîte source est x = c + M (u, v), (u, v) dans [u_lo,u_hi]x[v_lo,v_hi] ; on sort
//   (U, V) = N^{-1} (P^niter(x) - d), N = [[a11,a12],[a21,a22]], encadré rigoureusement, et le dernier temps de retour.
// Sortie : "id OK y1_lo y1_hi y2_lo y2_hi T_lo T_hi" ou "id FAIL raison".
#include <iostream>
#include <sstream>
#include <string>
#include "capd/capdlib.h"
using namespace capd;
using namespace std;

int main(int argc, char* argv[]){
  cout.precision(17);
  // argv[1] = "c1" : ensembles C1 (Lohner sur le flot et sa dérivée), sinon C0 (tripleton)
  bool useC1 = (argc > 1 && string(argv[1]) == "c1");
  long Ln, Ld, Bn, Bd, En, Ed; int order, niter;
  cin >> Ln >> Ld >> Bn >> Bd >> En >> Ed >> order >> niter;
  interval L = interval(Ln)/interval(Ld), B = interval(Bn)/interval(Bd), E2 = interval(En)/interval(Ed);
  IMap vf("par:L,B,E2;var:r,th,pr,pth;fun:"
          "(1-2/r)*pr,"
          "pth/(r^2),"
          "-(pr^2/r^2 - pth^2/r^3 + E2/(r^2*(1-2/r)^2) + (L/(r*sin(th))-B*r*sin(th))*(-L/(r^2*sin(th))-B*sin(th))),"
          "-((L/(r*sin(th))-B*r*sin(th))*(-L*cos(th)/(r*sin(th)^2)-B*r*cos(th)));");
  vf.setParameter("L", L); vf.setParameter("B", B); vf.setParameter("E2", E2);
  IOdeSolver solver(vf, order);
  ICoordinateSection section(4, 1, interval::pi()/2);
  IPoincareMap pm(solver, section, poincare::MinusPlus);
  string line;
  getline(cin, line);
  while (getline(cin, line)) {
    if (line.empty()) continue;
    istringstream is(line);
    // id u_lo u_hi v_lo v_hi | source frame c_r c_pr m11 m12 m21 m22 | target frame d_r d_pr a11 a12 a21 a22
    string id; double ul, uh, vl, vh, cr, cp, m11, m12, m21, m22, dr, dp, a11, a12, a21, a22;
    is >> id >> ul >> uh >> vl >> vh >> cr >> cp >> m11 >> m12 >> m21 >> m22 >> dr >> dp >> a11 >> a12 >> a21 >> a22;
    try {
      interval u(ul, uh), v(vl, vh);
      interval r = interval(cr) + interval(m11)*u + interval(m12)*v;
      interval pr = interval(cp) + interval(m21)*u + interval(m22)*v;
      // p_theta = phi(r, pr) = r sqrt(q(r, pr)) sur le niveau d'énergie H = -1/2.
      // Forme de la valeur moyenne : phi(x) = phi(c) + grad phi(xi) . (x - c), xi dans la boîte,
      // ce qui garde la dépendance de p_theta en (u, v) dans la représentation affine (Lohner).
      auto qfun = [&](interval rr, interval pp) { interval ff = 1 - 2/rr; interval WW = L/rr - B*rr; return E2/ff - 1 - WW*WW - ff*pp*pp; };
      auto grad = [&](interval rr, interval pp, interval& gr, interval& gp) {
        interval ff = 1 - 2/rr, fp = 2/(rr*rr), WW = L/rr - B*rr, Wp = -L/(rr*rr) - B;
        interval qq = E2/ff - 1 - WW*WW - ff*pp*pp;
        interval qr = -E2*fp/(ff*ff) - 2*WW*Wp - fp*pp*pp, qp = -2*ff*pp;
        interval sq = sqrt(qq);
        gr = sq + rr*qr/(2*sq); gp = rr*qp/(2*sq);
      };
      interval q = qfun(r, pr);
      if (!(q.leftBound() > 0)) { cout << id << " FAIL energie" << endl; continue; }
      interval rc = interval(cr), pc = interval(cp);
      interval qc = qfun(rc, pc);
      interval phic = rc*sqrt(qc);
      interval gbr, gbp, gcr, gcp;
      grad(r, pr, gbr, gbp); grad(rc, pc, gcr, gcp);
      interval Gu_box = gbr*interval(m11) + gbp*interval(m21), Gv_box = gbr*interval(m12) + gbp*interval(m22);
      double cu = (gcr*interval(m11) + gcp*interval(m21)).mid().leftBound();
      double cv = (gcr*interval(m12) + gcp*interval(m22)).mid().leftBound();
      double pth0d = phic.mid().leftBound();
      interval rem = (phic - interval(pth0d)) + (Gu_box - interval(cu))*u + (Gv_box - interval(cv))*v;
      IVector mid0(4); mid0[0] = interval(cr); mid0[1] = interval((interval::pi()/2).mid().leftBound()); mid0[2] = interval(cp); mid0[3] = interval(pth0d);
      IMatrix C(4,4); C[0][0] = m11; C[0][2] = m12; C[2][0] = m21; C[2][2] = m22; C[1][1] = 1; C[3][3] = 1;
      C[3][0] = cu; C[3][2] = cv;
      IVector r0(4); r0[0] = u; r0[1] = interval::pi()/2 - mid0[1]; r0[2] = v; r0[3] = rem;
      IVector d(4); d[0] = interval(dr); d[2] = interval(dp);
      // Repère cible : x = d + N (U, V) avec N = [[a11, a12], [a21, a22]] (doubles exacts) ;
      // on calcule (U, V) = N^{-1} (x - d) avec N^{-1} encadrée en arithmétique d'intervalles.
      interval n11(a11), n12(a12), n21(a21), n22(a22);
      interval det = n11*n22 - n12*n21;
      if (det.contains(0.0)) { cout << id << " FAIL det" << endl; continue; }
      IMatrix A(4,4); A[0][0] = n22/det; A[0][2] = -n12/det; A[2][0] = -n21/det; A[2][2] = n11/det;
      interval T;
      // n-ième retour calculé par CAPD lui-même (le temps T est celui du dernier retour)
      IVector y;
      if (useC1) { C1HORect2Set set(mid0, C, r0); y = pm(set, d, A, T, niter); }
      else { C0HOTripletonSet set(mid0, C, r0); y = pm(set, d, A, T, niter); }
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
