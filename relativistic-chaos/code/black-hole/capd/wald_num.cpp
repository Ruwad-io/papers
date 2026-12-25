// Itérés numériques (non rigoureux, double, Taylor CAPD) de l'application de premier retour
// sur Sigma = {theta = pi/2, p_theta > 0} ; même champ que wald_cover.cpp.
// Entrée : "L B E2 order" puis lignes "id r pr n" ; sortie "id k r_k pr_k T_k" (k = 1..n).
#include <iostream>
#include <sstream>
#include <cmath>
#include "capd/capdlib.h"
using namespace capd; using namespace std;
int main(){
  cout.precision(17);
  double L, B, E2; int order; cin >> L >> B >> E2 >> order;
  DMap vf("par:L,B,E2;var:r,th,pr,pth;fun:(1-2/r)*pr,pth/(r^2),"
          "-(pr^2/r^2 - pth^2/r^3 + E2/(r^2*(1-2/r)^2) + (L/(r*sin(th))-B*r*sin(th))*(-L/(r^2*sin(th))-B*sin(th))),"
          "-((L/(r*sin(th))-B*r*sin(th))*(-L*cos(th)/(r*sin(th)^2)-B*r*cos(th)));");
  vf.setParameter("L", L); vf.setParameter("B", B); vf.setParameter("E2", E2);
  DOdeSolver solver(vf, order);
  DCoordinateSection section(4, 1, M_PI/2);
  DPoincareMap pm(solver, section, poincare::MinusPlus);
  string line; getline(cin, line);
  while (getline(cin, line)) {
    if (line.empty()) continue;
    istringstream is(line); string id; double r, pr; int n; is >> id >> r >> pr >> n;
    double f = 1-2/r, W = L/r - B*r, q = E2/f - 1 - W*W - f*pr*pr;
    if (q <= 0) { cout << id << " FAIL energie" << endl; continue; }
    DVector x(4); x[0]=r; x[1]=M_PI/2; x[2]=pr; x[3]=r*sqrt(q);
    try {
      for (int k=1;k<=n;k++){ double T=0; x = pm(x, T); x[1]=M_PI/2;
        cout << id << " " << k << " " << x[0] << " " << x[2] << " " << T << "\n"; }
    } catch (exception& e) { cout << id << " FAIL" << endl; }
  }
}
