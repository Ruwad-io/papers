// Fact (F10): vertical distance F(y') of the two leaves P({y1} x [-eta,eta]), y1 < C, and P({y2} x [-eta,eta]), y2 > C,
// that have the same abscissa y' on the section.
//
// usage:  sep 3.0 < PAIRS       PAIRS: lines "y'  y1  y2" with three intervals (two numbers each), written by `thin
// pairs`
//
// F is about 1e-15, so it would be lost in a difference of two enclosures. Let X1, X2 be the two solutions. The vector
// field f is quadratic, so d = X1 - X2 satisfies the linear equation d' = Df((X1+X2)/2) d exactly. If l' = -Df^T l,
// then l.d is constant. The two orbits arrive in the section at time 0 with the same y'. So d(0) = (0, 0, F), and with
// l(-T) = (0,0,1), T = 3,
//   F = d_z(-T) / l_z(0).
// The program finds the return time R of each orbit, encloses the point of the orbit at time R - T after the start, and
// integrates the two orbits together with l for the time T. Method: C^0-Lohner algorithm of CAPD 6.1 with Taylor
// methods of order 20, in binary64 interval arithmetic (filib). Output: one line per pair: y' (two ends), F (two ends),
// then d_z(-T) and l_z(0). The numbers are rounded to 7 digits; the program `thin` enlarges F by the relative error
// 1e-5.
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include "capd/capdlib.h"
#include "zeta0.h"
using namespace capd;

int main(int argc, char** argv) {
  if (argc < 2) {
    std::cerr << "usage: sep T < pairs\n";
    return 2;
  }
  double T = atof(argv[1]);
  I a = I(1) / I(5), c = I(57) / I(10);
  IMap field("par:a,b,c;var:x,y,z;fun:-(y+z),x+a*y,b+z*(x-c);");
  field.setParameter("a", a);
  field.setParameter("b", a);
  field.setParameter("c", c);
  IOdeSolver solver(field, 20);
  solver.setAbsoluteTolerance(1e-14);
  solver.setRelativeTolerance(1e-14);
  ICoordinateSection section(3, 0);
  IPoincareMap map(solver, section, poincare::MinusPlus);
  ITimeMap flow(solver);
  // two orbits (x,y,z), (X,Y,Z), and the vector (l,m,n) with the adjoint equation at the midpoint
  IMap triple(
      "par:a,b,c;var:x,y,z,X,Y,Z,l,m,n;fun:-(y+z),x+a*y,b+z*(x-c),-(Y+Z),X+a*Y,b+Z*(X-c),"
      "-(m+0.5*(z+Z)*n),l-a*m,l-(0.5*(x+X)-c)*n;");
  triple.setParameter("a", a);
  triple.setParameter("b", a);
  triple.setParameter("c", c);
  IOdeSolver tripleSolver(triple, 20);
  tripleSolver.setAbsoluteTolerance(1e-12);
  tripleSolver.setRelativeTolerance(1e-12);
  ITimeMap tripleFlow(tripleSolver);

  double v[6];
  while (scanf("%lf %lf %lf %lf %lf %lf", v, v + 1, v + 2, v + 3, v + 4, v + 5) == 6) {
    try {
      IVector q(9);
      for (int k = 0; k < 2; k++) {
        // the start set {(0, y, zeta0(y) + u)}, y in the interval number k, in the form c0 + M r
        I y(v[2 + 2 * k], v[3 + 2 * k]);
        double middle = y.mid().leftBound();
        Zeta zm = zetaDirect(I(middle));
        IVector c0(3), r(3);
        c0[0] = 0;
        c0[1] = I(middle);
        c0[2] = zm.v;
        IMatrix M = IMatrix::Identity(3);
        M[2][1] = zm.d1;
        r[1] = y - middle;
        r[2] = zetaDirect(y).v - c0[2] - M[2][1] * r[1] + I(-ETA, ETA);
        // return time R, then the points of the orbits at all times in the interval R - T
        C0Rect2Set set(c0, M, r);
        I time;
        map(set, time);
        I before = time - I(T);
        C0Rect2Set again(c0, M, r);
        IVector w = flow(before, again);
        I reached = again.getCurrentTime();
        if (!(reached.leftBound() <= before.leftBound() && reached.rightBound() >= before.rightBound()))
          throw std::runtime_error("the integration stopped before the end");
        for (int i = 0; i < 3; i++) q[3 * k + i] = w[i];
      }
      q[6] = q[7] = 0;
      q[8] = 1;
      I dz = q[2] - q[5];
      C0Rect2Set set(q);
      IVector e = tripleFlow(I(T), set);
      I F = dz / e[8];
      printf("%.10g %.10g %.6e %.6e  dz %.4e %.4e l3 %.4e %.4e\n", v[0], v[1], F.leftBound(), F.rightBound(),
             dz.leftBound(), dz.rightBound(), e[8].leftBound(), e[8].rightBound());
    } catch (std::exception& e) {
      printf("%.10g %.10g FAIL %s\n", v[0], v[1], std::string(e.what()).substr(0, 80).c_str());
    }
    fflush(stdout);
  }
}
