// Fact (F1), continued: ln det DP, the derivative of P with respect to the parameter c, and first derivatives at the
// centers.
//
// usage:  det i0 i1          computes the cells i0, ..., i1 - 1 of the 15360 cells
//
// det DP is between 1e-17 and 4e-7, so it cannot be computed as a difference of products. Liouville's formula gives
//   ln det DP = integral of the divergence (x + a - c) along the orbit + ln( x'(start) / x'(end) ),  x' = -(y+z),
// and the integral is an additional variable w. The parameter c is an additional variable too: dP/dc is a column of the
// derivative of the return map of the extended system.
// Method: C^1-Lohner algorithm of CAPD 6.1 with Taylor methods of order 20, in binary64 interval arithmetic (filib).
// Output: one line per cell, with the index, the left end of the cell and 9 intervals, two numbers each:
//   on the cell: ln det DP, dY/dc, dU/dc;   at the center (ym, u = 0): Y, U, a, b, alpha, beta.
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include "capd/capdlib.h"
#include "zeta0.h"
using namespace capd;

int main(int argc, char** argv) {
  if (argc < 3) {
    std::cerr << "usage: det i0 i1\n";
    return 2;
  }
  int first = atoi(argv[1]), end = atoi(argv[2]);
  I a = I(1) / I(5), parameter = I(57) / I(10);
  // extended system with the variables x, y, z, c, w
  IMap extended("par:a,b;var:x,y,z,c,w;fun:-(y+z),x+a*y,b+z*(x-c),0,x+a-c;");
  extended.setParameter("a", a);
  extended.setParameter("b", a);
  IOdeSolver solver(extended, 20);
  solver.setAbsoluteTolerance(1e-16);
  solver.setRelativeTolerance(1e-16);
  ICoordinateSection section(5, 0);
  IPoincareMap map(solver, section, poincare::MinusPlus);
  // the system itself, for the centers
  IMap field("par:a,b,c;var:x,y,z;fun:-(y+z),x+a*y,b+z*(x-c);");
  field.setParameter("a", a);
  field.setParameter("b", a);
  field.setParameter("c", parameter);
  IOdeSolver pointSolver(field, 20);
  pointSolver.setAbsoluteTolerance(1e-17);
  pointSolver.setRelativeTolerance(1e-17);
  ICoordinateSection pointSection(3, 0);
  IPoincareMap pointMap(pointSolver, pointSection, poincare::MinusPlus);

  for (int i = first; i < end; i++) {
    try {
      double left = Y0 + i * WIDTH, middle = left + WIDTH / 2;
      I cell(left, left + WIDTH), dy = cell - I(middle);
      Zeta zm = zetaDirect(I(middle)), zc = zetaDirect(cell);

      // the whole cell, in the form c + M r as in cells.cpp
      IVector c(5), r(5);
      c[0] = 0;
      c[1] = I(middle);
      c[2] = zm.v;
      c[3] = parameter;
      c[4] = 0;
      IMatrix M = IMatrix::Identity(5);
      M[2][1] = zm.d1;
      r[1] = dy;
      r[2] = I(-ETA, ETA) + I(0, 1) * zc.d2 * power(dy, 2) / 2.0;
      C1Rect2Set set(c, M, r);
      IMatrix flowD(5, 5);
      I time;
      IVector q = map(set, flowD, time);
      IMatrix D = map.computeDP(q, flowD);
      I z = zm.v + zm.d1 * r[1] + r[2];
      I logDet = q[4] + log((cell + z) / (q[1] + q[2]));
      I Yc = D[1][3], Zc = D[2][3];
      I Uc = Zc - zetaDirect(q[1]).d1 * Yc;

      // the center
      IVector c0(3);
      c0[0] = 0;
      c0[1] = I(middle);
      c0[2] = zm.v;
      C1Rect2Set point(c0);
      IMatrix flowD0(3, 3);
      IVector q0 = pointMap(point, flowD0, time);
      IMatrix D0 = pointMap.computeDP(q0, flowD0);
      I Ya = D0[1][1] + D0[1][2] * zm.d1, Yb = D0[1][2], Za = D0[2][1] + D0[2][2] * zm.d1, Zb = D0[2][2];
      Zeta zi = zetaDirect(q0[1]);
      I alpha = Za - zi.d1 * Ya, beta = Zb - zi.d1 * Yb, U0 = q0[2] - zi.v;

      printf("%d %.17g", i, left);
      for (const I& v : {logDet, Yc, Uc, q0[1], U0, Ya, Yb, alpha, beta}) print(v);
      printf("\n");
    } catch (std::exception& e) {
      printf("%d FAIL %s\n", i, e.what());
    }
    fflush(stdout);
  }
}
