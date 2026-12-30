// Fact (F1): enclosures of the return map P and of its first and second derivatives on the cells of the tube.
//
// usage:  cells i0 i1        computes the cells i0, ..., i1 - 1 of the 15360 cells
//
// Method: C^2-Lohner algorithm of CAPD 6.1 with Taylor methods of order 20, in binary64 interval arithmetic (filib).
// The coordinates on the section are (y,u), u = z - zeta0(y), and P = (Y,U).
// Output: one line per cell, with the index, the left end of the cell and 13 intervals, two numbers each:
//   Y  U  a  b  alpha  beta  Y_yy  Y_yu  Y_uu  U_yy  U_yu  U_uu  return time.
// If the integration of a cell fails, the line has the word FAIL, and the programs that read the table stop.
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include "capd/capdlib.h"
#include "zeta0.h"
using namespace capd;

// zeta0 on a cell: the third derivative on the interval, the others by Taylor's formula at the midpoint.
static Zeta zetaOnInterval(const I& y) {
  I m = y.mid(), h = y - m;
  Zeta p = zetaDirect(m), q = zetaDirect(y), r;
  r.d3 = q.d3;
  r.d2 = p.d2 + h * q.d3;
  r.d1 = p.d1 + h * (p.d2 + h * q.d3 / 2.0);
  r.v = p.v + h * (p.d1 + h * (p.d2 / 2.0 + h * q.d3 / 6.0));
  r.d1 = meet(r.d1, p.d1 + h * r.d2);
  return r;
}

int main(int argc, char** argv) {
  if (argc < 3) {
    std::cerr << "usage: cells i0 i1\n";
    return 2;
  }
  int first = atoi(argv[1]), end = atoi(argv[2]);
  // the vector field, with a = b = 1/5 and c = 57/10 as intervals
  IMap field("par:a,b,c;var:x,y,z;fun:-(y+z),x+a*y,b+z*(x-c);", 2);
  field.setParameter("a", I(1) / I(5));
  field.setParameter("b", I(1) / I(5));
  field.setParameter("c", I(57) / I(10));
  // return map to {x = 0}, crossed with increasing x: with derivatives up to order 2, and without derivatives
  IC2OdeSolver solver(field, 20);
  solver.setAbsoluteTolerance(1e-16);
  solver.setRelativeTolerance(1e-16);
  ICoordinateSection section(3, 0);
  IC2PoincareMap map(solver, section, poincare::MinusPlus);

  for (int i = first; i < end; i++) {
    try {
      double left = Y0 + i * WIDTH, middle = left + WIDTH / 2;
      I cell(left, left + WIDTH), dy = cell - I(middle), du = I(-ETA, ETA);
      Zeta zm = zetaDirect(I(middle)), zc = zetaOnInterval(cell);

      // The set {(0, y, zeta0(y) + u)} in the form c + M r, with zeta0(y) = zeta0(ym) + zeta0'(ym) dy + (at most)
      // zeta0'' dy^2/2.
      IVector c(3), r(3);
      c[0] = 0;
      c[1] = I(middle);
      c[2] = zm.v;
      IMatrix M = IMatrix::Identity(3);
      M[2][1] = zm.d1;
      r[0] = 0;
      r[1] = dy;
      r[2] = du + I(0, 1) * zc.d2 * power(dy, 2) / 2.0;
      C2Rect2Set set(c, M, r);
      IMatrix flowD(3, 3), D(3, 3);
      IHessian flowH(3, 3), H(3, 3);
      I time;
      IVector q = map(set, flowD, flowH, time);
      map.computeDP(q, flowD, flowH, D, H, time);

      // image of the center of the cell, for the mean value form of the image
      C0Rect2Set center(c);
      IOdeSolver pointSolver(field, 20);
      IPoincareMap pointMap(pointSolver, section, poincare::MinusPlus);
      IVector q0 = pointMap(center);

      // derivatives of the return map (Y,Z) in the coordinates (y,z). CAPD stores the Taylor coefficients of order 2.
      I Yy = D[1][1], Yz = D[1][2], Zy = D[2][1], Zz = D[2][2];
      I Yyy = 2.0 * H(1, 1, 1), Yyz = H(1, 1, 2), Yzz = 2.0 * H(1, 2, 2);
      I Zyy = 2.0 * H(2, 1, 1), Zyz = H(2, 1, 2), Zzz = 2.0 * H(2, 2, 2);

      // change of coordinates in the domain: z = zeta0(y) + u
      I a = Yy + Yz * zc.d1, b = Yz;
      I Za = Zy + Zz * zc.d1, Zb = Zz;
      I a_y = Yyy + 2.0 * zc.d1 * Yyz + zc.d1 * zc.d1 * Yzz + zc.d2 * Yz, a_u = Yyz + zc.d1 * Yzz, b_u = Yzz;
      I Za_y = Zyy + 2.0 * zc.d1 * Zyz + zc.d1 * zc.d1 * Zzz + zc.d2 * Zz, Za_u = Zyz + zc.d1 * Zzz, Zb_u = Zzz;
      I Y = meet(q[1], q0[1] + a * dy + b * du);

      // change of coordinates in the image: U = Z - zeta0(Y)
      Zeta zi = zetaOnInterval(Y);
      I alpha = Za - zi.d1 * a, beta = Zb - zi.d1 * b;
      I alpha_y = Za_y - zi.d1 * a_y - zi.d2 * a * a;
      I alpha_u = Za_u - zi.d1 * a_u - zi.d2 * a * b;
      I beta_u = Zb_u - zi.d1 * b_u - zi.d2 * b * b;
      // U by the mean value form
      I U0 = q0[2] - zetaOnInterval(q0[1]).v;
      I U = U0 + alpha * dy + beta * du;

      printf("%d %.17g", i, left);
      for (const I& v : {Y, U, a, b, alpha, beta, a_y, a_u, b_u, alpha_y, alpha_u, beta_u, time}) print(v);
      printf("\n");
    } catch (std::exception& e) {
      printf("%d FAIL %s\n", i, e.what());
    }
    fflush(stdout);
  }
}
