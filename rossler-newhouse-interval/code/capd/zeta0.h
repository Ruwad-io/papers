// The function zeta0 of the article: a polynomial of degree 14 on [LOW, HIGH], given by its Chebyshev coefficients. The
// coordinates on the section {x = 0} are (y,u) with u = z - zeta0(y). Any choice of the coefficients is allowed; the
// binary64 numbers below are exact by definition. The same numbers are in orbits/src/zeta.rs and in checks/rossler.py.
#pragma once
#include <algorithm>
#include <stdexcept>
#include "capd/capdlib.h"

typedef capd::interval I;

static const double LOW = -10.62, HIGH = -3.05;
static const int TERMS = 15;
static const double GAMMA[TERMS] = {
    3.0465879470217755e-2, 1.9488130321445487e-3, 1.3789397461584952e-4, 1.2936851193427223e-5,  1.4140149023753197e-6,
    1.7186378774825996e-7, 2.3780131218323226e-8, 4.471751629724745e-9,  1.5089839376153912e-9,  7.938629412251892e-10,
    4.955031588055143e-10, 3.050439174446622e-10, 1.937316501056424e-10, 1.0645374672511076e-10, 5.977004329583705e-11};

// The tube T = {Y0 <= y <= -3.08, |u| <= ETA} is covered by 15360 cells of width WIDTH. The numbers Y0 + i WIDTH are
// binary64 numbers (no rounding), because WIDTH is a power of 2, so two neighbours have a common end.
static const double Y0 = -10.58, WIDTH = 1.0 / 2048, ETA = 1e-7;

// zeta0 and its first three derivatives.
struct Zeta {
  I v, d1, d2, d3;
};

// Interval evaluation of the recursion of the Chebyshev polynomials T_k and of their derivatives.
inline Zeta zetaDirect(const I& y) {
  I w = I(HIGH) - I(LOW);
  I t = (I(2) * y - I(LOW) - I(HIGH)) / w;
  I T[TERMS], D[TERMS], E[TERMS], F[TERMS];
  T[0] = 1;
  D[0] = E[0] = F[0] = 0;
  T[1] = t;
  D[1] = 1;
  E[1] = F[1] = 0;
  for (int k = 2; k < TERMS; k++) {
    T[k] = 2.0 * t * T[k - 1] - T[k - 2];
    D[k] = 2.0 * T[k - 1] + 2.0 * t * D[k - 1] - D[k - 2];
    E[k] = 4.0 * D[k - 1] + 2.0 * t * E[k - 1] - E[k - 2];
    F[k] = 6.0 * E[k - 1] + 2.0 * t * F[k - 1] - F[k - 2];
  }
  Zeta r;
  r.v = r.d1 = r.d2 = r.d3 = I(0);
  for (int k = 0; k < TERMS; k++) {
    r.v += I(GAMMA[k]) * T[k];
    r.d1 += I(GAMMA[k]) * D[k];
    r.d2 += I(GAMMA[k]) * E[k];
    r.d3 += I(GAMMA[k]) * F[k];
  }
  I s = I(2) / w;
  r.d1 *= s;
  r.d2 *= s * s;
  r.d3 *= s * s * s;
  return r;
}

// Intersection of two enclosures of the same number.
inline I meet(const I& a, const I& b) {
  double l = std::max<double>(a.leftBound(), b.leftBound());
  double r = std::min<double>(a.rightBound(), b.rightBound());
  if (!(l <= r)) throw std::runtime_error("empty intersection");
  return I(l, r);
}

// 17 significant digits determine a binary64 number. The programs that read the numbers still add one unit in the last
// place.
inline void print(const I& v) { printf(" %.17g %.17g", v.leftBound(), v.rightBound()); }
