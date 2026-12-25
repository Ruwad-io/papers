// Independent check (CAPD 6, C0 Lohner sets) of the covering relations of the
// Yang-Mills paper, for H = (p1^2+p2^2)/2 + q1^2 q2^2 / 2 at H = 1/2.
// Section {q1 = q2}, oriented by q1 - q2 increasing (p1 > p2).
// Chart (x,P) -> (x, x, P+pi, P-pi), pi = sqrt(1/2 - P^2 - x^4/2); inverse x = q1, P = (p1+p2)/2.
// Boxes N_v = c_v + M_v [-1,1]^2 with exact dyadic data read from stdin.
//
// This program shares no code with dynacert. It uses only CAPD (public, GPL)
// for the validated integration and the rigorous first-return computation.
//
// stdin : line 1 : "nbox"; then nbox lines "c1 c2 m11 m12 m21 m22" (rationals num/den, dyadic)
//         then "nedge" and nedge lines "v w"
// argv  : source box id, initial grid n, max bisection depth, Taylor order
// output: per cell statistics, per edge margins, and the sup of the return time on the box.
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <cmath>
#include <cstdlib>
#include <stdexcept>
#include "capd/capdlib.h"
using namespace capd;
using namespace std;

static double parse_dyadic(const string& s) {
  size_t k = s.find('/');
  long long n = stoll(s.substr(0, k));
  if (llabs(n) >= (1LL << 53)) throw runtime_error("numerator too large: " + s);
  double d = 1.0;
  if (k != string::npos) {
    d = strtod(s.substr(k + 1).c_str(), nullptr);
    int e; double m = frexp(d, &e);
    if (m != 0.5) throw runtime_error("denominator not a power of two: " + s);
  }
  double v = (double)n / d;               // exact: power-of-two scaling, no underflow here
  if (v * d != (double)n) throw runtime_error("inexact conversion: " + s);
  return v;
}

struct Box { double c[2]; double m[2][2]; IMatrix Minv; };

static IMap* vf; static IMap* lift; static IOdeSolver* solver;
static vector<Box> B;

// Validated image of the cell Z = [a1,b1]x[a2,b2] (Q-coordinates of box v) under the first oriented return.
// Returns the image in ambient chart coordinates (x,P) and the return time enclosure.
static bool image(int v, double a1, double b1, double a2, double b2, IVector& xP, interval& T, string& why) {
  const Box& bx = B[v];
  double m1 = 0.5 * (a1 + b1), m2 = 0.5 * (a2 + b2), h1 = 0.5 * (b1 - a1), h2 = 0.5 * (b2 - a2);
  if (m1 - h1 != a1 || m1 + h1 != b1 || m2 - h2 != a2 || m2 + h2 != b2) { why = "non-dyadic cell"; return false; }
  IMatrix M(2, 2); for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) M[i][j] = interval(bx.m[i][j]);
  IVector c(2); c[0] = bx.c[0]; c[1] = bx.c[1];
  IVector z0(2); z0[0] = interval(m1); z0[1] = interval(m2);
  IVector Z(2); Z[0] = interval(a1, b1); Z[1] = interval(a2, b2);
  IVector s0 = c + M * z0, S = c + M * Z;
  IVector p0 = (*lift)(s0);
  IMatrix DL = (*lift)[S];                         // 4x2 enclosure of the lift derivative over S
  IMatrix H(2, 2); H[0][0] = interval(h1); H[1][1] = interval(h2);
  IMatrix A = DL * M * H;                          // lift(c+M zeta) in p0 + A u, u in [-1,1]^2
  IMatrix C(4, 4); IVector r0(4), r(4), x0(4);
  IVector U(2); U[0] = interval(-1., 1.); U[1] = interval(-1., 1.);
  for (int i = 0; i < 4; ++i) {
    for (int j = 0; j < 2; ++j) C[i][j] = interval(A[i][j].mid().leftBound());
    x0[i] = interval(p0[i].mid().leftBound());
  }
  r0[0] = U[0]; r0[1] = U[1]; r0[2] = 0.; r0[3] = 0.;
  for (int i = 0; i < 4; ++i) {
    r[i] = p0[i] - x0[i];
    for (int j = 0; j < 2; ++j) r[i] += (A[i][j] - C[i][j]) * U[j];
  }
  // the initial set lies in the section hyperplane q1 = q2 exactly (rows 0 and 1 of the lift coincide)
  C0HOTripletonSet set(x0, C, r0, r);
  IVector nrm(4); nrm[0] = 1.; nrm[1] = -1.;
  IVector org(4);
  IAffineSection sec(org, nrm);
  IPoincareMap pm(*solver, sec, poincare::MinusPlus);
  pm.setMaxReturnTime(40.);
  try {
    IVector y = pm(set, T);
    xP = IVector(2);
    xP[0] = y[0];
    xP[1] = (y[2] + y[3]) / interval(2.);
  } catch (exception& e) { why = string("capd: ") + e.what(); return false; }
  return true;
}

int main(int argc, char** argv) {
  cout.precision(17);
  int v = atoi(argv[1]), n0 = atoi(argv[2]), maxdepth = atoi(argv[3]), order = atoi(argv[4]);
  int nbox; cin >> nbox;
  B.resize(nbox);
  for (int k = 0; k < nbox; ++k) {
    string t[6]; for (int i = 0; i < 6; ++i) cin >> t[i];
    B[k].c[0] = parse_dyadic(t[0]); B[k].c[1] = parse_dyadic(t[1]);
    B[k].m[0][0] = parse_dyadic(t[2]); B[k].m[0][1] = parse_dyadic(t[3]);
    B[k].m[1][0] = parse_dyadic(t[4]); B[k].m[1][1] = parse_dyadic(t[5]);
    IMatrix M(2, 2); for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) M[i][j] = interval(B[k].m[i][j]);
    interval det = M[0][0] * M[1][1] - M[0][1] * M[1][0];
    if (det.contains(0.)) throw runtime_error("singular chart");
    IMatrix Mi(2, 2); Mi[0][0] = M[1][1] / det; Mi[0][1] = -M[0][1] / det; Mi[1][0] = -M[1][0] / det; Mi[1][1] = M[0][0] / det;
    B[k].Minv = Mi;
  }
  int ne; cin >> ne; vector<int> tgt;
  for (int k = 0; k < ne; ++k) { int a, b; cin >> a >> b; if (a == v) tgt.push_back(b); }

  IMap f("var:q1,q2,p1,p2;fun:p1,p2,-q1*q2^2,-q2*q1^2;");
  IMap L("var:x,P;fun:x,x,P+sqrt(1/2-P^2-x^4/2),P-sqrt(1/2-P^2-x^4/2);");
  vf = &f; lift = &L;
  IOdeSolver sol(f, order); solver = &sol;

  auto local = [&](int w, const IVector& xP) {
    IVector d(2); d[0] = xP[0] - interval(B[w].c[0]); d[1] = xP[1] - interval(B[w].c[1]);
    return IVector(B[w].Minv * d);
  };

  // sign sigma of each edge from the images of the two face midpoints
  vector<int> sigma(tgt.size(), 0);
  {
    IVector yl, yr; interval Tl, Tr; string why;
    if (!image(v, -1, -1, 0, 0, yl, Tl, why) || !image(v, 1, 1, 0, 0, yr, Tr, why)) { cout << "FAIL sign " << why << endl; return 1; }
    for (size_t e = 0; e < tgt.size(); ++e) {
      double fl = local(tgt[e], yl)[0].mid().leftBound(), fr = local(tgt[e], yr)[0].mid().leftBound();
      sigma[e] = (fr > fl) ? 1 : -1;
    }
  }

  double Tsup = 0.0, Tinf = 1e300;
  vector<double> faceMargin(tgt.size(), 1e300);
  vector<double> stripMargin(tgt.size(), 1e300);
  long cells = 0, fails = 0;
  bool ok = true;

  // strip test on cells; recursive bisection on failure
  struct Cell { double a1, b1, a2, b2; int depth; };
  vector<Cell> stack;
  for (int i = 0; i < n0; ++i) for (int j = 0; j < n0; ++j)
    stack.push_back({-1.0 + 2.0 * i / n0, -1.0 + 2.0 * (i + 1) / n0, -1.0 + 2.0 * j / n0, -1.0 + 2.0 * (j + 1) / n0, 0});
  while (!stack.empty()) {
    Cell z = stack.back(); stack.pop_back();
    IVector y; interval T; string why;
    bool good = image(v, z.a1, z.b1, z.a2, z.b2, y, T, why);
    vector<double> marg(tgt.size(), -1);
    if (good) {
      for (size_t e = 0; e < tgt.size(); ++e) {
        IVector g = local(tgt[e], y);
        double m = std::max(std::max(g[0].leftBound() - 1.0, -1.0 - g[0].rightBound()), 1.0 - std::max(fabs(g[1].leftBound()), fabs(g[1].rightBound())));
        marg[e] = m; if (!(m > 0)) good = false;
      }
    }
    if (good) {
      ++cells;
      Tsup = std::max(Tsup, T.rightBound()); Tinf = std::min(Tinf, T.leftBound());
      for (size_t e = 0; e < tgt.size(); ++e) stripMargin[e] = std::min(stripMargin[e], marg[e]);
    } else if (z.depth < maxdepth) {
      // anisotropic bisection: the expanding direction zeta_1 first, zeta_2 only for very thin cells
      double c1 = 0.5 * (z.a1 + z.b1), c2 = 0.5 * (z.a2 + z.b2);
      if (z.b1 - z.a1 > ldexp(1.0, -16) && (z.b1 - z.a1) * 64 > (z.b2 - z.a2)) {
        stack.push_back({z.a1, c1, z.a2, z.b2, z.depth + 1}); stack.push_back({c1, z.b1, z.a2, z.b2, z.depth + 1});
      } else {
        stack.push_back({z.a1, z.b1, z.a2, c2, z.depth + 1}); stack.push_back({z.a1, z.b1, c2, z.b2, z.depth + 1});
      }
    } else { if (good == false && why.empty() && getenv("YMDEBUG")) { IVector yy; interval TT; string w2; image(v, z.a1, z.b1, z.a2, z.b2, yy, TT, w2); for (size_t e = 0; e < tgt.size(); ++e) { IVector g = local(tgt[e], yy); cout << "  dbg edge " << tgt[e] << " g " << g << " T " << TT << endl; } }
      ok = false; ++fails; cout << "FAIL cell " << z.a1 << " " << z.b1 << " " << z.a2 << " " << z.b2 << " " << why << endl; }
  }
  // face test on segments {s} x [a2,b2]
  for (int s = -1; s <= 1; s += 2) {
    vector<Cell> fs;
    for (int j = 0; j < 4 * n0; ++j) fs.push_back({(double)s, (double)s, -1.0 + 2.0 * j / (4 * n0), -1.0 + 2.0 * (j + 1) / (4 * n0), 0});
    while (!fs.empty()) {
      Cell z = fs.back(); fs.pop_back();
      IVector y; interval T; string why;
      bool good = image(v, z.a1, z.b1, z.a2, z.b2, y, T, why);
      vector<double> marg(tgt.size(), -1);
      if (good) for (size_t e = 0; e < tgt.size(); ++e) {
        IVector g = local(tgt[e], y);
        interval q = interval(sigma[e] * s) * g[0] - interval(1.);
        marg[e] = q.leftBound(); if (!(marg[e] > 0)) good = false;
      }
      if (good) {
        Tsup = std::max(Tsup, T.rightBound()); Tinf = std::min(Tinf, T.leftBound());
        for (size_t e = 0; e < tgt.size(); ++e) faceMargin[e] = std::min(faceMargin[e], marg[e]);
      } else if (z.depth < maxdepth) {
        double c2 = 0.5 * (z.a2 + z.b2);
        fs.push_back({z.a1, z.b1, z.a2, c2, z.depth + 1}); fs.push_back({z.a1, z.b1, c2, z.b2, z.depth + 1});
      } else { ok = false; ++fails; cout << "FAIL face " << s << " " << z.a2 << " " << z.b2 << " " << why << endl; }
    }
  }
  for (size_t e = 0; e < tgt.size(); ++e)
    cout << "EDGE " << v << " " << tgt[e] << " sigma " << sigma[e] << " face_margin " << faceMargin[e]
         << " strip_margin " << stripMargin[e] << endl;
  cout << "BOX " << v << " cells " << cells << " fails " << fails << " T_inf " << Tinf << " T_sup " << Tsup
       << " order " << order << " grid " << n0 << " maxdepth " << maxdepth << endl;
  cout << (ok ? "VERDICT PROVED" : "VERDICT FAILED") << endl;
  return ok ? 0 : 2;
}
