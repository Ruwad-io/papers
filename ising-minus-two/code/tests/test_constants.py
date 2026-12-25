"""Constants of the paper.
  lambda* = rho^{1/2} + rho^{-1/2}, rho^3 = rho + 1             (Jiang-Polyanskii / Hoffman)
  T_*  : root of T + 2 - r(T) - 6/(T+1) - 3/T, r(T) = (T - sqrt(T^2-4))/2      (K5+satellite, rays)
  T_oo : root of T + 2 - g(T) - 6/(T+1) - 3/T, g = Green function of the K6 ladder on the
         uniform direction, g = 1/(T+2 - 9/(T+2-g))                                   (limit k -> oo)
Minimal polynomials, rational bracketing, and the trees T(1,2,m) (E_m) whose least eigenvalue
decreases to -lambda*."""
from fractions import Fraction
import sympy as sp
import numpy as np
import networkx as nx

T = sp.symbols('T', positive=True)


def bracket(expr_sign, lo, hi):
    assert expr_sign(lo) < 0 < expr_sign(hi)


def main():
    rho = sp.nsolve(sp.Symbol('x')**3 - sp.Symbol('x') - 1, 1.3)
    lam_star = sp.sqrt(rho) + 1 / sp.sqrt(rho)
    print("lambda* =", sp.N(lam_star, 15))
    # T_*: F(T) = a - r with a = T+2-6/(T+1)-3/T; sign(F) = sign(T a - a^2 - 1) when 0<a<1
    a = lambda t: t + 2 - Fraction(6) / (t + 1) - Fraction(3) / t
    sgn = lambda t: t * a(t) - a(t)**2 - 1
    lo, hi = Fraction(209823273, 10**8), Fraction(209823274, 10**8)
    for t in (lo, hi):
        assert 0 < a(t) < 1
    bracket(sgn, lo, hi)
    num = sp.together(T * (T + 2 - 6 / (T + 1) - 3 / T) - (T + 2 - 6 / (T + 1) - 3 / T)**2 - 1)
    pstar = sp.factor(sp.numer(num))
    print("T_* in (2.09823273, 2.09823274); numerator polynomial:", pstar)
    # T_oo: g solves (T+2) g^2 - (T^2+4T-4) g + (T+2) = 0 (smaller root); F = a - g
    g = sp.symbols('g')
    quad = sp.expand((T + 2 - g) * g * (T + 2) - 9 * g - (T + 2 - g))  # g(T+2-9/(T+2-g)) = 1
    aT = T + 2 - 6 / (T + 1) - 3 / T
    res = sp.factor(sp.numer(sp.together(quad.subs(g, aT))))
    print("T_oo is a root of:", res)
    froot = sp.nsolve(quad.subs(g, aT), T, 2.085)
    print("T_oo =", sp.N(froot, 15))
    # check it is the right root: g(T_oo) equals a(T_oo) and lies in (0,1), smaller root of quad
    gsol = sorted(sp.solve(quad.subs(T, froot), g), key=lambda z: float(z))
    assert abs(float(gsol[0]) - float(aT.subs(T, froot))) < 1e-12
    # rational bracketing for T_oo: sign of a(T) - g_small(T)
    def F(t):
        t = sp.Rational(t)
        A_ = t + 2
        disc = (t**2 + 4 * t - 4)**2 - 4 * A_**2
        gs = ((t**2 + 4 * t - 4) - sp.sqrt(disc)) / (2 * A_)
        return sp.N(aT.subs(T, t) - gs, 30)
    assert F(Fraction(20851684, 10**7)) < 0 < F(Fraction(20851685, 10**7))
    print("T_oo in (2.0851684, 2.0851685)")
    # E_m trees: least eigenvalue -> -lambda*
    prev = None
    for m in (6, 7, 8, 9, 10, 15, 30, 60):
        G = nx.Graph()
        # T(1,2,m-4): branch vertex 0 with arms of 1, 2 and m-4 vertices: E_m Dynkin diagram
        G.add_edge(0, 'a1')
        G.add_edge(0, 'b1'); G.add_edge('b1', 'b2')
        prevv = 0
        for t in range(m - 4):
            G.add_edge(prevv, ('c', t)); prevv = ('c', t)
        lam = np.linalg.eigvalsh(nx.to_numpy_array(G))[0]
        print(f"  E_{m}: lambda_min = {lam:.10f}")
        if prev is not None:
            assert lam <= prev + 1e-12
        prev = lam
    assert -float(lam_star) < prev < -2
    print("PASS")


if __name__ == '__main__':
    main()
