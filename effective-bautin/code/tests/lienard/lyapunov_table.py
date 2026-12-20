"""Prints the exact Taylor coefficients of d(r) = sum_n d_n r^n (grade <= 7) with a_1 = 0, and the
linear-in-a_1 coefficients, from the exact series (out/true_9_9.pkl).  pi^p written explicitly."""
import pickle, sympy as sp
T = pickle.load(open(__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/out/true_9_9.pkl', 'rb'))
a = sp.symbols('a1:10'); r = sp.Symbol('r'); pi = sp.pi
by_n = {}
for (al, n), v in T.items():
    if n > 7: continue
    c = sum(sp.Rational(cc.numerator, cc.denominator) * pi**p for p, cc in v.items())
    mon = sp.Mul(*[a[i]**e for i, e in enumerate(al)])
    by_n[n] = by_n.get(n, 0) + c * mon
for n in sorted(by_n):
    e = sp.expand(by_n[n])
    e0 = sp.expand(e.subs(a[0], 0))
    print(f"d_{n} (a1=0) =", sp.factor_terms(e0) if e0 != 0 else 0)
    e1 = sp.expand(sp.diff(e, a[0]).subs(a[0], 0))
    if n <= 5: print(f"   d/da1 d_{n} at a1=0 :", e1)
print("phi_j(0) = -2 pi C(2j+2,j+1)/4^(j+1):", [sp.nsimplify(-2*pi*sp.binomial(2*j+2, j+1)/4**(j+1)) for j in range(4)])
