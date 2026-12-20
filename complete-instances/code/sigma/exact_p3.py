"""Exact (symbolic) checks of the closed forms for p = 2 and p = 3 (sympy).

p=2: minimiser of (1+x) x^{-1/3} is x = 1/2, theta_2 = 3 * 2^{-2/3}, log_2 theta_2 = log_2 3 - 2/3.
p=3: minimiser of (1+x+x^2) x^{-2/3} is the root x_3 = (sqrt33 - 1)/8 of 4x^2 + x - 2,
     and theta_3^3 = (1+x+x^2)^3 / x^2 = (27/512)(207 + 33 sqrt33).
Also: the large-p constant c = min_t (1-e^{-t}) e^{t/3} / t equals exp(-I(1/3)), I the Cramer rate
function of the uniform law on [0,1] (checked numerically by a Legendre transform).
"""
import sympy as sp
import mpmath as mp

x = sp.symbols('x', positive=True)
# p = 2
f2 = (1 + x) * x ** sp.Rational(-1, 3)
crit2 = sp.solve(sp.diff(sp.log(f2), x), x)
print('p=2 critical points:', crit2, ' theta_2 =', sp.nsimplify(f2.subs(x, sp.Rational(1, 2))),
      ' equals 3*2^(-2/3):', sp.simplify(f2.subs(x, sp.Rational(1, 2)) - 3 * 2 ** sp.Rational(-2, 3)) == 0)
# p = 3
num = sp.numer(sp.together(sp.diff(sp.log((1 + x + x ** 2) * x ** sp.Rational(-2, 3)), x)))
print('p=3 critical-point numerator:', sp.factor(num))
x3 = (sp.sqrt(33) - 1) / 8
print('x3 root of 4x^2+x-2:', sp.simplify(4 * x3 ** 2 + x3 - 2) == 0)
theta3_cubed = sp.simplify(sp.expand((1 + x3 + x3 ** 2) ** 3 / x3 ** 2))
target = sp.Rational(27, 512) * (207 + 33 * sp.sqrt(33))
print('theta_3^3 =', sp.radsimp(theta3_cubed), ' equals (27/512)(207+33sqrt33):',
      sp.simplify(sp.radsimp(theta3_cubed) - target) == 0)
mp.mp.dps = 40
print('theta_3 =', mp.nstr(mp.cbrt(mp.mpf(27) / 512 * (207 + 33 * mp.sqrt(33))), 30))
# c = exp(-I(1/3)), I(a) = sup_l (l a - log((e^l - 1)/l))
I = lambda a: mp.findroot(lambda l: a - (mp.e ** l / (mp.e ** l - 1) - 1 / l), -2)
lam = I(mp.mpf(1) / 3)
rate = lam / 3 - mp.log((mp.e ** lam - 1) / lam)
print('lambda* =', mp.nstr(lam, 20), ' I(1/3) =', mp.nstr(rate, 25), ' exp(-I(1/3)) =', mp.nstr(mp.e ** (-rate), 25),
      ' e^{-1/6} =', mp.nstr(mp.e ** (-mp.mpf(1) / 6), 12))
