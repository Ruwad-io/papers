"""Multipliers of the fixed point p of f(x,y) = (1 - a x^2 + y, 0.3 x) for all a with |a - 1.4| <= 10^-100.

For the second iterate the multipliers are lambda = ls^2 in (0,1) and sigma = lu^2 > 1. A relation lambda^l sigma^m = 1 with
integers l, m >= 1 means rho = m/l, where rho = log(1/lambda)/log(sigma). The program encloses rho in ball arithmetic
(python-flint) and proves that rho differs from every fraction m/l with l + m <= N.
"""
from fractions import Fraction
from flint import arb, ctx

ctx.prec = 600
N = 10**6

a = arb(7) / 5 + arb(0, arb(10) ** (-100))
b = arb(3) / 10
x = (-(1 - b) + ((1 - b) ** 2 + 4 * a).sqrt()) / (2 * a)
r = ((a * x) ** 2 + b).sqrt()
lu, ls = -a * x - r, -a * x + r
assert lu < -1 and ls > 0 and ls < 1
rho = -ls.log() / (-lu).log()
print("lu  =", lu.str(30))
print("ls  =", ls.str(30))
print("rho =", rho.str(30))

# Continued fraction of rho. If rho = m/l, the expansion ends and m/l is one of the convergents, whose numerators and
# denominators increase. So it is enough to check that rho differs from each convergent until numerator + denominator > N.
# Each partial quotient must be determined by the ball (otherwise unique_fmpz returns None).
t, h0, h1, k0, k1, n = rho, 1, 0, 0, 1, 0
while h0 + k0 <= N or n < 3:
    q = t.floor().unique_fmpz()
    assert q is not None
    q = int(q)
    h0, h1 = q * h0 + h1, h0
    k0, k1 = q * k0 + k1, k0
    assert not (rho - arb(h0) / k0).contains(0)
    t = 1 / (t - q)
    n += 1
print("no relation with l + m <=", N, ": proved with", n, "convergents, last", Fraction(h0, k0))

# Direct check for the range needed, without continued fractions.
for l in range(1, 1000):
    for m in range(1, 1000 - l + 1):
        if (rho * l - m).contains(0):
            raise SystemExit("relation not excluded: %d %d" % (l, m))
print("direct check for l + m <= 1000: True")
