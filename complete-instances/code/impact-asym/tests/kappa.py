"""kappa = sup_{D>=1} 1/(beta(D) D^{3/2}).  Exact (floating) values for D <= 10^5, and for D > 100 the
explicit choice q = (D-1)^{-3/2}/sqrt(3) gives beta(D) >= (D-1)^{-3/2}(2/3 - (sqrt3/2)(D-1)^{-1/2})/sqrt3."""
import math
from bounds import beta
best = (0, None)
for D in range(1, 100001):
    v = 1/(beta(D)*D**1.5)
    if v > best[0]: best = (v, D)
print("max_{D<=1e5} 1/(beta(D) D^1.5) = %.5f at D = %d" % best)
# tail D > 100 analytic bound
worst = 0
for D in [101, 1000, 10**4, 10**6, 10**9]:
    d = D-1
    lb = (2/3 - (math.sqrt(3)/2)/math.sqrt(d))/math.sqrt(3) * d**-1.5
    worst = max(worst, 1/(lb*D**1.5))
    print("D=%d analytic 1/(beta D^1.5) <= %.4f" % (D, 1/(lb*D**1.5)))
# analytic tail bound is decreasing in D for D >= 101 since (d/D)^1.5 <= 1 and 2/3 - 0.866/sqrt(d) increasing:
d = 100
print("uniform tail bound for D>=101: 1/[(2/3 - 0.866/sqrt(100))/sqrt3] = %.4f" % (1/((2/3 - (math.sqrt(3)/2)/10)/math.sqrt(3))))
print("so kappa <= max(%.4f, 2.99) ; 4 sqrt(2 kappa) = %.3f" % (best[0], 4*math.sqrt(2*max(best[0],2.99))))

# ---- rigorous check of kappa <= 3.34 for D <= 100 with exact rationals
from fractions import Fraction as Fr
ok = True
for D in range(2, 101):
    d = D-1; a = 1.5*d; bb = d**3
    qf = (-2*a + math.sqrt(4*a*a + 12*bb))/(6*bb)
    q = Fr(qf).limit_denominator(10**9)
    v = q - Fr(3,2)*d*q*q - d**3*q**3
    # need beta(D) >= v >= 1/(3.34 D^{3/2}) <=> (3.34 v)^2 D^3 >= 1
    if not (v > 0 and (Fr(334,100)*v)**2 * D**3 >= 1): ok = False; print("FAIL at", D)
print("exact check: beta(D) >= 1/(3.34 D^1.5) for 2<=D<=100 (rational witnesses q):", ok)
print("D=1: beta=1 >= 1/3.34 trivially; D>100: analytic bound 2.99 (above).")
