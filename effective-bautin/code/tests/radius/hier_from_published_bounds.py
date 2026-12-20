"""thm:hier-radius from the PUBLISHED upper bounds of rad:E and rad:pass only (exact rationals, standard library).
Independent of cert_hier.py: it uses the rounded constants printed in the paper, not the balls."""
from fractions import Fraction as Fr
sig = Fr(7211, 10**7); p = Fr(22799, 10**5)
e0, e1, e2, e3 = Fr(1929, 1000), Fr(502, 10**4), Fr(496, 10**4), Fr(339, 10**4)
# one pair
d1 = sig + p; tau1 = p / (1 - d1)
assert d1 < 1 and e0 * tau1 < 1
h1 = tau1 / (1 - e0 * tau1)
c = [h1 * (1 + e) * a / 2 for e, a in ((e1, 2), (e2, Fr(2, 3)), (e3, Fr(5, 4)))]
print("one unit : |lambda| <= R^2 (%.5f |g1| + %.5f R^2|g2| + %.5f R^4|g3|)" % tuple(float(x) for x in c))
assert c[0] <= Fr(3, 4) and c[1] <= Fr(1, 4) and c[2] <= Fr(1, 2)
# two pairs
d2 = (1 + sig + p) ** 2 - 1; tau2 = p ** 2 / (1 - d2)
assert d2 < 1 and e0 * tau2 < 1
t = tau2 / (1 - e0 * tau2); w = (e0 - 1) * t; den = 1 - e1 - w * e1
assert den > 0
hA2 = (e2 + d2 + w * (1 + e2)) / den; hA3 = (e3 + d2 + w * (1 + e3)) / den
l2 = t * (e1 * hA2 + 1 + e2); l3 = t * (e1 * hA3 + 1 + e3)
print("two units: A1 <= %.5f A2 + %.5f A3 ;  A0 <= %.5f A2 + %.5f A3" % tuple(float(x) for x in (hA2, hA3, l2, l3)))
assert hA2 <= Fr(7306, 10**4) and hA3 <= Fr(7119, 10**4) and l2 <= Fr(1448, 10**4) and l3 <= Fr(1426, 10**4)
c22, c23, l22, l23 = hA2 / 3, hA3 * Fr(5, 8), l2 / 3, l3 * Fr(5, 8)
print("   |g1| <= R^2 (%.5f |g2| + %.5f R^2|g3|) ;  |lambda| <= R^4 (%.6f |g2| + %.6f R^2|g3|)" % tuple(float(x) for x in (c22, c23, l22, l23)))
assert c22 <= Fr(1, 4) and c23 <= Fr(9, 20) and l22 <= Fr(1, 20) and l23 <= Fr(1, 11)
print("ALL CHECKS PASSED")
