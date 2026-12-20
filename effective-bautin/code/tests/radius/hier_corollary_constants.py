"""Exact rational arithmetic for the numerical consequences quoted in rad:cor-unique (sections/radius.tex)
and for the comparison factors of Theorem B (sections/lienard.tex).  Standard library only."""
from fractions import Fraction as Fr
import math

G2MAX, G3MAX = Fr(10), Fr(5, 2)          # |g2| <= 1*(1/2)*5*4, |g3| <= 1*(1/2)*5*1 on the box (g1 = bc, |g1| <= 1)

# --- radius 1/120 (thm:hier-radius), R = 1/52
R = Fr(1, 52)
lam_none = R**2 * (Fr(3, 4) * 1 + Fr(1, 4) * R**2 * G2MAX + Fr(1, 2) * R**4 * G3MAX)
print("1/120: sup over the box of R^2(3/4|g1| + 1/4 R^2|g2| + 1/2 R^4|g3|) =", float(lam_none))
assert lam_none < Fr(278, 10**6)
print("   => |lambda| >= 2.78e-4 : no limit cycle meets |z| <= 1/120            OK")
bc_one = R**2 * (Fr(1, 4) * G2MAX + Fr(9, 20) * R**2 * G3MAX)
print("1/120: sup over the box of R^2(1/4|g2| + 9/20 R^2|g3|) =", float(bc_one))
assert bc_one < Fr(1, 1000)
print("   => |bc| >= 1e-3 : at most one limit cycle, simple, meets |z| <= 1/120  OK")

# --- radius 1/360 (thm:hier), R = 1/110
R = Fr(1, 110)
bc_one_360 = R**2 / 2 * (G2MAX + R**2 * G3MAX)
print("1/360: sup over the box of (R^2/2)(|g2| + R^2|g3|) =", float(bc_one_360))
assert bc_one_360 < Fr(414, 10**6)
print("   => |bc| >= 4.14e-4 : at most one limit cycle, simple, meets |z| <= 1/360  OK")
lam_none_360 = R**2 / 5 * (1 + R**2 * G2MAX + R**4 * G3MAX)
print("1/360: sup over the box of (R^2/5)(|g1| + R^2|g2| + R^4|g3|) =", float(lam_none_360))
assert lam_none_360 < Fr(166, 10**7)
print("   => |lambda| >= 1.66e-5 : no limit cycle meets |z| <= 1/360             OK")

# --- comparison of the constants of thm:hier-radius with those of thm:hier, in absolute terms
print("coefficient of |g1| in the bound of |lambda|, one cycle: 1/120 ->", float(Fr(3, 4) / 52**2), "; 1/360 ->", float(Fr(1, 5) / 110**2))

# --- Lienard: ratio rho_N / rho_N^gen for N = 1..6  (rho_N^gen = 4^-N / (2^16 N^2 sqrt(N+1)))
rho = {1: 35, 2: 52, 3: 104, 4: 210, 5: 570, 6: 4000}
for N, inv in rho.items():
    # lower and upper rational bounds of sqrt(N+1)
    s_lo = Fr(math.isqrt((N + 1) * 10**20), 10**10); s_hi = s_lo + Fr(1, 10**10)
    lo = Fr(1, inv) * 4**N * 2**16 * N**2 * s_lo
    hi = Fr(1, inv) * 4**N * 2**16 * N**2 * s_hi
    print(f"N={N}: rho_N = 1/{inv},  rho_N / rho_N^gen in [{float(lo):.4g}, {float(hi):.4g}]")
    assert 10**4 < lo and hi < 10**7
print("all ratios between 1e4 and 1e7   OK")

# --- first-order model quoted in rad:hier-compare: |lambda| ~ |g1| r^2 and |g1| ~ (2/3)|g2| r^2 at r = 1/120,
#     expressed in units of R_*^2 = 1/52^2
r2 = Fr(1, 120**2); Rs2 = Fr(1, 52**2)
m1 = r2 / Rs2; m2 = Fr(2, 3) * r2 / Rs2
print("model at r = 1/120: |lambda| ~ %.4f R^2|g1| ;  |g1| ~ %.4f R^2|g2| (double cycle)" % (float(m1), float(m2)))
print("   ratios to the constants 3/4 and 1/4 of thm:hier-radius: %.3f and %.3f" % (float(Fr(3, 4) / m1), float(Fr(1, 4) / m2)))
assert Fr(3, 4) / m1 < 4 and Fr(1, 4) / m2 < 2
