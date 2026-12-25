"""Hierarchy at the radius 1/120 (new theorem thm:hier-radius of sections/radius.tex).

Runs the unchanged certificate cert.py (R_* = 1/52, s_* = 1/120, N_* = 30, k_* = 8, n = 512) and, from
its certified balls  e0, e1, e2, e3  (rad:E),  sigma0 = varsigma  and  p = p~  (rad:pass, pass 2),
derives in ball arithmetic the constants of the statement

  (1) one limit cycle meets |z| <= 1/120  ==>
        |lambda| <= R^2 ( c11 |g1| + c12 R^2 |g2| + c13 R^4 |g3| )
  (2) total multiplicity >= 2 in |z| <= 1/120  ==>
        |g1|     <= R^2 ( c22 |g2| + c23 R^2 |g3| )
        |lambda| <= R^4 ( l22 |g2| + l23 R^2 |g3| )

with R = R_* = 1/52.  Proof (same as thm:hier, with e0 > 1 allowed):
  one pair:  D~ = Q_1 G,  A0 <= p ||G|| <= tau1 ||D_hi|| <= tau1 ( sum_{i>=1} (1+e_i) A_i + e0 A0 ),
             tau1 = p/(1-delta1),  delta1 = varsigma + p,  need e0 tau1 < 1.
  two pairs: D~ = Q_2 G,  lo/hi relative to degree 4,  delta2 = (1+varsigma+p)^2 - 1 < 1,
             A0 + A1 <= sum_i e_i A_i + delta2 (A2 + A3)                                   (*)
             A0 <= t ( e1 A1 + (1+e2) A2 + (1+e3) A3 ),  t = tau2/(1 - e0 tau2), tau2 = p^2/(1-delta2)
             (*) gives (1-e1) A1 <= (e0-1)_+ A0 + (e2+delta2) A2 + (e3+delta2) A3; insert the bound of A0.
  A_i = |alpha_i| |g_i| R^{2i},  |alpha| = (2, 2, 2/3, 5/4).
"""
import sys
import cert
from cert import arb, ALPHA

out, ok = cert.run(52, 120, 30, 8, 512)
for name, c in cert.CHECKS:
    print(("   ok   " if c else "   FAIL ") + name)
print("cert.py:", "ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
assert ok

e = {i: out[f"e{i}"] for i in (0, 1, 2, 3)}
sig, p = out["sigma0"], out["p"]
CH = []


def chk(name, c):
    CH.append((name, bool(c)))
    print(("   ok   " if c else "   FAIL ") + name)


def up(x):
    return float(x.mid() + x.rad())


# the published upper bounds of the paper are consistent with the balls
chk("e1<=0.0502, e2<=0.0496, e3<=0.0339, e0<=1.929", e[1] < arb("0.0502") and e[2] < arb("0.0496") and e[3] < arb("0.0339") and e[0] < arb("1.929"))
chk("varsigma<=7.211e-4, p<=0.22799", sig < arb("7.211e-4") and p < arb("0.22799"))

# ---- one pair
d1 = sig + p
tau1 = p / (1 - d1)
chk("delta1 < 1", d1 < 1)
chk("e0 tau1 < 1", e[0] * tau1 < 1)
h1 = tau1 / (1 - e[0] * tau1)                     # A0 <= h1 sum_{i>=1} (1+e_i) A_i
c1 = {i: h1 * (1 + e[i]) * ALPHA[i] / 2 for i in (1, 2, 3)}      # |lambda| <= sum c1_i |g_i| R^{2i}
print("one unit : delta1=%.6g tau1=%.6g h1=%.6g" % (up(d1), up(tau1), up(h1)))
print("   |lambda| <= R^2 ( %.6g |g1| + %.6g R^2|g2| + %.6g R^4|g3| )" % tuple(up(c1[i]) for i in (1, 2, 3)))
chk("c11 <= 3/4, c12 <= 1/4, c13 <= 1/2", c1[1] < arb(3) / 4 and c1[2] < arb(1) / 4 and c1[3] < arb(1) / 2)

# ---- two pairs
d2 = (1 + sig + p) ** 2 - 1
chk("delta2 < 1", d2 < 1)
tau2 = p ** 2 / (1 - d2)
chk("e0 tau2 < 1", e[0] * tau2 < 1)
t = tau2 / (1 - e[0] * tau2)
e0m1 = e[0] - 1
chk("e0 > 1 (so (e0-1)_+ = e0-1 is used)", e0m1 > 0)
mu = e0m1 * t
den = 1 - e[1] - mu * e[1]
chk("1 - e1 - mu e1 > 0", den > 0)
hA2 = (e[2] + d2 + mu * (1 + e[2])) / den          # A1 <= hA2 A2 + hA3 A3
hA3 = (e[3] + d2 + mu * (1 + e[3])) / den
c22 = hA2 * ALPHA[2] / ALPHA[1]
c23 = hA3 * ALPHA[3] / ALPHA[1]
l22 = t * (e[1] * hA2 + 1 + e[2]) * ALPHA[2] / 2
l23 = t * (e[1] * hA3 + 1 + e[3]) * ALPHA[3] / 2
print("two units: delta2=%.6g tau2=%.6g t=%.6g mu=%.6g hA2=%.6g hA3=%.6g" % tuple(up(x) for x in (d2, tau2, t, mu, hA2, hA3)))
print("   |g1|     <= R^2 ( %.6g |g2| + %.6g R^2|g3| )" % (up(c22), up(c23)))
print("   |lambda| <= R^4 ( %.6g |g2| + %.6g R^2|g3| )" % (up(l22), up(l23)))
chk("c22 <= 1/4, c23 <= 9/20", c22 < arb(1) / 4 and c23 < arb(9) / 20)
chk("l22 <= 1/20, l23 <= 1/11", l22 < arb(1) / 20 and l23 < arb(1) / 11)
allok = ok and all(c for _, c in CH)
print("HIERARCHY AT 1/120:", "ALL CHECKS PASSED" if allok else "SOME CHECK FAILED")
sys.exit(0 if allok else 1)
