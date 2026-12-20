"""Theorem B (log-free): J <= min_h 1 + floor(nP/(h+1)) + sum_D min(B(D),2M)/(D(D+1)),  M=(2h-1)nP,
B(D) = min(m/beta(D), nP*D/3).  Evaluate the ratio J/sqrt(nP*m) and crossovers with m = proven upper bounds."""
import math
from bounds import beta, thmB_J, kleinberg_tc2, theta

print("ratio J/sqrt(nP m) as a function of r = nP/m (nP = 1e30 fixed):")
for r in [1e1,1e2,1e3,1e4,1e6,1e8]:
    nP = 1e30; m = nP/r
    J,h = thmB_J(nP, m)
    print(f"  r={r:.0e}: J/sqrt(nP m) = {J/math.sqrt(nP*m):.3f}  (h={h}, h/sqrt(r)={h/math.sqrt(r):.3f})")

def first_k(p, cond, kmax=3000):
    for k in range(2, kmax):
        N = p**k; nP = N-1 if p==2 else N
        if p == 2: m = float(kleinberg_tc2(k))
        else: m = 3*theta(p)**k
        m = min(m, float(nP))
        if nP > 1e300: return None
        J,h = thmB_J(float(nP), m)
        if cond(p, k, nP, J): return k, J/nP
    return None

print("crossovers of Theorem B with m_p(k) replaced by its proven upper bound")
print(" (p=2: Kleinberg 6 C(k,floor(k/3)); p odd: 3 theta_p^k):")
for p in [2,3,5,7]:
    triv = first_k(p, lambda p,k,nP,J: J+3 < nP)
    print(f"  p={p}: J+3 < |P| (trivial width) from k = {triv}")
base2 = first_k(2, lambda p,k,nP,J: J < (nP-1)/2)
print(f"  p=2: J < (n-1)/2 (baseline tree) from k = {base2}")
