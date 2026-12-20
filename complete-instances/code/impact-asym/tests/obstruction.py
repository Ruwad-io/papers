"""Quantification of why the asymptotic statements are invisible at accessible sizes (exact arithmetic in logs)."""
import math
from bounds import theta, kleinberg_tc2
b = math.log2(3) - 2/3
sig = {2: b, 3: math.log(theta(3), 3), 5: math.log(theta(5), 5), 7: math.log(theta(7), 7)}
print("sigma_p (p=3: the upper bound log_3 theta_3):", {p: round(s, 5) for p, s in sig.items()})
print("\n(a) gap factor N^{1-sigma_p} at N = 1e6, 1e9, 1e12:")
for p, s in sig.items():
    print(f"  p={p}: " + ", ".join(f"{10**(e*(1-s)):.2f}" for e in (6, 9, 12)))

print("\n(b) Paper's J = 5708 C tau^3 N^sigma ln N (Thm 2 proof), p=2: first k with J+3 < n, for several C:")
def first_k(C, p=2, s=b, extra=1.0):
    for k in range(2, 5000):
        N = p**k; tau = math.comb(int(math.floor(k*math.log2(p))) + 2, 3)
        logJ = math.log2(5708*C*extra) + 3*math.log2(tau) + s*k*math.log2(p) + math.log2(k*math.log(p))
        if logJ < math.log2(N - 1) - 1e-9: return k
for C in [3*(750*2)**((2-b)/3), 1.0, 1/5708]:
    print(f"  C={C:.4g}: k >= {first_k(C)}")
print("  (C = 3(750p)^{(2-sigma)/3} = 41.9 is the exact counting-lemma constant; C=1/5708 removes all numerical constants and keeps only tau^3 ln N)")
for C in [1/5708]:
    for p in [3,5,7]:
        print(f"  p={p}, all constants removed (tau^3 N^sigma ln N < N): k >= {first_k(C, p, sig[p])}")

print("\n(c) Smallest k at which the embedding of main.tex can host an UNSATISFIABLE 3-CNF")
print("    (needs M_p(k-delta_p) >= 3*8 = 24, as every unsatisfiable strict 3-CNF has >= 8 clauses and each clause is listed 3 times):")
for d in range(1, 12):
    if kleinberg_tc2(d) >= 24:
        print(f"  p=2: Kleinberg 6C(d,floor(d/3)) >= 24 first at d={d}  -> k >= {d+6}, n >= {2**(d+6)-1}; "
              f"explicit diagonal family 2^(d/2) >= 24 needs d >= 10 -> k = 16, n = {2**16-1}, lines = {(2**16-1)*(2**16-2)//6}")
        break
r3 = {1:2,2:4,3:9,4:20,5:45,6:112}
for d in range(1, 7):
    if r3[d]//2 >= 24:
        c = 5; delta = c+2
        print(f"  p=3: m_3(d) <= r_3(d)/2 >= 24 first possible at d={d} -> k >= {d+delta}, N >= {3**(d+delta)}, lines ~ {3**(d+delta)*(3**(d+delta)-1)//6:.3e}")
        break
