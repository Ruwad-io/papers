"""Corollary 1.2: alpha0 = H^{-1}(1/2) and a check that sum_{j<k} C(n,j) < F(n) for k = ceil(alpha0 n), n <= 2000,
and that the GHZ counting route (3^{n/4}) gives 0.0957 (their c*) for comparison of H^{-1}(log2(3)/4)."""
import math
H = lambda a: -a * math.log2(a) - (1 - a) * math.log2(1 - a)
def inv(t):
    lo, hi = 1e-12, 0.5
    for _ in range(200):
        mid = (lo + hi) / 2
        if H(mid) < t: lo = mid
        else: hi = mid
    return lo
a0 = inv(0.5); print(f"alpha0 = H^-1(1/2) = {a0:.6f}")
print(f"H^-1(log2(3)/4) = {inv(math.log2(3)/4):.6f}   (counting route with the 3^(n/4) bound, unweighted)")
def F(n): return 1 if n == 0 else (2 ** (n // 2) if n % 2 == 0 else 3 * 2 ** ((n - 3) // 2))
bad = 0
for n in range(2, 2001):
    k = math.ceil(a0 * n); s = sum(math.comb(n, j) for j in range(k))
    if not s < F(n): bad += 1
print(f"{'PASS' if bad == 0 else 'FAIL'}: sum_(j<ceil(alpha0 n)) C(n,j) < F(n) for all 2 <= n <= 2000 (failures: {bad})")
