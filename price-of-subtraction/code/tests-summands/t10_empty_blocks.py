# t10: Lemma "empty blocks" (lem:empty), coordinate-basis lemma (lem:basis), and the arithmetic of
# Cor classes(b) / Thm necessary(a) (new versions).  Tests on small cases, not proofs.
import itertools, math, random
import numpy as np
from math import comb, log
random.seed(1); np.random.seed(1)

def has_empty_block(rows, n, k):
    """rows[i] = bitmask of B-cells in row i. Is there a k x k block with no cell of B?"""
    full = (1 << n) - 1
    for T in itertools.combinations(range(n), k):
        m = 0
        for i in T: m |= rows[i]
        if bin(full & ~m).count("1") >= k: return True
    return False

def kst_rhs(n, k):  # no empty kxk block  =>  n^2-u < this
    return k*n + n*(n-k+1)*((k-1)/n)**(1.0/k)

def check(rows, n, stats):
    u = sum(bin(r).count("1") for r in rows)
    for k in range(1, n+1):
        e = has_empty_block(rows, n, k)
        if k*(n+u) <= n*n: assert e, ("(a) fails", n, k, rows)
        if not e:
            assert n*n-u < kst_rhs(n, k) + 1e-9, ("(b) fails", n, k, rows)
            assert k*(n+u) > n*n
            key = (n, k); stats[key] = min(stats.get(key, 10**9), u)

stats = {}
for n in (2, 3, 4):
    for rows in itertools.product(range(1 << n), repeat=n):
        check(rows, n, stats)
    print(f"n={n}: all {2**(n*n)} sets B checked for (a) and (b)")
for n, trials in ((5, 60000), (6, 20000), (7, 5000)):
    for _ in range(trials):
        p = random.random()
        rows = tuple(sum((random.random() < p) << j for j in range(n)) for _ in range(n))
        check(rows, n, stats)
    # structured: diagonals / unions of permutation matrices
    for r in range(0, n+1):
        rows = tuple(sum(1 << ((i+s) % n) for s in range(r)) for i in range(n))
        check(rows, n, stats)
    print(f"n={n}: {trials} random + circulant sets checked")
print("least u found with no empty kxk block, vs the two lower bounds  n^2/k-n  and  n^2-kst_rhs:")
for (n, k) in sorted(stats):
    if n <= 4 or k in (2, 3):
        print(f"  n={n} k={k}: min u={stats[(n,k)]}  (a): >{n*n/k-n:.2f}  (b): >{n*n-kst_rhs(n,k):.2f}  exhaustive={n<=4}")

# tangent inequality used in the proof of (b):  C(d,k) >= C(q,k) + (d-q) C(q,k-1)
for k in range(1, 9):
    for q in range(0, 25):
        for d in range(0, 40):
            assert comb(d, k) >= comb(q, k) + (d-q)*comb(q, k-1)
# product inequality:  C(q,k)/C(n,k) >= ((q-k+1)/(n-k+1))^k  for k <= q <= n
for n in range(1, 40):
    for k in range(1, n+1):
        for q in range(k, n+1):
            assert comb(q, k)*(n-k+1)**k >= comb(n, k)*(q-k+1)**k
print("tangent and product inequalities: ok")

# coordinate-basis lemma: U subspace of R^{n x n}; B = pivot coordinates; then U meets R^S trivially for S disjoint from B
def zero_margin_random(n, sparse):
    z = np.zeros((n, n), dtype=np.int64)
    for _ in range(sparse):
        i, i2 = random.sample(range(n), 2); j, j2 = random.sample(range(n), 2); c = random.randint(-3, 3)
        z[i, j] += c; z[i2, j2] += c; z[i, j2] -= c; z[i2, j] -= c
    return z.ravel()
import sympy
cnt = 0
for n in (3, 4, 5):
    for trial in range(40):
        u0 = random.randint(1, (n-1)**2)
        Mx = sympy.Matrix([list(map(int, zero_margin_random(n, random.randint(1, 3)))) for _ in range(u0)])
        R, piv = Mx.rref()
        u = len(piv); B = set(piv)
        if u == 0: continue
        Mn = np.array(Mx.tolist(), dtype=float)
        for k in range(1, n+1):
            for T in itertools.combinations(range(n), k):
                for S in itertools.combinations(range(n), k):
                    block = {i*n+j for i in T for j in S}
                    if block & B: continue
                    comp = [c for c in range(n*n) if c not in block]
                    # U ∩ R^block = 0  iff  restriction to the complement has rank u
                    assert np.linalg.matrix_rank(Mn[:, comp]) == u
                    cnt += 1
        # hence: a k x k block avoiding B exists whenever k(n+u) <= n^2, and U has no non-zero element there
print(f"coordinate-basis lemma: {cnt} (U, empty block) pairs checked, U ∩ R^block = 0 in all")

# binomial facts
for m in range(0, 400):
    assert comb(m, m//3) >= 3**(m//3)
def least_k(ln_s):
    k = 1
    while math.lgamma(k+1)-math.lgamma(k//3+1)-math.lgamma(k-k//3+1) <= ln_s: k += 1
    return k
for ln_s in [log(2), 1, 2, 5, 10, 50, 100, 1e3, 1e4, 1e5]:
    k = least_k(ln_s); assert 3 <= k < 4 + 3*ln_s/log(3), (ln_s, k)
print("C(m,floor(m/3)) >= 3^floor(m/3), and 3 <= k < 4+3 log_3 s: ok")

# new n' of Cor classes(b) dominates the old one
for n in range(3, 80):
    for u in range(0, n*n):
        assert n*n//(n+u) >= n-u
        k = n*n//(n+u)
        assert k*(n+u) <= n*n
print("floor(n^2/(n+u)) >= n-u: ok")

# Thm necessary(a): the bound u > n^2/k - n dominates floor(n/k)^2 (old bound)
for n in range(3, 300):
    for k in range(3, n+1):
        new = math.floor(n*n/k - n) + 1          # least integer > n^2/k - n
        assert new >= (n//k)**2, (n, k)
print("least integer > n^2/k-n  >=  floor(n/k)^2 for 3<=k<=n<300: ok")

# asymptotic forms.  exact bound:  u > n^2 - kn - n(n-k+1)((k-1)/n)^(1/k)
def exact(n, k): return n*n - k*n - n*(n-k+1)*math.exp(math.log((k-1)/n)/k)
print("polynomial s = n^a:  exact bound / n^2   vs  limit 1-3^(-1/(3a))  [and old floor(n/k)^2/n^2]")
for a in (1, 2, 5, 10):
    for n in (10**3, 10**4, 10**6, 10**9, 10**12):
        k = least_k(a*log(n))
        print(f"  a={a} n=1e{round(math.log10(n))}: k={k}  new={exact(n,k)/n**2:.4f}  simple(n^2/k-n)/n^2={(n*n/k-n)/n**2:.4f}  limit={1-3**(-1/(3*a)):.4f}  old={(n//k)**2/n**2:.2e}")
worst = 1e9
for e in np.linspace(math.log10(4e5), 14, 60):
    n = int(10**e)
    for ln_s in np.exp(np.linspace(math.log(log(2)), math.log(n**(1/3)), 80)):
        k = least_k(ln_s)
        r = exact(n, k)/(n*n*min(1, log(n)/ln_s))
        worst = min(worst, r)
print(f"general claim u >= c n^2 min(1, ln n/ln s) for n>=4e5, ln s <= n^(1/3): worst ratio on grid = {worst:.4f} (the paper uses c = 1/72 for n >= 9^6)")
assert worst > 1/72

# constants of the proof of Thm necessary(a), second consequence
assert 4 + 3*log(2)/log(3) <= 9*log(2)
n0 = 9**6
assert n0**(1/3)*log(n0) >= 648 and n0/(9*n0**(1/3)) >= n0**0.5 - 1e-6
for x in np.linspace(1e-6, 50, 100000): assert 1-math.exp(-x) >= 0.5*min(1, x)
print("constants 9 ln s, 9^6, 648 and 1-e^-x >= min(1,x)/2: ok")
