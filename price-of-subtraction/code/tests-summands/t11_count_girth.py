# t11: the girth version of Thm count(b),(c).  Tests of the inequality chain, not proofs.
import math, itertools, random
from math import log, lgamma
import numpy as np
random.seed(2)

# 1. cycle count  c_j(H0) <= k d^(j-1)/j  for d-regular bipartite H0 on k+k vertices (brute force)
def random_regular_bip(k, d):
    while True:
        perms = [random.sample(range(k), k) for _ in range(d)]
        E = {(i, p[i]) for p in perms for i in range(k)}
        if len(E) == k*d: return E
def cycles_by_length(k, E):
    adjR = {i: [] for i in range(k)}; adjC = {j: [] for j in range(k)}
    for i, j in E: adjR[i].append(j); adjC[j].append(i)
    adj = {('r', i): [('c', j) for j in adjR[i]] for i in range(k)}
    adj.update({('c', j): [('r', i) for i in adjC[j]] for j in range(k)})
    verts = sorted(adj); idx = {v: a for a, v in enumerate(verts)}
    cnt = {}
    def dfs(start, v, path, seen):
        for w in adj[v]:
            if w == start and len(path) >= 4:
                cnt[len(path)] = cnt.get(len(path), 0) + 1
            elif w not in seen and idx[w] > idx[start]:
                seen.add(w); path.append(w); dfs(start, w, path, seen); path.pop(); seen.discard(w)
    for s in verts: dfs(s, s, [s], {s})
    return {l: c//2 for l, c in cnt.items()}   # each cycle found in 2 directions from its least vertex
for k, d in ((4, 2), (5, 3), (6, 3), (7, 3), (6, 4)):
    for _ in range(3):
        E = random_regular_bip(k, d); c = cycles_by_length(k, E)
        for j, cj in c.items():
            assert cj <= k*d**(j-1)/j + 1e-9, (k, d, j, cj)
print("c_j(H0) <= k d^(j-1)/j on random regular bipartite graphs: ok")

# 2. the chain:  l c_l(H)/((n)_{l/2})^2 <= (2t+1) k d^(j-1) (2/n)^((2t+1)j) <= (n/2)(2/n)^(2 t g0)   for j >= g0
def ln_falling(n, m): return lgamma(n+1)-lgamma(n-m+1)
bad = 0; tested = 0
for d in (3, 10, 402):
    for k in (8, 50, 1000, 10**5):
        for t in (1, 2, 7, 50, 1000):
            N = k*(1+d*t)
            for n in (2*N, 3*N, 10*N):
                if n < 2*d: continue
                for g0 in (4, 6, 10, 30):
                    for j in range(g0, min(2*k, g0+60)+1, 2):
                        l = (2*t+1)*j
                        if l/2 > N: continue
                        lhs = log(2*t+1)+log(k)+(j-1)*log(d) - 2*ln_falling(n, l//2)   # with c_j <= k d^(j-1)/j
                        mid = log(2*t+1)+log(k)+(j-1)*log(d) + l*log(2/n)
                        rhs = log(n/2) + 2*t*g0*log(2/n)
                        tested += 1
                        if not (lhs <= mid + 1e-6 and mid <= rhs + 1e-6): bad += 1
print(f"inequality chain of Thm count(b): {tested} parameter tuples, violations: {bad}"); assert bad == 0

# 3. girth of the LPS graph in terms of s:  max{4, (4/3) log_p(ln s) - 1} >= (2/(3 ln p)) * Lambda(s),  p = 401
p = 401; a = 4/(3*log(p)); worst = 1e9
for L in np.exp(np.linspace(log(log(2)), 60, 4000)):     # L = ln s
    Lam = max(1.0, log(L)) if L > 1 else 1.0
    g = max(4.0, a*log(L) - 1) if L > 1 else 4.0
    worst = min(worst, g/((a/2)*Lam))
print(f"g0 >= (a/2) Lambda(s), a = 4/(3 ln 401) = {a:.4f}: worst ratio {worst:.3f} (>= 1 needed)"); assert worst >= 1
L_gain = math.exp((5+1e-9)*3*log(p)/4)
print(f"the bound (4/3)log_401(k)-1 exceeds 4 only when k > 401^(15/4) = {401**3.75:.3e}; i.e. ln s of that order")

# 4. step of (c):  ln s >= c x Lambda(s)  =>  ln s >= c/(2 ln(1/c)) * x * max(1, ln x)      (0 < c <= 1/e)
bad = 0; tested = 0
for c in (1/math.e, 0.1, 1e-2, 1e-4, 1e-7):
    for L in np.exp(np.linspace(log(log(2)), 40, 600)):
        Lam = max(1.0, log(L)) if L > 1 else 1.0
        xmax = L/(c*Lam)
        for x in xmax*np.array([1, .999, .9, .5, .1, 1e-2, 1e-4]):
            tested += 1
            if not (L >= c/(2*log(1/c))*x*max(1.0, log(x)) - 1e-12): bad += 1
print(f"step of Thm count(c): {tested} cases, violations: {bad}"); assert bad == 0

# 5. sizes: what the new bound says
print("exponent of delta(Q) >= exp(c n ln n Lambda(s)/ln s), relative to the old exponent (factor Lambda(s)):")
for n in (10**3, 10**6, 10**9, 10**30, 10**100):
    for apow in (2, 10):
        ln_s = apow*log(n)
        print(f"  n=1e{round(math.log10(n))}, s=n^{apow}: Lambda = max(1, ln ln s) = {max(1, log(ln_s)):.2f}")
# x max(1, ln x) >= n  when D = n^(ln n) (quasi-polynomially many directions)?  x = n ln n / ln D = n/ln n
for n in (10**2, 10**4, 10**8):
    x = n/log(n); print(f"  D=n^(ln n), n=1e{round(math.log10(n))}: x max(1,ln x)/n = {x*max(1,log(x))/n:.3f}")

# 6. rho(402) < 1 (used: k >= ln s/rho + 1 > ln s)
u = lambda t: log(t)-1+(1+0.5*log(t))/t
d = 402; rho = log(d/math.e)-max(23/24*u(d), u(11/12*d+1/24))
print(f"rho(402) = {rho:.5f}"); assert 0.076 < rho < 1
