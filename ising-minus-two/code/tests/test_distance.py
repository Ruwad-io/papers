"""Gain 2: the deletion distance is unbounded just below -lambda*.
Gamma(m,L): clique K_m on c_1..c_m; at each c_i a path v_1..v_L (v_1 adjacent to c_i) and, at v_L,
a pendant vertex x and a pendant path y_1 y_2.
Claims: for T > lambda* and L >= L0(T) (independent of m): lmin(Gamma) > -T;
        deletion distance to {lmin >= -2} is exactly m for L >= 7;
        the 2-core of Gamma is K_m (m >= 3) or empty.
"""
import itertools, sys
from fractions import Fraction as Fr
import numpy as np

OUT = []
def P(*a):
    s = " ".join(str(x) for x in a); OUT.append(s); print(s)
ok = True

# constants
rho = max(np.roots([1, 0, -1, -1]).real[np.abs(np.roots([1, 0, -1, -1]).imag) < 1e-12])
lam = np.sqrt(rho) + 1 / np.sqrt(rho)
P("rho = %.10f, lambda* = %.10f" % (rho, lam))

def gamma(m, L):
    edges = []; names = []
    for i in range(m):
        for j in range(i + 1, m): edges.append((("c", i), ("c", j)))
    for i in range(m):
        prev = ("c", i)
        for j in range(1, L + 1):
            edges.append((prev, ("v", i, j))); prev = ("v", i, j)
        edges.append((prev, ("x", i))); edges.append((prev, ("y", i, 1))); edges.append((("y", i, 1), ("y", i, 2)))
    V = sorted({u for e in edges for u in e}, key=str)
    ix = {u: k for k, u in enumerate(V)}
    A = np.zeros((len(V), len(V)))
    for u, v in edges: A[ix[u], ix[v]] = A[ix[v], ix[u]] = 1
    return A, V, ix

# 1. the identity behind the proof: phi0(T) < t(T) = 1/r(T)  iff  rho^3 > rho + 1 (rho = t^2), exact on rationals
def phi0(T): return 1 / T + T / (T * T - 1)
bad = 0
for num in range(101, 400):
    t = Fr(num, 100); T = t + 1 / t; r2 = t * t
    lhs = phi0(T) < t; rhs = r2 ** 3 > r2 + 1
    eq = (r2 + 1) * (r2 * r2 + r2 + 1) * (t - phi0(T)) - t * (r2 ** 3 - r2 - 1)   # should vanish identically
    if lhs != rhs or eq != 0: bad += 1
c = bad == 0; ok &= c
P("1. exact identity (rho+1)(rho^2+rho+1)(t - phi0) = t(rho^3-rho-1) on 299 rational t:", "PASS" if c else "FAIL")

# 2. Green function recursion equals the true corner entry of (TI + A_arm)^(-1); convergence to r(T)
def arm(L):
    A, V, ix = gamma(1, L)
    keep = [k for k, u in enumerate(V) if u[0] != "c"]
    return A[np.ix_(keep, keep)], [V[k] for k in keep]
bad = 0
for T in (lam + 1e-3, lam + 1e-2, 2.05, 2.2, 3.0):
    r = (T - np.sqrt(T * T - 4)) / 2
    x = 1 / (T - phi0(T)); xs = [x]
    for j in range(2, 400): x = 1 / (T - x); xs.append(x)
    for L in (1, 2, 5, 9, 30):
        Aa, Va = arm(L)
        G = np.linalg.inv(T * np.eye(len(Aa)) + Aa)
        k = Va.index(("v", 0, 1))
        if abs(G[k, k] - xs[L - 1]) > 1e-9: bad += 1
        if np.linalg.eigvalsh(Aa)[0] <= -T: bad += 1
    if not (all(0 < v < 1 / r for v in xs) and abs(xs[-1] - r) < 1e-6): bad += 1
c = bad == 0; ok &= c
P("2. x_L = [(TI+A_arm)^-1]_{v1 v1}, 0 < x_j < 1/r, x_j -> r(T):", "PASS" if c else "FAIL")

# 3. lmin(Gamma(m,L)) > -T once x_L < T-1, with L0 independent of m
bad = 0
for eps in (1e-2, 1e-3, 1e-4):
    T = lam + eps
    x = 1 / (T - phi0(T)); L0 = 1
    while not x < T - 1:
        x = 1 / (T - x); L0 += 1
    row = []
    for m in (1, 2, 3, 5, 8):
        for L in (L0, L0 + 3, max(L0, 40)):
            A, V, ix = gamma(m, L)
            l = np.linalg.eigvalsh(A)[0]
            if not (l > -T and l < -2): bad += 1
            if L == max(L0, 40): row.append("m=%d: %.7f" % (m, l))
    P("3. eps=%g: L0=%d;  lmin(Gamma(m,%d)): %s" % (eps, L0, max(L0, 40), "  ".join(row)))
c = bad == 0; ok &= c
P("   -lambda*-eps < lmin(Gamma(m,L)) < -2 for all m in {1,2,3,5,8}, L >= L0:", "PASS" if c else "FAIL")

# 4. deletion distance = m (brute force for small cases), and the explicit deletion set {x_i}
def psd2(A): return np.linalg.eigvalsh(A + 2 * np.eye(len(A)))[0] > -1e-9 if len(A) else True
def deldist(A, kmax):
    n = len(A)
    for k in range(kmax + 1):
        for X in itertools.combinations(range(n), k):
            keep = [i for i in range(n) if i not in X]
            if psd2(A[np.ix_(keep, keep)]): return k
    return None
bad = 0
for m, L in ((1, 7), (2, 7), (3, 7), (2, 9)):
    A, V, ix = gamma(m, L)
    d = deldist(A, m)
    dm1 = deldist(A, m - 1)
    keep = [k for k, u in enumerate(V) if u[0] != "x"]
    c1 = psd2(A[np.ix_(keep, keep)])
    P("4. Gamma(%d,%d): n=%d, deletion distance = %s (no set of size <= %d: %s); deleting the m pendant x_i gives lmin >= -2: %s"
      % (m, L, len(A), d, m - 1, dm1 is None, c1))
    if d != m or dm1 is not None or not c1: bad += 1
# arm contains T(1,2,6) for L = 7, and L = 6 does not suffice for the disjointness argument (information only)
A, V, ix = gamma(1, 6); P("   (m=1, L=6: deletion distance %s)" % deldist(A, 1))
c = bad == 0; ok &= c
P("   deletion distance equals m:", "PASS" if c else "FAIL")

# 5. 2-core
def two_core(A):
    alive = list(range(len(A)))
    while True:
        deg = {i: sum(1 for j in alive if A[i, j] != 0) for i in alive}
        low = [i for i in alive if deg[i] <= 1]
        if not low: return alive
        alive = [i for i in alive if i not in low]
bad = 0
for m in (1, 2, 3, 5):
    A, V, ix = gamma(m, 8)
    core = two_core(A)
    exp = [ix[("c", i)] for i in range(m)] if m >= 3 else []
    if sorted(core) != sorted(exp): bad += 1
c = bad == 0; ok &= c
P("5. the 2-core of Gamma(m,L) is K_m for m >= 3 and empty for m <= 2:", "PASS" if c else "FAIL")
P("ALL PASS" if ok else "SOME FAIL")
open(sys.argv[1] if len(sys.argv) > 1 else "OUTPUT-distance.txt", "w").write("\n".join(OUT) + "\n")
