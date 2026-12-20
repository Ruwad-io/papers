"""Gain 1: uniform barrier for signed gadgets.
tau0 := -max{ lmin(S) : S signed graph, lmin(S) < -2 }.
Checks:
 (a) E10 = T(1,2,6): exact bracket of lmin (rational LDL inertia), so tau0 <= 2.0065937.
 (b) exhaustive: all signed graphs on <= 6 vertices (up to switching at vertex 0): max lmin below -2.
 (c) random search on 8..10 vertices for a signed graph with lmin in (lmin(E10), -2).
 (d) rigid signed gadgets (random, 5-6 vertices): T_B, and lmin(B_l) decreasing to -T_B, T_B >= tau0 bound.
"""
import itertools, sys, time
from fractions import Fraction as Fr
import numpy as np

OUT = []
def P(*a):
    s = " ".join(str(x) for x in a); OUT.append(s); print(s)

def inertia_neg(M):
    """number of negative pivots of exact LDL^T (symmetric rational, pivoting on nonzero diagonal)."""
    n = len(M); M = [[Fr(x) for x in row] for row in M]; neg = 0; zero = 0
    idx = list(range(n))
    while idx:
        p = next((i for i in idx if M[i][i] != 0), None)
        if p is None:
            # all remaining diagonal zero: if the block is zero -> zeros, else indefinite 2x2 pivot
            q = next(((i, j) for i in idx for j in idx if i < j and M[i][j] != 0), None)
            if q is None:
                zero += len(idx); break
            i, j = q  # 2x2 pivot [[0,b],[b,0]] : one negative, one positive
            b = M[i][j]; neg += 1
            rest = [k for k in idx if k not in (i, j)]
            for k in rest:
                for l in rest:
                    M[k][l] -= (M[k][i] * M[j][l] + M[k][j] * M[i][l]) / b
            idx = rest; continue
        d = M[p][p]
        if d < 0: neg += 1
        rest = [k for k in idx if k != p]
        for k in rest:
            f = M[k][p] / d
            for l in rest:
                M[k][l] -= f * M[p][l]
        idx = rest
    return neg, zero

def tree_T(a, b, c):
    """branch vertex 0 with arms of a, b, c vertices."""
    edges = []; nxt = 1
    for arm in (a, b, c):
        prev = 0
        for _ in range(arm):
            edges.append((prev, nxt)); prev = nxt; nxt += 1
    A = np.zeros((nxt, nxt), dtype=int)
    for u, v in edges: A[u, v] = A[v, u] = 1
    return A

ok = True
# (a) -------------------------------------------------------------
E10 = tree_T(1, 2, 6)
lm = np.linalg.eigvalsh(E10.astype(float))[0]
P("(a) E10=T(1,2,6): n =", len(E10), " lmin (float) = %.10f" % lm)
lo, hi = Fr(20065935, 10**7), Fr(20065937, 10**7)
def shifted(A, t):
    n = len(A); return [[Fr(int(A[i, j])) + (t if i == j else 0) for j in range(n)] for i in range(n)]
n_lo = inertia_neg(shifted(E10, lo)); n_hi = inertia_neg(shifted(E10, hi))
P("    inertia of A+tI: t=2.0065935 ->", n_lo, " t=2.0065937 ->", n_hi)
c = (n_lo == (1, 0) and n_hi == (0, 0)); ok &= c
P("    exact bracket -2.0065937 < lmin(E10) < -2.0065935 :", "PASS" if c else "FAIL")
E9 = tree_T(1, 2, 5)
c = inertia_neg(shifted(E9, Fr(2))) == (0, 1); ok &= c
P("    T(1,2,5)+2I is PSD with a one-dimensional kernel (affine E8):", "PASS" if c else "FAIL")
LE10 = -lm

# (b) -------------------------------------------------------------
def exhaustive(n):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    star = [k for k, (i, j) in enumerate(pairs) if i == 0]
    other = [k for k, (i, j) in enumerate(pairs) if i != 0]
    best = -np.inf; bestA = None; cnt_below = 0; total = 0
    star_vals = np.array(list(itertools.product((0, 1), repeat=len(star))), dtype=np.int8)
    m = len(other)
    N = 3 ** m
    chunk = 200000
    for start in range(0, N, chunk):
        idx = np.arange(start, min(N, start + chunk))
        digs = np.empty((len(idx), m), dtype=np.int8)
        t = idx.copy()
        for q in range(m):
            digs[:, q] = t % 3 - 1; t //= 3
        for sv in star_vals:
            A = np.zeros((len(idx), n, n))
            for q, k in enumerate(star):
                i, j = pairs[k]; A[:, i, j] = A[:, j, i] = sv[q]
            for q, k in enumerate(other):
                i, j = pairs[k]; A[:, i, j] = A[:, j, i] = digs[:, q]
            l = np.linalg.eigvalsh(A)[:, 0]
            total += len(l)
            mask = l < -2 - 1e-9
            cnt_below += int(mask.sum())
            if mask.any():
                w = np.where(mask)[0]; b = w[np.argmax(l[w])]
                if l[b] > best: best = l[b]; bestA = A[b].astype(int).copy()
    return best, bestA, cnt_below, total

t0 = time.time()
for n in (3, 4, 5, 6):
    best, bestA, cb, tot = exhaustive(n)
    if bestA is None:
        P("(b) n=%d: %d signed matrices (vertex 0 switched nonnegative): none with lmin < -2" % (n, tot))
    else:
        P("(b) n=%d: %d signed matrices, %d with lmin<-2, largest such lmin = %.9f" % (n, tot, cb, best))
        P("     witness upper triangle:", [int(bestA[i, j]) for i in range(n) for j in range(i + 1, n)])
        c = best <= -LE10 + 1e-9; ok &= c
        P("     no value in (lmin(E10), -2):", "PASS" if c else "FAIL")
P("    time %.1fs" % (time.time() - t0))

# (c) random search ------------------------------------------------
rng = np.random.default_rng(20261218)
hits = 0; closest = -np.inf; trials = 0
t0 = time.time()
for n in (7, 8, 9, 10):
    for rep in range(40000):
        # random sparse signed graph, biased to tree-like / few cycles
        p = rng.choice([0.15, 0.25, 0.35, 0.5])
        U = np.triu((rng.random((n, n)) < p) * rng.choice([-1, 1], size=(n, n)), 1)
        A = (U + U.T).astype(float)
        l = np.linalg.eigvalsh(A)[0]; trials += 1
        if l < -2 - 1e-9:
            closest = max(closest, l)
            if l > -LE10 + 1e-9: hits += 1
    # local improvement from the best random start: single-entry moves
for n in (8, 9, 10):
    for start in range(60):
        p = 0.25
        U = np.triu((rng.random((n, n)) < p) * rng.choice([-1, 1], size=(n, n)), 1)
        A = (U + U.T).astype(float)
        def score(A):
            l = np.linalg.eigvalsh(A)[0]
            return l if l < -2 - 1e-9 else -np.inf
        cur = score(A)
        for it in range(400):
            i, j = rng.integers(0, n, 2)
            if i == j: continue
            old = A[i, j]; new = rng.choice([-1, 0, 1])
            A[i, j] = A[j, i] = new
            s = score(A); trials += 1
            if s >= cur: cur = s
            else: A[i, j] = A[j, i] = old
        if cur > -np.inf:
            closest = max(closest, cur)
            if cur > -LE10 + 1e-9: hits += 1
P("(c) random + local search, %d evaluations on 7..10 vertices: closest lmin below -2 found = %.9f; "
  "values strictly inside (lmin(E10), -2): %d  (%.1fs)" % (trials, closest, hits, time.time() - t0))
P("    (heuristic only: this does not determine tau0)")

# (d) gadgets -----------------------------------------------------
def fr_table(A, ports):
    n = len(A); m = int(np.abs(np.triu(A, 1)).sum())
    tab = {}
    for bits in range(2 ** n):
        s = np.array([1 if (bits >> i) & 1 else -1 for i in range(n)])
        f = (m + (s @ A @ s) / 2) / 2
        key = tuple(int(s[p]) for p in ports)
        if key not in tab or f < tab[key]: tab[key] = f
    return tab
def rigid(tab):
    mn = min(tab.values()); arg = [k for k, v in tab.items() if v == mn]
    return len(arg) == 2 and tuple(-x for x in arg[0]) == arg[1]
def r_of(T): return (T - np.sqrt(T * T - 4)) / 2
def gB(A, ports, T):
    D = np.zeros_like(A, dtype=float)
    for p in ports: D[p, p] = 1
    return np.linalg.eigvalsh(A - r_of(T) * D)[0] + T
def TB(A, ports):
    lo, hi = 2.0, 6.0
    if gB(A, ports, lo) > 0: return 2.0
    for _ in range(80):
        mid = (lo + hi) / 2
        if gB(A, ports, mid) > 0: hi = mid
        else: lo = mid
    return hi
def with_paths(A, ports, ell):
    n = len(A); N = n + 3 * ell; M = np.zeros((N, N)); M[:n, :n] = A; nxt = n
    for p in ports:
        prev = p
        for _ in range(ell):
            M[prev, nxt] = M[nxt, prev] = 1; prev = nxt; nxt += 1
    return M
def connected(A):
    n = len(A); seen = {0}; st = [0]
    while st:
        u = st.pop()
        for v in range(n):
            if A[u, v] != 0 and v not in seen: seen.add(v); st.append(v)
    return len(seen) == n

B0 = np.zeros((6, 6))
for i in range(5):
    for j in range(i + 1, 5): B0[i, j] = B0[j, i] = 1
for p in (0, 1, 2): B0[5, p] = B0[p, 5] = 1
T0 = TB(B0, (0, 1, 2))
P("(d) five-clique gadget: rigid =", rigid(fr_table(B0, (0, 1, 2))), " T_B = %.7f" % T0)
ls = [np.linalg.eigvalsh(with_paths(B0, (0, 1, 2), ell))[0] for ell in (1, 2, 4, 8, 16, 32, 64)]
P("    lmin(B_l), l=1,2,4,...,64:", " ".join("%.7f" % x for x in ls))
c = all(ls[i] >= ls[i + 1] - 1e-12 for i in range(len(ls) - 1)) and all(x > -T0 - 1e-9 for x in ls) and abs(ls[-1] + T0) < 1e-5
ok &= c; P("    decreasing, > -T_B, converging to -T_B:", "PASS" if c else "FAIL")

nrig = 0; minT = np.inf; bad = 0; nonrigid_psd = 0; psd_seen = 0
for n in (4, 5, 6):
    for rep in range(6000 if n < 6 else 3000):
        p = rng.choice([0.4, 0.6, 0.8])
        U = np.triu((rng.random((n, n)) < p) * rng.choice([-1, 1], size=(n, n), p=[0.35, 0.65]), 1)
        A = (U + U.T).astype(float)
        if not connected(A): continue
        ports = (0, 1, 2)
        D = np.zeros((n, n)); D[0, 0] = D[1, 1] = D[2, 2] = 1
        psd = np.linalg.eigvalsh(A + 2 * np.eye(n) - D)[0] > -1e-9
        rg = rigid(fr_table(A, ports))
        if psd:
            psd_seen += 1
            if rg: bad += 1
        if rg:
            nrig += 1; t = TB(A, ports); minT = min(minT, t)
            # the chain of the proof: lmin(B_l) > -T_B for all l, hence T_B >= tau0 as soon as some lmin(B_l) < -2
            l8 = np.linalg.eigvalsh(with_paths(A, ports, 8))[0]
            l40 = np.linalg.eigvalsh(with_paths(A, ports, 40))[0]
            if not (l8 > -t - 1e-7 and l40 > -t - 1e-7 and l40 <= l8 + 1e-9 and l40 < -2 - 1e-9): bad += 1
P("    random connected signed gadgets on 4..6 vertices: %d rigid, min T_B = %.7f; "
  "%d with A+2I-D_P PSD (all must be non-rigid)" % (nrig, minT, psd_seen))
c = (bad == 0 and minT >= LE10 - 1e-9); ok &= c
P("    for every rigid one: -T_B < lmin(B_40) <= lmin(B_8), lmin(B_40) < -2, and T_B >= 2.0065936:", "PASS" if c else "FAIL")
P("ALL PASS" if ok else "SOME FAIL")
open(sys.argv[1] if len(sys.argv) > 1 else "OUTPUT-gap.txt", "w").write("\n".join(OUT) + "\n")
