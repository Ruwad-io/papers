"""Referee's independent checks (18 Dec 2026), written without lib.py.
(1) Prop 6.2 / Thm 6.3: all connected graphs on <= 6 vertices (networkx atlas), all port triples:
    no rigid gadget has A+2I-D_P PSD, and every rigid one has T_B >= lambda*.
(2) Lemma 6.1 by brute force on random vector families.
(3) Cor 5.5 certificates re-done by an independent exact LDL (Fractions)."""
import itertools, math
from fractions import Fraction as F
import numpy as np, networkx as nx

rho = [x.real for x in np.roots([1, 0, -1, -1]) if abs(x.imag) < 1e-12][0]
LAM = rho ** 0.5 + rho ** -0.5

def table(A, P):
    n = len(A); S = np.array(list(itertools.product([1, -1], repeat=n)))
    fr = 0.5 * np.abs(A).sum() / 2 + 0.25 * np.einsum('ki,ij,kj->k', S, A, S)
    t = {}
    for s, f in zip(S, fr):
        x = tuple(s[list(P)]); t[x] = min(t.get(x, 1e9), f)
    return t

def rigid(t):
    m = min(t.values()); a = [x for x, v in t.items() if abs(v - m) < 1e-9]
    return len(a) == 2 and tuple(-np.array(a[0])) == a[1]

def TB(A, P):
    D = np.zeros(len(A)); D[list(P)] = 1
    g = lambda T: np.linalg.eigvalsh(A - (T - math.sqrt(T * T - 4)) / 2 * np.diag(D))[0] + T
    lo, hi = 2 + 1e-12, 4.0
    for _ in range(60):
        mid = (lo + hi) / 2
        if g(mid) > 0: hi = mid
        else: lo = mid
    return hi

nr = npsd = viol = 0; best = 9
for G in nx.graph_atlas_g()[1:]:
    n = G.number_of_nodes()
    if n < 3 or n > 6 or not nx.is_connected(G): continue
    A = nx.to_numpy_array(G, nodelist=range(n))
    for P in itertools.combinations(range(n), 3):
        if not rigid(table(A, P)): continue
        nr += 1
        D = np.zeros(n); D[list(P)] = 1
        npsd += np.linalg.eigvalsh(A + 2 * np.eye(n) - np.diag(D))[0] > -1e-9
        t = TB(A, P); best = min(best, t); viol += t < LAM - 1e-9
print(f"(1) rigid unsigned gadgets n<=6: {nr}; with A+2I-D_P PSD: {npsd}; T_B<lambda*: {viol}; min T_B={best:.9f}")
assert npsd == 0 and viol == 0

rng = np.random.default_rng(1); bad = tests = 0
for trial in range(1500):
    k = int(rng.integers(2, 6)); npor = int(rng.integers(1, 5)); m = npor + int(rng.integers(0, 6))
    V = np.zeros((m, k), int)
    for i in range(m):
        if i < npor: V[i, rng.integers(k)] = rng.choice([-1, 1])
        else:
            u, w = rng.choice(k, 2, replace=False); V[i, u] = rng.choice([-1, 1]); V[i, w] = rng.choice([-1, 1])
    S = np.array(list(itertools.product([1, -1], repeat=m))); Q = ((S @ V) ** 2).sum(1)
    a = int(rng.integers(len(S)))
    for p in range(npor):
        tests += 1
        d = S[:, :npor] != S[a, :npor]
        bad += not (d[:, p] & (d.sum(1) <= 2) & (Q <= Q[a])).any()
print(f"(2) Lemma 6.1 brute force: {tests} cases, failures {bad}")
assert bad == 0

def gadget(k):
    E = list(itertools.combinations(range(5), 2)) + [(0, 5), (1, 5), (2, 5)]; n = 6; w = [0, 1, 2]
    for _ in range(k):
        b = list(range(n, n + 6)); n += 6
        E += list(itertools.combinations(b, 2)) + [(w[t], b[t]) for t in range(3)]; w = b[3:]
    return n, E, w

for k, T, L in [(0, F(2098233, 10**6), 45), (7, F(20852, 10**4), 61)]:
    n, E, P = gadget(k)
    d = [F(1), T]
    while len(d) <= L: d.append(T * d[-1] - d[-2])
    assert all(x > 0 for x in d)
    b = (d[L - 2] + 1) / d[L - 1]
    M = [[F(0)] * n for _ in range(n)]
    for i in range(n): M[i][i] = T - (b if i in P else 0)
    for u, v in E: M[u][v] = M[v][u] = F(1)
    piv = []
    for c in range(n):
        p = M[c][c]; assert p > 0; piv.append(p)
        for i in range(c + 1, n):
            f = M[i][c] / p
            if f:
                for j in range(c + 1, n): M[i][j] -= f * M[c][j]
    print(f"(3) B_{k}: T={T}, L={L}: positive definite, min pivot {float(min(piv)):.3e}")
print("PASS")
