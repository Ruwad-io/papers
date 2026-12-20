"""Checks for Theorem 4.4 (leaf folding, lambda'), Theorem 5.6 (ladder limit), Theorem 6.3 and Remark 6.5.
Self-contained (numpy, sympy, networkx). Run: python3 test_extension.py"""
import itertools, numpy as np, sympy as sp, networkx as nx
from fractions import Fraction as Fr
ok = True
def check(name, cond):
    global ok; ok &= bool(cond); print(("PASS " if cond else "FAIL ") + name)
x, T, g = sp.symbols('x T g')
def lmin(G): return float(np.linalg.eigvalsh(nx.to_numpy_array(G))[0])
def rT(t): return (t - np.sqrt(t*t - 4)) / 2
def thr(A, rootsets):
    n = len(A)
    def pos(t):
        M = A + t*np.eye(n)
        for R in rootsets:
            v = np.zeros(n); v[list(R)] = 1; M = M - rT(t)*np.outer(v, v)
        return np.linalg.eigvalsh(M)[0] > 0
    lo, hi = 2 + 1e-12, 3.0
    if pos(lo): return 2.0
    for _ in range(80):
        m = (lo + hi)/2
        if pos(m): hi = m
        else: lo = m
    return hi

# --- constants
rho = sp.nsolve(x**3 - x - 1, x, 1.3, prec=30); lstar = float(sp.sqrt(rho) + 1/sp.sqrt(rho))
gam = sp.nsolve(x**4 + x**3 - x**2 - 2, x, 1.2, prec=30); lprime = float(gam + 1/gam)
check("lambda* = 2.0198008871", abs(lstar - 2.0198008871) < 1e-9)
check("lambda' = 2.0212354161 < 95/47", abs(lprime - 2.0212354161) < 1e-9 and lprime < 95/47)

# --- Theorem 5.6: polynomial identity and bracket
sig = T + 2; a = T + 2 - 6/(T + 1) - 3/T
q = sig*a**2 - (sig**2 - 8)*a + sig
num, den = sp.fraction(sp.together(q)); P = 4*T**4 + 11*T**3 - 26*T**2 - 27*T - 6
quo, rem = sp.div(sp.expand(num), P, T)
check("numerator of q(a(T)) is a multiple of 4T^4+11T^3-26T^2-27T-6", rem == 0)
print("   cofactor:", sp.factor(quo))
Pv = lambda t: 4*t**4 + 11*t**3 - 26*t**2 - 27*t - 6
check("root bracket (2.0851684, 2.0851685), exact", Pv(Fr(20851684, 10**7)) < 0 < Pv(Fr(20851685, 10**7)))
check("single root of P in (2, 10) (Sturm)", sp.Poly(P, T).count_roots(2, 10) == 1)
r = sp.symbols('r'); qr = sp.expand((sig*r**2 - (sig**2 - 8)*r + sig).subs(r**2, T*r - 1))
check("q(r) = -2(T-2) r", sp.simplify(qr + 2*(T - 2)*r) == 0)
Tinf = float(sp.nsolve(P, T, 2.085, prec=30))

def Bk(k):
    G = nx.complete_graph(5); G.add_edges_from([(5, 0), (5, 1), (5, 2)]); wires = [0, 1, 2]; nxt = 6
    for _ in range(k):
        K = list(range(nxt, nxt + 6)); nxt += 6
        G.add_edges_from(itertools.combinations(K, 2)); G.add_edges_from(zip(wires, K[:3])); wires = K[3:]
    return G, wires
def thr_formula(k):
    def pos(t):
        al = rT(t)
        for _ in range(k): al = 1/(t + 2 - 9/(t + 2 - al))
        return t + 2 - 6/(t + 1) - 3/t > al
    lo, hi = 2 + 1e-12, 3.0
    for _ in range(80):
        m = (lo + hi)/2
        if pos(m): hi = m
        else: lo = m
    return hi
ths = []
for k in range(13):
    G, Pk = Bk(k); ths.append(thr(nx.to_numpy_array(G, nodelist=range(len(G))), [(p,) for p in Pk]))
print("   T_{B_k}:", [round(t, 7) for t in ths])
check("eigenvalue thresholds agree with a = alpha_k (k <= 12)", max(abs(ths[k] - thr_formula(k)) for k in range(13)) < 1e-10)
check("T_{B_k} strictly decreasing, above T_inf", all(ths[i] > ths[i+1] for i in range(12)) and ths[-1] > Tinf)
check("T_{B_12} - T_inf < 2e-7", ths[-1] - Tinf < 2e-7)
ratios = [(ths[k] - Tinf)/(ths[k-1] - Tinf) for k in range(3, 10)]
print("   ratios:", [round(v, 4) for v in ratios])
# exact: g_{B_k}(T) > 0 for rational T above T_inf, by rational interval for r
def exact_k(Tq, kmax=60):
    # rational upper bound for r(T): r = 1/(T - r); iterate x -> 1/(T-x) from 1 (decreasing to r, always >= r)
    xr = Fr(1)
    for _ in range(200): xr = 1/(Tq - xr); xr = Fr(xr).limit_denominator(10**30) + Fr(1, 10**29)
    aq = Tq + 2 - Fr(6)/(Tq + 1) - Fr(3)/Tq; al = xr
    for k in range(kmax + 1):
        if aq > al: return k
        al = 1/(Tq + 2 - 9/(Tq + 2 - al))
    return None
for Tq in (Fr(20852, 10**4), Fr(208517, 10**5), Fr(2085169, 10**6)):
    print(f"   T = {float(Tq)}: smallest k with a > alpha_k (upper bound on r): {exact_k(Tq)}")
check("exact k exists at T = 2.085169", exact_k(Fr(2085169, 10**6)) is not None)

# --- Lemma 4.3 (folding) against brute force
rng = np.random.default_rng(1); bad = 0
def brute(A, h):
    n = len(h); best = None
    for m in range(1 << n):
        s = np.array([1 if (m >> i) & 1 else -1 for i in range(n)]); e = s @ A @ s + h @ s
        best = e if best is None else min(best, e)
    return best if best is not None else 0.0
for t in range(300):
    n = int(rng.integers(4, 11)); G = nx.gnp_random_graph(n, 0.3, seed=int(rng.integers(10**9)))
    h = rng.integers(-9, 10, size=n)/rng.integers(1, 4, size=n)
    ref = brute(nx.to_numpy_array(G, nodelist=range(n)), h)
    H = G.copy(); hh = dict(enumerate(h.astype(float))); c = 0.0
    while True:
        lv = [v for v in H if H.degree(v) <= 1]
        if not lv: break
        v = lv[0]
        if H.degree(v) == 0: c -= abs(hh[v])
        else:
            u = next(iter(H[v])); c += -0.5*(abs(hh[v] + 2) + abs(hh[v] - 2)); hh[u] -= min(2, max(-2, hh[v]))
        H.remove_node(v)
    nodes = list(H); val = c + brute(nx.to_numpy_array(H, nodelist=nodes), np.array([hh[v] for v in nodes]))
    bad += abs(val - ref) > 1e-9
check("leaf folding = brute force on 300 random instances with rational fields", bad == 0)

# --- Remark 4.5(c): triangle + pendant vertex + pendant path -> -lambda'
CV = nx.Graph([(0, 2), (0, 3), (1, 3), (2, 3)])
check("threshold of (triangle + pendant vertex) with a ray at the same vertex = lambda'",
      abs(thr(nx.to_numpy_array(CV, nodelist=range(4)), [(3,)]) - lprime) < 1e-10)
Gm = CV.copy(); prev = 3
for i in range(40): Gm.add_edge(prev, ('p', i)); prev = ('p', i)
check("finite member (44 vertices): lmin in (-lambda', -2), has leaves", -lprime < lmin(Gm) < -2 and min(d for _, d in Gm.degree()) == 1)

# --- Remark 6.5
F = nx.Graph([(0, 3), (0, 4), (1, 4), (1, 5), (2, 4), (2, 5), (3, 5), (4, 5)]); AF = nx.to_numpy_array(F, nodelist=range(6))
check("F: lmin = -2, minimum degree 2", abs(lmin(F) + 2) < 1e-12 and min(d for _, d in F.degree()) == 2)
mu = float(sp.nsolve(T**6 + 2*T**5 - 4*T**4 - 4*T**3 - 4*T**2 - 8*T - 4, T, 2.025, prec=30))
x2 = float(sp.nsolve(x**7 + 2*x**6 - 12*x**5 - 20*x**4 + 20*x**3 + 56*x**2 + 36*x + 8, x, 2.058, prec=30))
check("(a) F with one ray at 1: threshold = mu = 2.0251460789", abs(thr(AF, [(1,)]) - mu) < 1e-10 and abs(mu - 2.0251460789) < 1e-9)
check("(b) F with rays at {1} and {1,4,5}: threshold = 2.0584779739", abs(thr(AF, [(1,), (1, 4, 5)]) - x2) < 1e-10 and abs(x2 - 2.0584779739) < 1e-9)
def dumbbell(L):
    G = nx.Graph()
    for c in (0, 1): G.add_edges_from([((c, u), (c, v)) for u, v in F.edges()])
    nx.add_path(G, [(0, 1)] + [('p', i) for i in range(L - 1)] + [(1, 1)]); return G
D = dumbbell(60)
check("(a) dumbbell L=60: min degree 2, lmin in (-mu - 1e-4, -mu)", min(d for _, d in D.degree()) == 2 and -mu - 1e-4 < lmin(D) < -mu)
def dd_le(G, k):
    V = list(G)
    for S in itertools.combinations(V, k):
        H = G.copy(); H.remove_nodes_from(S)
        if lmin(H) >= -2 - 1e-9: return True
    return False
D8 = dumbbell(30); check("(a) dumbbell L=30: deletion distance exactly 2", (not dd_le(D8, 1)) and dd_le(D8, 2))
def necklace(k, L):
    G = nx.Graph()
    for c in range(k): G.add_edges_from([((c, u), (c, v)) for u, v in F.edges()])
    for c in range(k):
        Pp = [('p', c, i) for i in range(L)]; nx.add_path(G, Pp)
        for u in (1, 4, 5): G.add_edge((c, u), Pp[0])
        G.add_edge(Pp[-1], ((c + 1) % k, 1))
    return G
Nk = necklace(8, 30)
check("(b) necklace k=8, L=30: 2-connected, max degree 5, lmin in (-x2 - 2/30, -x2)",
      nx.is_biconnected(Nk) and max(d for _, d in Nk.degree()) == 5 and -x2 - 2/30 < lmin(Nk) < -x2)
N3 = necklace(3, 6); check("(b) necklace k=3, L=6: deletion distance > 2", not dd_le(N3, 1) and not dd_le(N3, 2))
E3 = nx.Graph([(0, 3), (0, 5), (1, 4), (1, 5), (2, 5), (3, 5)])
t3 = thr(nx.to_numpy_array(E3, nodelist=range(6)), [(4,), (1, 4), (0, 2, 3, 5)])
check("(c) six-vertex core with three rays: threshold 2.0710000421", abs(t3 - 2.0710000421) < 1e-9)
T5 = nx.Graph([(0, 4), (1, 3), (2, 3), (3, 4)])
t5 = thr(nx.to_numpy_array(T5, nodelist=range(5)), [(1,), (1, 3), (2, 3, 4)])
check("(c) five-vertex tree with three rays: threshold 2.0658917", abs(t5 - 2.0658917) < 1e-7)
check("q(a(T)) = -3 P / (T^2 (T+1)^2)", sp.simplify(q + 3*P/(T**2*(T + 1)**2)) == 0)
print("ALL PASS" if ok else "SOME FAIL")
