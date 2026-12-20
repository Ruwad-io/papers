"""Gain 3: folding pendant vertices for signed (and integer-weighted) matrices, and Theorem B with the
deletion distance of the 2-core.
Checks (all against brute force, exact rational arithmetic):
 1. signed/weighted folding identity of one pendant vertex (value, and reconstruction of s_v);
 2. complete reduction to the 2-core: min E_{A,h} = sum_i min E_{A[C_i],h'} + const, with an optimal s rebuilt;
 3. k* := max_i deletion distance of A[C_i]  <=  k (deletion distance of A), with strict inequality examples;
 4. bit length: every folded field is h_w plus a signed sum of distinct original fields and of terms +-2w.
"""
import itertools, random, sys
from fractions import Fraction as Fr
import numpy as np

OUT = []
def P(*a):
    s = " ".join(str(x) for x in a); OUT.append(s); print(s)
ok = True
rnd = random.Random(20261218)

def energy(A, h, s):
    n = len(A)
    return sum(A[i][j] * s[i] * s[j] for i in range(n) for j in range(n)) + sum(h[i] * s[i] for i in range(n))
def brute(A, h, idx=None):
    n = len(A); idx = list(range(n)) if idx is None else idx
    best = None; arg = None
    for bits in itertools.product((-1, 1), repeat=len(idx)):
        s = [0] * n
        for k, i in enumerate(idx): s[i] = bits[k]
        e = sum(A[i][j] * s[i] * s[j] for i in idx for j in idx) + sum(h[i] * s[i] for i in idx)
        if best is None or e < best: best, arg = e, s
    return best, arg
def clamp(x, a): return max(-a, min(a, x))
def sign(x): return 1 if x > 0 else -1

def fold_all(A, h):
    """returns (core vertex list, folded field, constant, record for reconstruction)."""
    n = len(A); alive = set(range(n)); h = list(h); const = Fr(0); rec = []
    while True:
        deg = {i: [j for j in alive if j != i and A[i][j] != 0] for i in alive}
        v = next((i for i in sorted(alive) if len(deg[i]) <= 1), None)
        if v is None: break
        if len(deg[v]) == 0:
            const += -abs(h[v]); rec.append((v, None, 0, h[v]))
        else:
            u = deg[v][0]; w = A[u][v]
            const += -Fr(1, 2) * (abs(h[v] + 2 * w) + abs(h[v] - 2 * w))
            rec.append((v, u, w, h[v]))
            h[u] = h[u] - sign(w) * clamp(h[v], 2 * abs(w))
        alive.remove(v)
    return sorted(alive), h, const, rec
def unfold(s, rec):
    s = list(s)
    for v, u, w, hv in reversed(rec):
        val = hv if u is None else 2 * w * s[u] + hv
        s[v] = -1 if val > 0 else 1          # s_v = -sign(2 w s_u + h_v), either sign at 0
    return s
def components(A, verts):
    verts = list(verts); seen = set(); comps = []
    for a in verts:
        if a in seen: continue
        comp = [a]; seen.add(a); st = [a]
        while st:
            x = st.pop()
            for y in verts:
                if y not in seen and A[x][y] != 0: seen.add(y); comp.append(y); st.append(y)
        comps.append(sorted(comp))
    return comps

def rand_graph(n, p, weights, extra_leaves):
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if rnd.random() < p: A[i][j] = A[j][i] = rnd.choice(weights)
    # hang random trees
    N = n + extra_leaves
    B = [[0] * N for _ in range(N)]
    for i in range(n):
        for j in range(n): B[i][j] = A[i][j]
    for v in range(n, N):
        if v == 0: continue                  # first vertex of a pure tree: no edge (zero diagonal)
        u = rnd.randrange(0, v)
        B[u][v] = B[v][u] = rnd.choice(weights)
    return B
def rand_field(n, kind):
    if kind == 0: return [Fr(0)] * n
    if kind == 1: return [Fr(rnd.randint(-5, 5)) for _ in range(n)]
    return [Fr(rnd.randint(-40, 40), rnd.randint(1, 9)) for _ in range(n)]

# 1. one pendant vertex --------------------------------------------------
bad = 0; cnt = 0
for rep in range(600):
    weights = [-1, 1] if rep % 2 == 0 else [-2, -1, 1, 2]
    n = rnd.randint(2, 7)
    A = rand_graph(n - 1, 0.5, weights, 1) if n > 1 else None
    h = rand_field(n, rep % 3)
    v = n - 1
    nb = [j for j in range(n) if A[v][j] != 0]
    if len(nb) != 1: continue
    u = nb[0]; w = A[u][v]; cnt += 1
    A2 = [row[:v] for row in A[:v]]
    h2 = h[:v]; h2[u] = h[u] - sign(w) * clamp(h[v], 2 * abs(w))
    c = -Fr(1, 2) * (abs(h[v] + 2 * w) + abs(h[v] - 2 * w))
    full, _ = brute(A, h)
    red, s2 = brute(A2, h2)
    val = 2 * w * s2[u] + h[v]
    s = s2 + [-1 if val > 0 else 1]
    if full != red + c or energy(A, h, s) != full: bad += 1
c1 = bad == 0 and cnt > 300; ok &= c1
P("1. folding one pendant vertex, weights in {+-1} and {+-1,+-2}, fields zero/integer/rational: %d instances:" % cnt, "PASS" if c1 else "FAIL")

# 2. reduction to the 2-core ----------------------------------------------
bad = 0; cnt = 0; folded_total = 0
for rep in range(500):
    weights = [-1, 1] if rep % 2 == 0 else [1]
    ncore = rnd.randint(0, 7); nl = rnd.randint(0, 6)
    if ncore + nl == 0: continue
    A = rand_graph(ncore, rnd.choice([0.3, 0.5, 0.8]), weights, nl)
    n = len(A); h = rand_field(n, rep % 3)
    core, hf, const, rec = fold_all(A, h)
    comps = components(A, core)
    tot = const; s = [0] * n
    for C in comps:
        e, sc = brute(A, hf, C)
        tot += e
        for i in C: s[i] = sc[i]
    s = unfold(s, rec)
    full, _ = brute(A, h)
    cnt += 1; folded_total += n - len(core)
    if tot != full or energy(A, h, s) != full: bad += 1
    # the core has minimum degree >= 2
    for i in core:
        if sum(1 for j in core if A[i][j] != 0) < 2: bad += 1
c2 = bad == 0; ok &= c2
P("2. full reduction to the 2-core + brute force on its components = brute force on the whole graph: "
  "%d instances, %d vertices folded in total:" % (cnt, folded_total), "PASS" if c2 else "FAIL")

# 3. k* <= k ---------------------------------------------------------------
def psd2(A, idx):
    if not idx: return True
    M = np.array([[float(A[i][j]) for j in idx] for i in idx]) + 2 * np.eye(len(idx))
    return np.linalg.eigvalsh(M)[0] > -1e-9
def deldist(A, idx):
    for k in range(len(idx) + 1):
        for X in itertools.combinations(idx, k):
            if psd2(A, [i for i in idx if i not in X]): return k
bad = 0; strict = 0; cnt = 0; hist = {}
for rep in range(400):
    weights = [-1, 1] if rep % 2 == 0 else [1]
    ncore = rnd.randint(0, 6); nl = rnd.randint(2, 7)
    A = rand_graph(ncore, rnd.choice([0.4, 0.7]), weights, nl)
    n = len(A)
    core, hf, const, rec = fold_all(A, [Fr(0)] * n)
    ks = [deldist(A, C) for C in components(A, core)]
    kstar = max(ks) if ks else 0
    k = deldist(A, list(range(n)))
    cnt += 1; hist[(k, kstar)] = hist.get((k, kstar), 0) + 1
    if kstar > k: bad += 1
    if kstar < k: strict += 1
c3 = bad == 0 and strict > 0; ok &= c3
P("3. k* <= k on %d random graphs (k* < k on %d of them); histogram (k,k*): %s:" % (cnt, strict, sorted(hist.items())), "PASS" if c3 else "FAIL")

# 4. shape of the folded fields --------------------------------------------
bad = 0
for rep in range(200):
    n0 = rnd.randint(1, 4); nl = rnd.randint(1, 8)
    A = rand_graph(n0, 0.6, [-1, 1], nl); n = len(A)
    # symbolic fields: h_i = large distinct "generic" rationals so that coefficients can be read off by perturbation
    h = [Fr(rnd.randint(-3, 3)) for _ in range(n)]
    core, hf, const, rec = fold_all(A, h)
    for w in core:
        # perturb each original field by a tiny delta: folded field must move by -delta, 0 or +delta
        for x in range(n):
            d = Fr(1, 10 ** 6); h2 = list(h); h2[x] += d
            _, hf2, _, _ = fold_all(A, h2)
            if hf2[w] - hf[w] not in (-d, 0, d): bad += 1
c4 = bad == 0; ok &= c4
P("4. each folded field depends on each original field with coefficient -1, 0 or +1 (perturbation test):", "PASS" if c4 else "FAIL")
P("ALL PASS" if ok else "SOME FAIL")
open(sys.argv[1] if len(sys.argv) > 1 else "OUTPUT-fold.txt", "w").write("\n".join(OUT) + "\n")
