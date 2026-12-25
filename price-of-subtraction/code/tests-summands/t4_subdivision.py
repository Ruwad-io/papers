"""Tests for Section 4 (subdivided faces): G = H^(t), the t-fold alternating subdivision of a bipartite graph H.
 (a) every perfect matching of G uses each path in exactly one of two states; pm(G) = pm(H); no forced edge of G;
     girth(G) = (2t+1) girth(H)  [small H, exhaustive];
 (b) Lemma 4.2 (cut paths): for every split (R, C) with |R| = |C| (random and structured splits), the matchings M of G with
     M(R) = C correspond to matchings of H that respect all forced path states; a path meeting both sides has a forced
     state; and the counting inequalities |R| <= a + t(E11 + X), |R^c| <= (k - a) + t(E22 + X), X >= Cross,
     |e(S,T) - d|S||T|/k| <= lambda sqrt(|S|(1-|S|/k)|T|(1-|T|/k)) hold  [exact counts, numpy SVD for lambda];
 (c) exact beta(G) for tiny G by a components / subset-sum computation (information only: the bound of Thm 4.3 is
     asymptotic and vacuous at these sizes)."""
import itertools, random, math, sys
from collections import deque
import numpy as np

def random_regular_bipartite(k, d, rng):
    while True:
        E = set(); ok = True
        for _ in range(d):
            for _ in range(200):
                p = list(range(k)); rng.shuffle(p)
                if all((i, p[i]) not in E for i in range(k)): break
            else: ok = False; break
            E |= {(i, p[i]) for i in range(k)}
        if ok and len(E) == k * d: return sorted(E)

def subdivide(k, HE, t):
    """rows: ('u',i), ('r',e,s); cols: ('v',j), ('c',e,s). Returns rows, cols, edges, path edges (used, unused) per H-edge."""
    rows = [('u', i) for i in range(k)]; cols = [('v', j) for j in range(k)]; E = []; P = {}
    for idx, (i, j) in enumerate(HE):
        cs = [('c', idx, s) for s in range(t)]; rs = [('r', idx, s) for s in range(t)]
        rows += rs; cols += cs
        if t == 0:
            used = [(('u', i), ('v', j))]; unused = []
        else:
            used = [(('u', i), cs[0])] + [(rs[s], cs[s + 1]) for s in range(t - 1)] + [(rs[t - 1], ('v', j))]
            unused = [(rs[s], cs[s]) for s in range(t)]
        E += used + unused; P[idx] = (used, unused)
    return rows, cols, E, P

def matchings(rows, cols, E):
    adj = {r: [] for r in rows}
    for r, c in E: adj[r].append(c)
    out = []; used = set(); cur = []
    order = sorted(rows, key=lambda r: len(adj[r]))
    def bt(i):
        if i == len(order): out.append(frozenset(cur)); return
        r = order[i]
        for c in adj[r]:
            if c not in used:
                used.add(c); cur.append((r, c)); bt(i + 1); cur.pop(); used.discard(c)
    bt(0); return out

def girth(E):
    adj = {}
    for r, c in E: adj.setdefault(r, []).append(c); adj.setdefault(c, []).append(r)
    best = math.inf
    for s in adj:
        dist = {s: 0}; par = {s: None}; q = deque([s])
        while q:
            x = q.popleft()
            for y in adj[x]:
                if y not in dist: dist[y] = dist[x] + 1; par[y] = x; q.append(y)
                elif par[x] != y: best = min(best, dist[x] + dist[y] + 1)
    return best

def H_matchings(k, HE):
    idx = {e: n for n, e in enumerate(HE)}
    res = []
    for p in itertools.permutations(range(k)):
        if all((i, p[i]) in idx for i in range(k)): res.append(frozenset(idx[(i, p[i])] for i in range(k)))
    return res

npass = 0
def ok(msg):
    global npass; npass += 1; print('PASS', msg, flush=True)

# (a) structure
rng = random.Random(5)
cases = [('K33', 3, [(i, j) for i in range(3) for j in range(3)]), ('K44-PM', 4, [(i, j) for i in range(4) for j in range(4) if i != j]),
         ('3reg k=5', 5, random_regular_bipartite(5, 3, rng))]
for name, k, HE in cases:
    gH = girth([(('u', i), ('v', j)) for i, j in HE])
    for t in (1, 2):
        rows, cols, E, P = subdivide(k, HE, t)
        M = matchings(rows, cols, E); MH = H_matchings(k, HE)
        assert len(M) == len(MH)
        for m in M:
            for idx, (used, unused) in P.items():
                su = all(e in m for e in used) and not any(e in m for e in unused)
                sn = all(e in m for e in unused) and not any(e in m for e in used)
                assert su != sn
        forced = [e for e in E if all(e in m for m in M)]
        avoided_never = [e for e in E if not any(e in m for m in M)]
        assert not forced and not avoided_never
        gG = girth(E); assert gG == (2 * t + 1) * gH
        ok(f'(a) {name}, t={t}: N={len(rows)}, pm(G)=pm(H)={len(M)}, two states, no forced/unused edge, girth {gG}=(2t+1)*{gH}')

# (b) cut-path lemma and inequalities
def split_check(k, d, HE, t, R, Cset, MH, lam):
    rows, cols, E, P = subdivide(k, HE, t)
    R = set(R); Cset = set(Cset); assert len(R) == len(Cset)
    side = lambda v: 1 if (v in R or v in Cset) else 2
    A1 = {i for i in range(k) if ('u', i) in R}; B1 = {j for j in range(k) if ('v', j) in Cset}
    a, b = len(A1), len(B1)
    forced_used, forced_un, X = set(), set(), 0
    for idx, (used, unused) in P.items():
        verts = {x for e in used + unused for x in e}
        if len({side(v) for v in verts}) == 2:
            X += 1
            cross = lambda e: side(e[0]) != side(e[1])
            fu = any(cross(e) for e in used); fn = any(cross(e) for e in unused)
            assert fu or fn, 'cut path without crossing edge'
            if fu: forced_un.add(idx)
            if fn: forced_used.add(idx)
    E11 = sum(1 for i, j in HE if i in A1 and j in B1); E22 = sum(1 for i, j in HE if i not in A1 and j not in B1)
    Cross = sum(1 for i, j in HE if (i in A1) != (j in B1))
    assert X >= Cross
    assert len(R) <= a + t * (E11 + X) and (len(rows) - len(R)) <= (k - a) + t * (E22 + X)
    # matchings of G respecting the split  <->  matchings of H respecting forced states
    for mh in MH:
        respects_G = True
        for idx, (used, unused) in P.items():
            st = used if idx in mh else unused
            if any(side(e[0]) != side(e[1]) for e in st): respects_G = False; break
        respects_forced = forced_used <= mh and not (forced_un & mh)
        assert (not respects_G) or respects_forced
    for S, T in ((A1, B1), (A1, set(range(k)) - B1), (set(range(k)) - A1, B1)):
        e = sum(1 for i, j in HE if i in S and j in T)
        assert abs(e - d * len(S) * len(T) / k) <= lam * math.sqrt(len(S) * (1 - len(S) / k) * len(T) * (1 - len(T) / k)) + 1e-9
    return X, Cross

for (k, d, t, trials) in ((5, 3, 1, 150), (6, 3, 2, 150), (7, 4, 1, 100)):
    HE = random_regular_bipartite(k, d, rng); MH = H_matchings(k, HE)
    B = np.zeros((k, k))
    for i, j in HE: B[i, j] = 1
    lam = np.linalg.svd(B, compute_uv=False)[1]
    rows, cols, E, P = subdivide(k, HE, t); N = len(rows)
    for tr in range(trials):
        sigma = rng.randint(1, N - 1)
        if tr % 2 == 0:
            R = rng.sample(rows, sigma); Cs = rng.sample(cols, sigma)
        else:  # structured: whole uncut paths on side 1, then pad with random internal vertices
            A1 = set(rng.sample(range(k), rng.randint(0, k))); B1 = set(rng.sample(range(k), len(A1)))
            R = [('u', i) for i in A1]; Cs = [('v', j) for j in B1]
            for idx, (i, j) in enumerate(HE):
                if i in A1 and j in B1: R += [('r', idx, s) for s in range(t)]; Cs += [('c', idx, s) for s in range(t)]
            extra = rng.randint(0, t * k)
            restR = [r for r in rows if r not in set(R) and r[0] == 'r']; restC = [c for c in cols if c not in set(Cs) and c[0] == 'c']
            extra = min(extra, len(restR), len(restC)); R += rng.sample(restR, extra); Cs += rng.sample(restC, extra)
        split_check(k, d, HE, t, R, Cs, MH, lam)
    ok(f'(b) H random {d}-regular on {k}+{k} (lambda={lam:.3f}), t={t}: {trials} splits, cut-path lemma and all inequalities hold')

# (c) exact beta for tiny G
def exact_beta(k, HE, t):
    rows, cols, E, P = subdivide(k, HE, t); N = len(rows)
    MH = H_matchings(k, HE)
    def Gm(mh):
        out = set()
        for idx, (used, unused) in P.items(): out |= set(used if idx in mh else unused)
        return out
    GMs = [Gm(m) for m in MH]
    lo, hi = N / 3, 2 * N / 3
    best = 0
    # max |S| over sets S of matchings admitting a balanced split closed under all M in S
    def feasible(S):
        par = {}
        def f(x):
            while par.setdefault(x, x) != x: x = par[x]
            return x
        for v in rows + cols: par[v] = v
        for s in S:
            for r, c in GMs[s]: par[f(r)] = f(c)
        comp = {}
        for r in rows: comp[f(r)] = comp.get(f(r), 0) + 1
        sums = {0}
        for sz in comp.values(): sums |= {x + sz for x in sums}
        return any(lo < x <= hi for x in sums)
    m = len(MH)
    for size in range(m, 0, -1):
        for S in itertools.combinations(range(m), size):
            if feasible(S): return m, size, N
    return m, 0, N

for name, k, HE, t in (('K33', 3, [(i, j) for i in range(3) for j in range(3)], 1),
                       ('K33', 3, [(i, j) for i in range(3) for j in range(3)], 2),
                       ('K44-PM', 4, [(i, j) for i in range(4) for j in range(4) if i != j], 1)):
    m, best, N = exact_beta(k, HE, t)
    ok(f'(c) {name}, t={t}: N={N}, pm={m}, max matchings in one balanced rectangle={best}, beta={m}/{best}={m/best:.3f}')
print(f'ALL PASS ({npass} checks)')
