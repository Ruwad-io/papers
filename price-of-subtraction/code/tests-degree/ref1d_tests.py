# ref1d_tests.py -- independent checks of prop:diffopt (exact arithmetic, Fraction / integers).
# Self-contained. Comments inside are in French.
from fractions import Fraction as F
from itertools import combinations, product
import random, json

# ---------- 1. Circuits : C_k (version PROP-6) et H_k (variante 1 negation / repli) ----------
def build(k, variant):
    G = []  # (op, args)
    def add(op, *a): G.append((op, a)); return len(G) - 1
    w = [add('in', i) for i in range(k + 1)]
    g = w[0]
    for i in range(1, k + 1):
        c = w[i]
        nc = add('neg', c); x = add('add', g, nc)          # g - c
        ng = add('neg', g); y = add('add', c, ng)          # c - g
        m = add('max', x, y)                                # |g - c|
        if variant == 'C':
            nm = add('neg', m); g = add('add', c, nm)       # c - |g - c|
        else:
            g = m                                           # |g - c|
    return G, g

def stats(G):
    deg, nd = [], []
    for op, a in G:
        if op == 'in': deg.append(1); nd.append(0)
        elif op == 'neg': deg.append(deg[a[0]]); nd.append(nd[a[0]] + 1)
        elif op == 'add': deg.append(deg[a[0]] + deg[a[1]]); nd.append(max(nd[a[0]], nd[a[1]]))
        else: deg.append(max(deg[j] for j in a)); nd.append(max(nd[j] for j in a))
    return len(G), sum(1 for op, _ in G if op != 'in'), max(deg), max(nd)

def ev(G, out, w):
    v = []
    for op, a in G:
        if op == 'in': v.append(w[a[0]])
        elif op == 'neg': v.append(-v[a[0]])
        elif op == 'add': v.append(v[a[0]] + v[a[1]])
        else: v.append(max(v[j] for j in a))
    return v[out]

def line(k, t): return [F(t)] + [F(2 ** (k - i)) for i in range(1, k + 1)]

def slopes_on_line(G, out, k, lo, hi):
    # pentes sur chaque intervalle [j, j+1] (les cassures sont entieres ; verifie par le milieu)
    s = []
    for j in range(lo, hi):
        a, m, b = ev(G, out, line(k, j)), ev(G, out, line(k, F(2 * j + 1, 2))), ev(G, out, line(k, j + 1))
        assert m == (a + b) / 2, "non affine sur un intervalle unite"
        s.append(b - a)
    return s

def breaks(s): return sum(1 for i in range(len(s) - 1) if s[i] != s[i + 1])

# ---------- 2. Programme entier 1D : degres minimaux en w1 le long de la droite ----------
def min_line_degrees(phi):
    # b' croissante, entiere >= 0 ; a' = b' + phi' croissante >= 0. Solution gloutonne minimale point par point.
    b = [max(0, -phi[0])]
    for j in range(1, len(phi)):
        b.append(max(b[-1], b[-1] + phi[j - 1] - phi[j], -phi[j]))
    a = [b[j] + phi[j] for j in range(len(phi))]
    return max(a), max(b)

def brute_line(phi, Dmax):
    best = None
    n = len(phi)
    def rec(j, prevb, preva, mb, ma):
        nonlocal best
        if j == n:
            if best is None or ma + mb < best[0]: best = (ma + mb, ma, mb)
            return
        for bj in range(prevb, Dmax + 1):
            aj = bj + phi[j]
            if aj < max(preva, 0): continue
            if aj > Dmax: break
            rec(j + 1, bj, aj, max(mb, bj), max(ma, aj))
    rec(0, 0, -10 ** 9, 0, 0)
    return best

# ---------- 3. Recherche exhaustive en degre total (k = 1) et restreinte (k = 2) ----------
def monos(N, D):
    return [a for a in product(range(D + 1), repeat=N) if sum(a) <= D]

def trop(S, W):  # valeurs de max_{a in S} <a,w> sur les points W
    return [max(sum(x * y for x, y in zip(a, w)) for a in S) for w in W]

def search(k, DA, DB, maxB, W):
    G, out = build(k, 'C')
    gv = [ev(G, out, w) for w in W]
    N = k + 1
    candA = monos(N, DA)
    MA = [[sum(x * y for x, y in zip(a, w)) for w in W] for a in candA]
    best = None
    for r in range(1, maxB + 1):
        for SB in combinations(monos(N, DB), r):
            bv = trop(SB, W)
            target = [g + b for g, b in zip(gv, bv)]
            SA = [i for i, row in enumerate(MA) if all(x <= t for x, t in zip(row, target))]
            if not SA: continue
            av = [max(MA[i][p] for i in SA) for p in range(len(W))]
            if av == target:
                dA = max(sum(candA[i]) for i in SA)   # degre de l'ensemble canonique (majorant)
                # degre minimal de A : sommets seulement ; on retire les monomes inutiles gloutonnement
                keep = list(SA)
                for i in sorted(SA, key=lambda i: -sum(candA[i])):
                    trial = [j for j in keep if j != i]
                    if trial and [max(MA[j][p] for j in trial) for p in range(len(W))] == target: keep = trial
                dA = max(sum(candA[i]) for i in keep)
                dB = max(sum(a) for a in SB)
                cand = (dA + dB, dA, dB, [candA[i] for i in keep], list(SB))
                if best is None or cand[0] < best[0]: best = cand
    return best

def testpoints(N, n, seed):
    rnd = random.Random(seed)
    W = [tuple(rnd.randint(-30, 30) for _ in range(N)) for _ in range(n)]
    # + points de la droite de la preuve (k=N-1)
    return W

# ---------- 4. Conversion naive porte par porte (degres totaux) ----------
def naive(G, out):
    P = []  # (A, B) : ensembles d'exposants (None = 0 fonction nulle)
    N = sum(1 for op, _ in G if op == 'in')
    Z = frozenset([tuple([0] * N)])
    def plus(X, Y): return frozenset(tuple(p + q for p, q in zip(x, y)) for x in X for y in Y)
    for op, a in G:
        if op == 'in':
            e = [0] * N; e[a[0]] = 1; P.append((frozenset([tuple(e)]), Z))
        elif op == 'neg': A, B = P[a[0]]; P.append((B, A))
        elif op == 'add': (A1, B1), (A2, B2) = P[a[0]], P[a[1]]; P.append((plus(A1, A2), plus(B1, B2)))
        else:
            (A1, B1), (A2, B2) = P[a[0]], P[a[1]]
            P.append((plus(A1, B2) | plus(A2, B1), plus(B1, B2)))
    A, B = P[out]
    return A, B

res = {}
for k in range(1, 9):
    for var in ('C', 'H'):
        G, out = build(k, var)
        nodes, ops, Delta, d = stats(G)
        s_in = slopes_on_line(G, out, k, 0, 2 ** k)
        s_all = slopes_on_line(G, out, k, -3, 2 ** k + 3)
        dA, dB = min_line_degrees(s_in)
        res[f"{var}{k}"] = dict(noeuds_avec_entrees=nodes, portes_sans_entrees=ops, deg_formel=Delta, prof_neg=d,
                                pentes_pm1=set(s_in) <= {1, -1}, cassures_0_2k=breaks(s_in),
                                morceaux_droite_entiere=breaks(s_all) + 1,
                                min_degw1_A=dA, min_degw1_B=dB, min_somme=dA + dB, borne_prop6=2 ** k - 1)
for k in range(1, 4):
    G, out = build(k, 'C')
    s_in = slopes_on_line(G, out, k, 0, 2 ** k)
    res[f"brute_line_C{k}"] = brute_line(s_in, 2 ** (k + 1) + 1)
for k in range(1, 5):
    G, out = build(k, 'C')
    A, B = naive(G, out)
    res[f"naive_C{k}"] = dict(degtot_A=max(map(sum, A)), degtot_B=max(map(sum, B)),
                              degw1_A=max(a[0] for a in A), degw1_B=max(b[0] for b in B))
# k = 1 exhaustif en degre total (S_B quelconque dans |a|<=3, S_A canonique |a|<=4)
W1 = testpoints(2, 300, 1)
res["exhaustif_k1"] = search(1, 4, 3, 10, W1)
# k = 2 : S_B de taille <= 3 dans |a|<=4, S_A dans |a|<=5
W2 = testpoints(3, 150, 2)
res["restreint_k2"] = search(2, 5, 4, 3, W2)
for key, v in res.items(): print(key, v)

# ---------- 5. Variante « largeur » : m dents par niveau (distance au plus proche c_j) ----------
# niveau : z' = min_j |z - c_j| = -max_j( -max(z - c_j, c_j - z) ) ; variables c_{i,j} distinctes.
def build_width(k, m):
    G = []
    def add(op, *a): G.append((op, a)); return len(G) - 1
    z = add('in', 0); idx = 1; cs = []
    for i in range(k):
        nz = add('neg', z); negs = []
        for j in range(m):
            c = add('in', idx); idx += 1; cs.append(c)
            x = add('add', z, add('neg', c)); y = add('add', c, nz)
            negs.append(add('neg', add('max', x, y)))
        u = add('max', *negs); z = add('neg', u)
    return G, z, idx

def width_point(k, m, t):
    w = [F(t)]; R = F((2 * m) ** k)
    for i in range(k):
        dlt = R / (2 * m)
        w += [(2 * j + 1) * dlt for j in range(m)]
        R = dlt
    return w

for (k, m) in [(1, 2), (2, 2), (2, 3), (3, 2), (3, 3), (4, 2)]:
    G, out, N = build_width(k, m)
    nodes, ops, Delta, d = stats(G)
    L = (2 * m) ** k
    vals = [ev(G, out, width_point(k, m, F(j, 2))) for j in range(0, 2 * L + 1)]  # pas 1/2
    sl = [vals[j + 1] - vals[j] for j in range(2 * L)]
    nb = sum(1 for j in range(len(sl) - 1) if sl[j] != sl[j + 1])
    print(f"largeur k={k} m={m}: variables={N} noeuds={nodes} deg_formel={Delta} prof_neg={d} "
          f"cassures_sur_]0,{L}[={nb} (attendu (2m)^k-1={L-1}) => degA+degB >= {nb}")
