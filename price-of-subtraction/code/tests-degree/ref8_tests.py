
# ref8_tests.py -- tests of prop:rigid and of the Boolean barrier (self-contained, numpy only).
# Comments inside are in French.
import itertools, numpy as np
rng = np.random.default_rng(8)

def nu(X):
    n = X.shape[0]
    return max(sum(X[i, p[i]] for i in range(n)) for p in itertools.permutations(range(n)))
def fmax(W):
    n = W.shape[0]
    return max(sum(W[i, p[i]] for i in range(n)) for p in itertools.permutations(range(n)))
def all_graphs(n):
    for b in range(2**(n*n)):
        yield np.array([(b >> k) & 1 for k in range(n*n)]).reshape(n, n)

print("=== T1 : rigidite de nu (m_sortie=(1;1) decoule de l'exactitude sur 0/1 seule) ===")
for n in (2, 3):
    bad = 0; cnt = 0
    for X in all_graphs(n):
        v = nu(X)
        for i in range(n):
            if X[i].sum() == 0:
                Y = X.copy(); Y[i] = 1; cnt += 1; bad += (nu(Y) != v + 1)
            if X[:, i].sum() == 0:
                Y = X.copy(); Y[:, i] = 1; cnt += 1; bad += (nu(Y) != v + 1)
    print(f"n={n}: {cnt} remplissages de ligne/colonne vide, violations nu(G+ligne)=nu(G)+1 : {bad}")

print("\n=== T2 : fonctions {0,1} vs relations de rigidite (Prop. 8), n=2,3 exhaustif ===")
def rigid_ok(theta, n, r, s, graphs):
    # conditions necessaires : theta(vide)=0 ; remplissage ligne i vide -> +r_i ; colonne j vide -> +s_j
    key = lambda X: X.tobytes()
    T = {key(X): theta(X) for X in graphs}
    if T[key(np.zeros((n, n), int))] != 0: return False
    for X in graphs:
        for i in range(n):
            if X[i].sum() == 0:
                Y = X.copy(); Y[i] = 1
                if T[key(Y)] != T[key(X)] + r[i]: return False
            if X[:, i].sum() == 0:
                Y = X.copy(); Y[:, i] = 1
                if T[key(Y)] != T[key(X)] + s[i]: return False
    return True
for n in (2, 3):
    graphs = list(all_graphs(n))
    ms = [(np.zeros(n, int), np.zeros(n, int))] + [(np.eye(n, dtype=int)[i], np.eye(n, dtype=int)[j]) for i in range(n) for j in range(n)]
    cands = {}
    for k in range(1, n+1):
        cands[f"[nu>={k}]"] = (lambda k: (lambda X: int(nu(X) >= k)))(k)
    cands["u=[G non vide]"] = lambda X: int(X.sum() > 0)
    for (i, j) in [(0, 0), (0, 1)]:
        cands[f"neg x_{i}{j} sur G non vide (0 sur vide)"] = (lambda i, j: (lambda X: int(X.sum() > 0 and X[i, j] == 0)))(i, j)
    cands["x_00 (controle positif)"] = lambda X: int(X[0, 0])
    for name, th in cands.items():
        ok = [m for m in ms if rigid_ok(th, n, m[0], m[1], graphs)]
        print(f"n={n} {name:40s} bidegres admissibles : {len(ok)}")

print("\n=== T3 : degre minimal d'une porte de bidegre 0 non nulle = 4 ===")
# forme v entiere a sommes de lignes/colonnes nulles, v != 0 : l1(v) >= 4 ; verifie n=3, entrees dans {-1,0,1}
best = 99
for vals in itertools.product((-1, 0, 1), repeat=9):
    v = np.array(vals).reshape(3, 3)
    if v.any() and not v.sum(0).any() and not v.sum(1).any():
        best = min(best, np.abs(v).sum())
print("min l1 d'une forme non nulle de bidegre 0 (n=3, coeffs dans {-1,0,1}) :", best)

print("\n=== T4 : borne d'architecture 'somme de portes {0,1}' : Delta >= n + 4*floor(n/2) ===")
for n in range(2, 7):
    a = n // 2; A = list(range(a)); sigma = list(range(n)); B = [j for j in range(n) if j not in [sigma[i] for i in A]]
    X = np.zeros((n, n), int)
    for i in A:
        for j in B: X[i, j] = 1
    ok = all((X[i].sum() == 0) or (X[:, sigma[i]].sum() == 0) for i in range(n))
    print(f"n={n}: graphe A x B, |A|={a}, toutes portes arete vides={ok}, nu={nu(X)} -> au moins {nu(X)} portes bidegre 0 (deg>=4) ; Delta >= {n + 4*nu(X)} (3n={3*n})")

print("\n=== T5 : construction graduee explicite, exacte sur {0,1}^(n x n), n=2,3 ===")
class G:
    cnt = 0
    def __init__(s, val, deg, r, c):
        s.val, s.deg, s.r, s.c = val, deg, np.array(r), np.array(c); G.cnt += 1
    def __add__(a, b): return G(a.val + b.val, a.deg + b.deg, a.r + b.r, a.c + b.c)
    def __neg__(a): return G(-a.val, a.deg, -a.r, -a.c)
    def __sub__(a, b): return a + (-b)
def gmax(*args):
    for x in args[1:]:
        assert (x.r == args[0].r).all() and (x.c == args[0].c).all(), "max de bidegres differents"
    return G(np.max([x.val for x in args], 0), max(x.deg for x in args), args[0].r, args[0].c)
def gmin(*args): return -gmax(*[-x for x in args])
def build(Xb, n, F_patterns):
    # Xb : lot d'entrees (B,n,n), reelles
    e = np.eye(n, dtype=int)
    w = [[G(Xb[:, i, j], 1, e[i], e[j]) for j in range(n)] for i in range(n)]
    W = {}
    for i in range(1, n):
        for j in range(1, n):
            W[(i, j)] = w[i][j] - w[i][0] - w[0][j] + w[0][0]       # bidegre 0, degre 4
    keys = sorted(W)
    absW = {k: gmax(W[k], -W[k]) for k in keys}
    s = gmax(*absW.values())
    h = gmax(*[gmin(absW[k], s - absW[k]) for k in keys])
    t = s - h                                                    # unite relative, bidegre 0
    zero = t - t
    def mult(k, x):
        out = zero
        for _ in range(abs(k)): out = out + (x if k > 0 else -x)
        return out
    def geq(k, v):   # t*[W_k >= v t]
        if v <= -2: return t
        if v >= 3: return zero
        return gmin(t, gmax(zero, W[k] - mult(v - 1, t)))
    def eq(k, v): return gmin(geq(k, v), t - geq(k, v + 1))
    eqc = {(k, v): eq(k, v) for k in keys for v in range(-2, 3)}
    total = None
    for kk in range(1, n + 1):
        pats = F_patterns[kk]
        terms = [gmin(*[eqc[(k, p[idx])] for idx, k in enumerate(keys)]) for p in pats]
        Tk = gmax(*terms) if terms else zero
        total = Tk if total is None else total + Tk
    diag = w[0][0]
    for i in range(1, n): diag = diag + w[i][i]
    return diag + total
for n in (2, 3):
    G.cnt = 0
    keys = [(i, j) for i in range(1, n) for j in range(1, n)]
    F_patterns = {kk: [] for kk in range(1, n + 1)}
    for p in itertools.product(range(-2, 3), repeat=len(keys)):
        P = np.zeros((n, n), int)
        for idx, k in enumerate(keys): P[k] = p[idx]
        Fv = fmax(P) - np.trace(P)
        for kk in range(1, n + 1):
            if Fv >= kk: F_patterns[kk].append(p)
    graphs = np.array(list(all_graphs(n)))
    out = build(graphs.astype(float), n, F_patterns)
    nus = np.array([nu(X) for X in graphs])
    print(f"n={n}: portes={G.cnt}, Delta (degre formel)={out.deg}, bidegre sortie=({out.r.tolist()};{out.c.tolist()}), "
          f"erreurs C(1_G)!=nu(G) sur {len(graphs)} graphes : {int((np.abs(out.val - nus) > 1e-9).sum())}")
    a = rng.normal(size=(len(graphs), n)); b = rng.normal(size=(len(graphs), n))
    out2 = build(graphs + a[:, :, None] + b[:, None, :], n, F_patterns)
    cov = np.abs(out2.val - (out.val + a.sum(1) + b.sum(1))).max()
    print(f"      covariance C(1_G + a+b) - C(1_G) - Sa - Sb : ecart max {cov:.2e}")
    # exact sur R ? (non attendu)
    Wr = rng.normal(size=(200, n, n))
    outr = build(Wr, n, F_patterns)
    print(f"      (controle) exact sur R^(n x n) ? ecart max sur 200 points gaussiens : {np.abs(outr.val - np.array([fmax(x) for x in Wr])).max():.3f}")
