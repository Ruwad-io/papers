"""Tube de Lorenz r=18 autour de Gamma+ : maillage commun a sommets dyadiques, faces P2 par LP (flottant),
puis verification en arithmetique rationnelle exacte (Fractions).

Usage :  python lorenz_exact.py lp <face>      -> face_<face>.npz   (face dans u+, u-, s+, s-)
         python lorenz_exact.py exact <face>   -> exact_<face>.json (transversalite (L) et signes au bord de zone)
         python lorenz_exact.py global         -> exact_global.json (orientation, tranches (T), segments (S))
"""
import sys, json, time
from fractions import Fraction as F
from itertools import product
from math import factorial
import numpy as np
import scipy.sparse as sps
from scipy.optimize import linprog
import lorenz3d as L

PSLABS = 100
BITS = 24
ALPH = np.array([-19, -13, -6, 6, 13, 19]) / 64.0       # le long de la direction instable (dyadiques)
BET = np.array([-6, -5, -3, 3, 5, 6]) / 64.0            # le long de la direction stable (dyadiques)
# face : (axe, cellules [c0, c1), ligne interieure, ligne exterieure, epsilon)
FACES = {'u+': (0, 3, 5, 3, 5, +1), 'u-': (0, 0, 2, 2, 0, +1), 's+': (1, 3, 5, 3, 5, -1), 's-': (1, 0, 2, 2, 0, -1)}
PAIRS = L._PAIRS
QBITS = 30                                               # arrondi des degres de liberte


def build(p=PSLABS):
    fr = L.frames(p)
    rnd = lambda A: np.round(A * 2 ** BITS) / 2 ** BITS
    fr2 = dict(fr, O=rnd(fr['O']), EU=rnd(fr['EU']), ES=rnd(fr['ES']))
    P, tets, quad, dims = L.mesh(fr2, ALPH, BET)         # sommes exactes en double (dyadiques courts)
    return fr2, P, tets, quad, dims


def lp_face(name, eta=0.1, time_limit=900, p=PSLABS, mu=0.0, save=True):
    """mu : multiplicateur fixe (relaxation de type Farkas / valeur propre) : eps*grad(g).V - mu*g >= delta sur la zone."""
    axis, c0, c1, inner, outer, eps = FACES[name]
    fr, P, tets, quad, dims = build(p)
    p, na, nb = dims
    nv = p * na * nb
    line = (lambda v: (v // nb) % na) if axis == 0 else (lambda v: v % nb)
    zone = (quad[:, 1 + axis] >= c0) & (quad[:, 1 + axis] < c1)
    tz = tets[zone]
    coef = eps * L.p2_rows(P, tz)                        # (nz,20,10)
    if mu:
        lat = L._L3; Phi = np.concatenate([lat * (2 * lat - 1), np.stack([4 * lat[:, a] * lat[:, b] for a, b in PAIRS], axis=1)], axis=1)
        coef = coef - mu * (L._C3INV @ Phi)[None]         # coefficients de Bernstein (degre 3) de g
    ed = np.sort(np.stack([tz[:, [a, b]] for a, b in PAIRS], axis=1), axis=2)
    key = ed[:, :, 0].astype(np.int64) * nv + ed[:, :, 1]
    uk, inv = np.unique(key.ravel(), return_inverse=True)
    vs = np.unique(tz.ravel()); vmap = np.full(nv, -1); vmap[vs] = np.arange(len(vs))
    n = len(vs) + len(uk)
    dof = np.concatenate([vmap[tz], len(vs) + inv.reshape(-1, 6)], axis=1)
    nr = coef.shape[0] * 20
    A1 = sps.csr_matrix((-coef.ravel(), (np.repeat(np.arange(nr), 10), np.repeat(dof[:, None, :], 20, axis=1).ravel())), shape=(nr, n))
    lo_b = np.full(n, -1.0); hi_b = np.full(n, 1.0)
    lv = line(vs)
    hi_b[np.nonzero(lv == inner)[0]] = -eta
    lo_b[np.nonzero(lv == outer)[0]] = eta
    e0, e1 = uk // nv, uk % nv
    r2, c2, d2, rhs2 = [], [], [], []
    for side, sgn in ((inner, 1.0), (outer, -1.0)):      # coefficient de Bernstein d'arete : 2 g_m - (g_v+g_w)/2
        for j in np.nonzero((line(e0) == side) & (line(e1) == side))[0]:
            r = len(rhs2)
            r2 += [r, r, r]; c2 += [len(vs) + j, vmap[e0[j]], vmap[e1[j]]]; d2 += [2 * sgn, -0.5 * sgn, -0.5 * sgn]; rhs2.append(-eta)
    A2 = sps.csr_matrix((d2, (r2, c2)), shape=(len(rhs2), n))
    A = sps.vstack([sps.hstack([A1, np.ones((nr, 1))]), sps.hstack([A2, np.zeros((len(rhs2), 1))])]).tocsr()
    b = np.concatenate([np.zeros(nr), rhs2])
    cost = np.zeros(n + 1); cost[-1] = -1
    t0 = time.time()
    res = linprog(cost, A_ub=A, b_ub=b, bounds=list(zip(lo_b, hi_b)) + [(None, 5.0)], method='highs-ipm', options={'time_limit': time_limit})
    info = dict(face=name, p=p, mu=mu, lignes=int(A.shape[0]), inconnues=int(n), statut=int(res.status), t=round(time.time() - t0, 1),
                delta=None if res.x is None else float(res.x[-1]))
    print(info, flush=True)
    if res.x is not None and save:
        np.savez(f'face_{name}.npz', tz=tz, vs=vs, e0=e0, e1=e1, x=res.x[:-1], delta=res.x[-1])
    if save: json.dump(info, open(f'lp_{name}.json', 'w'))
    return info


# ---------------- partie exacte ----------------
B3 = [b for b in product(range(4), repeat=4) if sum(b) == 3]
LAT = [[F(k, 3) for k in b] for b in B3]


def inv_exact(M):
    n = len(M); A = [list(r) + [F(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        pv = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[pv] = A[pv], A[c]
        d = A[c][c]; A[c] = [a / d for a in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return [r[n:] for r in A]


def c3inv_exact():
    C = []
    for l in LAT:
        row = []
        for b in B3:
            m = F(6, factorial(b[0]) * factorial(b[1]) * factorial(b[2]) * factorial(b[3]))
            for k in range(4):
                m *= l[k] ** b[k]
            row.append(m)
        C.append(row)
    return inv_exact(C)


def Vq(x):
    return (10 * (x[1] - x[0]), x[0] * (18 - x[2]) - x[1], x[0] * x[1] - F(8, 3) * x[2])


def bary_grads(X):
    """Gradients barycentriques exacts d'un tetraedre (4 lignes de 3) et determinant."""
    T = [[X[v][d] - X[0][d] for v in (1, 2, 3)] for d in range(3)]     # colonnes = aretes
    det = (T[0][0] * (T[1][1] * T[2][2] - T[1][2] * T[2][1]) - T[0][1] * (T[1][0] * T[2][2] - T[1][2] * T[2][0])
           + T[0][2] * (T[1][0] * T[2][1] - T[1][1] * T[2][0]))
    Gi = inv_exact(T)                                                   # lignes = grad lambda_1..3
    g0 = [-(Gi[0][d] + Gi[1][d] + Gi[2][d]) for d in range(3)]
    return [g0] + Gi, det


def exact_face(name):
    axis, c0, c1, inner, outer, eps = FACES[name]
    fr, P, tets, quad, dims = build()
    p, na, nb = dims
    line = (lambda v: (v // nb) % na) if axis == 0 else (lambda v: v % nb)
    d = np.load(f'face_{name}.npz')
    tz, vs, e0, e1, x = d['tz'], d['vs'], d['e0'], d['e1'], d['x']
    q = lambda t: F(int(round(float(t) * 2 ** QBITS)), 2 ** QBITS)
    gv = {int(v): q(x[i]) for i, v in enumerate(vs)}
    ge = {(int(a), int(b)): q(x[len(vs) + i]) for i, (a, b) in enumerate(zip(e0, e1))}
    Pq = {int(v): tuple(F(float(c)) for c in P[v]) for v in vs}         # doubles dyadiques -> rationnels exacts
    CI = c3inv_exact()
    # signes au bord de la zone (coefficients de Bernstein de g sur les surfaces interieure et exterieure)
    smin_in = min([-gv[v] for v in gv if line(v) == inner] + [-(2 * ge[e] - (gv[e[0]] + gv[e[1]]) / 2) for e in ge if line(e[0]) == inner and line(e[1]) == inner])
    smin_out = min([gv[v] for v in gv if line(v) == outer] + [(2 * ge[e] - (gv[e[0]] + gv[e[1]]) / 2) for e in ge if line(e[0]) == outer and line(e[1]) == outer])
    mn = None; nbad = 0; t0 = time.time()
    for tet in tz:
        tet = [int(v) for v in tet]
        X = [Pq[v] for v in tet]
        G, det = bary_grads(X)
        gV = [gv[v] for v in tet]
        gE = {}
        for (a, b) in PAIRS:
            gE[(a, b)] = gE[(b, a)] = ge[(min(tet[a], tet[b]), max(tet[a], tet[b]))]
        vals = []
        for l in LAT:
            xn = tuple(sum(l[v] * X[v][dd] for v in range(4)) for dd in range(3))
            V = Vq(xn)
            s = F(0)
            for v in range(4):
                dg = gV[v] * (4 * l[v] - 1) + 4 * sum(gE[(v, w)] * l[w] for w in range(4) if w != v)
                s += dg * (G[v][0] * V[0] + G[v][1] * V[1] + G[v][2] * V[2])
            vals.append(s)
        for row in CI:
            c = eps * sum(a * b for a, b in zip(row, vals) if a != 0)
            if mn is None or c < mn: mn = c
            if c <= 0: nbad += 1
    out = dict(face=name, tetraedres=int(len(tz)), coefficients=int(len(tz) * 20), coefficients_non_positifs=nbad, marge_min=float(mn),
               signe_interieur_min=float(smin_in), signe_exterieur_min=float(smin_out),
               ok=bool(nbad == 0 and smin_in > 0 and smin_out > 0), t=round(time.time() - t0, 1), delta_lp=float(d['delta']))
    print(out, flush=True); json.dump(out, open(f'exact_{name}.json', 'w'))
    return out


def exact_global():
    fr, P, tets, quad, dims = build()
    p, na, nb = dims
    Pq = [tuple(F(float(c)) for c in row) for row in P]
    cross = lambda a, b: (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])
    dot = lambda a, b: a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
    Oq = [tuple(F(float(c)) for c in r) for r in fr['O']]
    nrm = [cross(tuple(F(float(c)) for c in fr['EU'][k]), tuple(F(float(c)) for c in fr['ES'][k])) for k in range(p)]
    # sens : la normale doit pointer dans le sens du champ au point de l'orbite
    sgn = [1 if dot(nrm[k], Vq(Oq[k])) > 0 else -1 for k in range(p)]
    nrm = [tuple(sgn[k] * c for c in nrm[k]) for k in range(p)]
    def ctrl(X):                                           # 10 (ou 6) vecteurs de controle de Bernstein (degre 2) de V
        Vx = [Vq(x) for x in X]; out = list(Vx)
        for a in range(len(X)):
            for b in range(a + 1, len(X)):
                m = tuple((X[a][d] + X[b][d]) / 2 for d in range(3)); Vm = Vq(m)
                out.append(tuple(2 * Vm[d] - (Vx[a][d] + Vx[b][d]) / 2 for d in range(3)))
        return out
    # orientation
    dets = []
    for tet in tets:
        _, det = bary_grads([Pq[int(v)] for v in tet]); dets.append(det)
    npos = sum(1 for d in dets if d > 0); nneg = sum(1 for d in dets if d < 0)
    # les prismes sont coupes en 3 tetraedres (types 0,1,2) ; le type 1 est liste dans l'ordre inverse : on attend +,-,+
    par_type = [[sum(1 for i, d in enumerate(dets) if i % 3 == t and d > 0), sum(1 for i, d in enumerate(dets) if i % 3 == t and d < 0)] for t in range(3)]
    orient_ok = all(d != 0 for d in dets) and all(min(c) == 0 for c in par_type) and (par_type[0][0] > 0) == (par_type[2][0] > 0) != (par_type[1][0] > 0)
    # (S) : W_k = (n_k + n_{k+1}).x croissante sur chaque tetraedre de la couche k
    smin = None; sbad = 0
    for tet, (k, i, j) in zip(tets, quad):
        k = int(k); w = tuple(nrm[k][d] / 1 + nrm[(k + 1) % p][d] for d in range(3))
        for c in ctrl([Pq[int(v)] for v in tet]):
            val = dot(w, c)
            if smin is None or val < smin: smin = val
            if val <= 0: sbad += 1
    # (T) : n_k . V > 0 sur chaque triangle de la tranche k
    tmin = None; tbad = 0
    vid = lambda k, i, j: (k % p) * na * nb + i * nb + j
    for k in range(p):
        for i in range(na - 1):
            for j in range(nb - 1):
                for tri in (((i, j), (i + 1, j), (i + 1, j + 1)), ((i, j), (i + 1, j + 1), (i, j + 1))):
                    for c in ctrl([Pq[vid(k, *t)] for t in tri]):
                        val = dot(nrm[k], c)
                        if tmin is None or val < tmin: tmin = val
                        if val <= 0: tbad += 1
    out = dict(tranches=p, tetraedres=int(len(tets)), det_positifs=npos, det_negatifs=nneg, det_nuls=len(dets) - npos - nneg,
               S_min=float(smin), S_non_positifs=sbad, T_min=float(tmin), T_non_positifs=tbad,
               signes_par_type=par_type, orientation_ok=bool(orient_ok),
               ok=bool(orient_ok and sbad == 0 and tbad == 0))
    print(out, flush=True); json.dump(out, open('exact_global.json', 'w'))
    return out


if __name__ == '__main__':
    if sys.argv[1] == 'lp': lp_face(sys.argv[2])
    elif sys.argv[1] == 'exact': exact_face(sys.argv[2])
    else: exact_global()
