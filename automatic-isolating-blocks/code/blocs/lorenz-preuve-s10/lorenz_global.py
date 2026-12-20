"""Faces polynomiales GLOBALES pour le tube de Lorenz r=18 autour de Gamma+ (gabarit polynomial a coefficients inconnus :
les patrons de 2015, mais synthetises par programme lineaire).

Une face = UN polynome g de degre d en y = (x - CEN)/SC, defini sur tout le tube. Inconnues : ses coefficients.
Contraintes (LP) : coefficients de Bernstein (degre d+1) de eps*grad(g).V >= delta sur chaque tetraedre de la zone ;
g <= -eta du cote interieur de la zone (tout le reste du tube de ce cote), g >= eta sur la surface exterieure.
Le maillage (lorenz_exact.build, sommets dyadiques) ne sert qu'a certifier : il ne porte aucune inconnue.

Usage : python lorenz_global.py lp <face> <d>      -> global_<face>_d<d>.npy (flottant)
        python lorenz_global.py exact <face> <d>   -> exactg_<face>_d<d>.json (rationnels exacts)
"""
import sys, json, time
from fractions import Fraction as F
from itertools import product
from math import factorial
import numpy as np
from scipy.optimize import linprog
import lorenz3d as L
import lorenz_exact as E

CEN = (6, 7, 16); SC = 8; QB = 34

def monos(d):
    return [e for e in product(range(d + 1), repeat=3) if sum(e) <= d]

def lattice(n, m=4):
    B = np.array([b for b in product(range(n + 1), repeat=m) if sum(b) == n])
    lam = B / n
    C = np.array([[factorial(n) / np.prod([factorial(k) for k in b]) * np.prod(l ** b) for b in B] for l in lam])
    return B, lam, np.linalg.inv(C)

def sides(name, dims, quad, tets):
    """zone, cote interieur (tetraedres hors zone ou g doit etre < 0), triangles de la surface exterieure."""
    axis, c0, c1, inner, outer, eps = E.FACES[name]
    p, na, nb = dims
    line = (lambda v: (v // nb) % na) if axis == 0 else (lambda v: v % nb)
    cell = quad[:, 1 + axis]
    zone = (cell >= c0) & (cell < c1)
    inside = (cell < c0) if outer > inner else (cell >= c1)
    tris = set()
    for tet in tets[zone]:
        on = [int(v) for v in tet if line(int(v)) == outer]
        if len(on) == 3: tris.add(tuple(sorted(on)))
    return zone, inside, sorted(tris), eps

def lp_global(name, d, p=E.PSLABS, eta=0.05, time_limit=600):
    fr, P, tets, quad, dims = E.build(p)
    zone, inside, tris, eps = sides(name, dims, quad, tets)
    tz = tets[zone]
    Bm, lam, Cinv = lattice(d + 1)
    cen = np.array(CEN, float)
    X = np.einsum('nv,tvd->tnd', lam, P[tz])
    Y = (X - cen) / SC; Vx = L.Vv(X.reshape(-1, 3)).reshape(X.shape) / SC
    ex = monos(d)
    rows = np.empty((len(tz), len(lam), len(ex)))
    pw = [Y ** k for k in range(d + 1)]
    for m, (a, b, c) in enumerate(ex):
        g = np.zeros(X.shape[:2])
        if a: g += a * pw[a - 1][..., 0] * pw[b][..., 1] * pw[c][..., 2] * Vx[..., 0]
        if b: g += b * pw[a][..., 0] * pw[b - 1][..., 1] * pw[c][..., 2] * Vx[..., 1]
        if c: g += c * pw[a][..., 0] * pw[b][..., 1] * pw[c - 1][..., 2] * Vx[..., 2]
        rows[:, :, m] = g
    A1 = eps * np.einsum('bn,tnm->tbm', Cinv, rows).reshape(-1, len(ex))
    def bern_g(simplices, m):                                  # coefficients de Bernstein (degre d) de chaque monome sur des simplexes
        Bq, lq, Ci = lattice(d, m)
        Xs = np.einsum('nv,tvd->tnd', lq, P[simplices]); Ys = (Xs - cen) / SC
        vals = np.stack([Ys[..., 0] ** a * Ys[..., 1] ** b * Ys[..., 2] ** c for a, b, c in ex], axis=-1)
        return np.einsum('bn,tnm->tbm', Ci, vals).reshape(-1, len(ex))
    Gin = bern_g(tets[inside], 4); Gout = bern_g(np.array(tris), 3)
    n = len(ex)
    A = np.vstack([np.hstack([-A1, np.ones((len(A1), 1))]), np.hstack([Gin, np.zeros((len(Gin), 1))]), np.hstack([-Gout, np.zeros((len(Gout), 1))])])
    b = np.concatenate([np.zeros(len(A1)), -eta * np.ones(len(Gin) + len(Gout))])
    cost = np.zeros(n + 1); cost[-1] = -1
    t0 = time.time()
    res = linprog(cost, A_ub=A, b_ub=b, bounds=[(-50, 50)] * n + [(None, 2.0)], method='highs', options={'time_limit': time_limit})
    out = dict(face=name, degre=d, coefficients=n, lignes=int(A.shape[0]), statut=int(res.status), t=round(time.time() - t0, 1),
               delta=None if res.x is None else float(res.x[-1]))
    print(out, flush=True); json.dump(out, open(f'lpg_{name}_d{d}.json', 'w'))
    if res.x is not None: np.save(f'global_{name}_d{d}.npy', res.x[:-1])
    return out

# ---------------- verification exacte ----------------
def lattice_q(n, m):
    B = [b for b in product(range(n + 1), repeat=m) if sum(b) == n]
    lam = [[F(k, n) for k in b] for b in B]
    C = []
    for l in lam:
        row = []
        for b in B:
            c = F(factorial(n))
            for k in range(m):
                c = c / factorial(b[k]) * l[k] ** b[k]
            row.append(c)
        C.append(row)
    return lam, E.inv_exact(C)

def exact_global_face(name, d):
    fr, P, tets, quad, dims = E.build()
    zone, inside, tris, eps = sides(name, dims, quad, tets)
    co = np.load(f'global_{name}_d{d}.npy'); ex = monos(d)
    cq = [F(int(round(float(c) * 2 ** QB)), 2 ** QB) for c in co]
    Pq = {}
    def pt(v):
        v = int(v)
        if v not in Pq: Pq[v] = tuple((F(float(P[v][k])) - CEN[k]) / SC for k in range(3))   # coordonnee y exacte
        return Pq[v]
    def powers(y):
        return [[F(1)] + [y[k] ** e for e in range(1, d + 1)] for k in range(3)]
    def g_and_lie(y):
        pw = powers(y)
        x = tuple(y[k] * SC + CEN[k] for k in range(3)); V = E.Vq(x)
        s = F(0)
        for c, (a, b, e) in zip(cq, ex):
            if c == 0: continue
            t = F(0)
            if a: t += a * pw[0][a - 1] * pw[1][b] * pw[2][e] * V[0]
            if b: t += b * pw[0][a] * pw[1][b - 1] * pw[2][e] * V[1]
            if e: t += e * pw[0][a] * pw[1][b] * pw[2][e - 1] * V[2]
            s += c * t
        return s / SC
    def g_val(y):
        pw = powers(y)
        return sum(c * pw[0][a] * pw[1][b] * pw[2][e] for c, (a, b, e) in zip(cq, ex))
    def bern_min(simplex, lam, Ci, fun, sign):
        Y = [pt(v) for v in simplex]
        vals = [fun(tuple(sum(l[v] * Y[v][k] for v in range(len(Y))) for k in range(3))) for l in lam]
        return min(sign * sum(a * b for a, b in zip(row, vals) if a != 0) for row in Ci)
    t0 = time.time()
    lam1, C1 = lattice_q(d + 1, 4)
    mL = min(bern_min(tet, lam1, C1, g_and_lie, eps) for tet in tets[zone])
    tL = time.time() - t0
    lam0, C0 = lattice_q(d, 4)
    mI = min(bern_min(tet, lam0, C0, g_val, -1) for tet in tets[inside])
    lam2, C2 = lattice_q(d, 3)
    mO = min(bern_min(tri, lam2, C2, g_val, +1) for tri in tris)
    out = dict(face=name, degre=d, tetraedres_zone=int(zone.sum()), coefficients_L=int(zone.sum()) * len(lam1), marge_L=float(mL),
               tetraedres_interieurs=int(inside.sum()), marge_signe_interieur=float(mI), triangles_exterieurs=len(tris), marge_signe_exterieur=float(mO),
               ok=bool(mL > 0 and mI > 0 and mO > 0), t_L=round(tL, 1), t=round(time.time() - t0, 1))
    print(out, flush=True); json.dump(out, open(f'exactg_{name}_d{d}.json', 'w'))
    return out

if __name__ == '__main__':
    if sys.argv[1] == 'lp': lp_global(sys.argv[2], int(sys.argv[3]))
    else: exact_global_face(sys.argv[2], int(sys.argv[3]))
