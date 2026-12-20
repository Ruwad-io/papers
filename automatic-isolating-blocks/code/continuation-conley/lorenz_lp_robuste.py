"""LP robuste en r pour une face du tube de Lorenz r = 18 (maillage conforme de blocs-automatiques/lorenz-preuve-s10).

Deux variantes, sur [r1, r2] :
  fixe   : une seule face g (memes inconnues que lorenz_global.lp_global) ; (L) impose a r1 et a r2. Par affinite de
           V_r = V_0 + r V_1, (L) vaut alors pour tout r de [r1, r2] (combinaison convexe des coefficients de Bernstein).
  mobile : g_r = g0 + s g1, s = (r - rc)/h, rc = (r1+r2)/2, h = (r2-r1)/2, s dans [-1, 1].
           grad g_r . V_r = P0 + s P1 + s^2 P2 est de degre 2 en s ; ses coefficients de Bernstein en s sur [-1, 1]
           sont (P0 - P1 + P2, P0 - P2, P0 + P1 + P2) en fonction des P_i (voir THEORIE-C.md) et restent LINEAIRES en
           (g0, g1). (I) et (O) sont affines en s : imposes en s = -1 et s = +1.
Flottant seulement (recherche de faisabilite) : la certification exacte se fera ensuite comme dans lorenz_intervalle_r.
Usage : python3 lorenz_lp_robuste.py <face> <degre> <fixe|mobile> <r1> <r2>
"""
import sys, os, json, time
import numpy as np
from scipy.optimize import linprog

S10 = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'blocs-automatiques', 'lorenz-preuve-s10'))
OUT = os.path.dirname(os.path.abspath(__file__))
os.chdir(S10); sys.path.insert(0, S10)
import lorenz_maillage_conforme  # noqa
import lorenz_exact as E
import lorenz_global as G


def lie_rows(P, tz, d, ex):
    """Coefficients de Bernstein (degre d+1) de grad(monome).V_0 et grad(monome).V_1 sur chaque tetraedre de tz."""
    Bm, lam, Cinv = G.lattice(d + 1)
    cen = np.array(G.CEN, float)
    X = np.einsum('nv,tvd->tnd', lam, P[tz])
    x, y, z = X[..., 0], X[..., 1], X[..., 2]
    V0 = np.stack([10 * (y - x), -x * z - y, x * y - 8 / 3 * z], axis=-1) / G.SC
    V1 = np.stack([0 * x, x, 0 * x], axis=-1) / G.SC
    Y = (X - cen) / G.SC
    pw = [Y ** k for k in range(d + 1)]
    out = []
    for V in (V0, V1):
        rows = np.empty((len(tz), len(lam), len(ex)))
        for m, (a, b, c) in enumerate(ex):
            g = np.zeros(X.shape[:2])
            if a: g += a * pw[a - 1][..., 0] * pw[b][..., 1] * pw[c][..., 2] * V[..., 0]
            if b: g += b * pw[a][..., 0] * pw[b - 1][..., 1] * pw[c][..., 2] * V[..., 1]
            if c: g += c * pw[a][..., 0] * pw[b][..., 1] * pw[c - 1][..., 2] * V[..., 2]
            rows[:, :, m] = g
        out.append(np.einsum('bn,tnm->tbm', Cinv, rows).reshape(-1, len(ex)))
    return out


def bern_g(P, simplices, m, d, ex):
    Bq, lq, Ci = G.lattice(d, m)
    cen = np.array(G.CEN, float)
    Xs = np.einsum('nv,tvd->tnd', lq, P[simplices]); Ys = (Xs - cen) / G.SC
    vals = np.stack([Ys[..., 0] ** a * Ys[..., 1] ** b * Ys[..., 2] ** c for a, b, c in ex], axis=-1)
    return np.einsum('bn,tnm->tbm', Ci, vals).reshape(-1, len(ex))


def lp(name, d, mode, r1, r2, eta=0.05, time_limit=1200):
    fr, P, tets, quad, dims = E.build()
    zone, inside, tris, eps = G.sides(name, dims, quad, tets)
    ex = G.monos(d); n = len(ex)
    L0, L1 = lie_rows(P, tets[zone], d, ex)
    Gin = bern_g(P, tets[inside], 4, d, ex); Gout = bern_g(P, np.array(tris), 3, d, ex)
    Z = lambda A: np.zeros_like(A)
    one = lambda A: np.ones((len(A), 1)); zer = lambda A: np.zeros((len(A), 1))
    blocks = []; rhs = []
    if mode == 'fixe':
        for r in (r1, r2):
            A1 = eps * (L0 + r * L1)
            blocks.append(np.hstack([-A1, one(A1)])); rhs.append(np.zeros(len(A1)))
        blocks += [np.hstack([Gin, zer(Gin)]), np.hstack([-Gout, zer(Gout)])]
        rhs += [-eta * np.ones(len(Gin)), -eta * np.ones(len(Gout))]
        nv = n
    else:
        rc, h = (r1 + r2) / 2, (r2 - r1) / 2
        # grad(g0 + s g1).(V0 + (rc + s h) V1) = [L0+rc L1] g0  +  s ([L0+rc L1] g1 + h L1 g0)  +  s^2 h L1 g1
        M = L0 + rc * L1
        P0 = np.hstack([M, Z(M)]); P1 = np.hstack([h * L1, M]); P2 = np.hstack([Z(M), h * L1])
        for C in (P0 - P1 + P2, P0 - P2, P0 + P1 + P2):          # Bernstein de degre 2 en s sur [-1, 1]
            A1 = eps * C
            blocks.append(np.hstack([-A1, one(A1)])); rhs.append(np.zeros(len(A1)))
        for s in (-1.0, 1.0):
            Gi = np.hstack([Gin, s * Gin]); Go = np.hstack([Gout, s * Gout])
            blocks += [np.hstack([Gi, zer(Gi)]), np.hstack([-Go, zer(Go)])]
            rhs += [-eta * np.ones(len(Gi)), -eta * np.ones(len(Go))]
        nv = 2 * n
    A = np.vstack(blocks); b = np.concatenate(rhs)
    cost = np.zeros(nv + 1); cost[-1] = -1
    t0 = time.time()
    res = linprog(cost, A_ub=A, b_ub=b, bounds=[(-50, 50)] * nv + [(None, 2.0)], method='highs-ipm',
                  options={'time_limit': time_limit})
    if res.status != 0 and res.x is None:
        res = linprog(cost, A_ub=A, b_ub=b, bounds=[(-50, 50)] * nv + [(None, 2.0)], method='highs-ds',
                      options={'time_limit': time_limit})
    delta = None if res.x is None else float(res.x[-1])
    out = dict(face=name, degre=d, mode=mode, r1=r1, r2=r2, inconnues=nv, lignes=int(A.shape[0]), statut=int(res.status),
               delta=delta, t=round(time.time() - t0, 1))
    print(json.dumps(out), flush=True)
    tag = f'{name}_d{d}_{mode}_{r1}_{r2}'
    with open(os.path.join(OUT, 'lp_robuste.jsonl'), 'a') as f: f.write(json.dumps(out) + '\n')
    if res.x is not None: np.save(os.path.join(OUT, 'faces_robustes', f'{tag}.npy'), res.x[:-1])
    return out


if __name__ == '__main__':
    os.makedirs(os.path.join(OUT, 'faces_robustes'), exist_ok=True)
    lp(sys.argv[1], int(sys.argv[2]), sys.argv[3], float(sys.argv[4]), float(sys.argv[5]))
