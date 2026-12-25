"""Faces de Lorenz avec structure HA = QH (Bitsoris ; Castelan-Hennet), version non lineaire :
eps*grad(g).V - mu*g + sum_j kappa_j*g_j >= delta sur la zone, kappa_j >= 0 (termes de Metzler, g_j = faces connues
de l'autre type), mu = Q_ii fixe (terme « valeur propre », signe libre). Sur la face g = 0 dans B (g_j <= 0) cela donne
eps*grad(g).V >= delta. LP flottant (faisabilite). Usage : python lorenz_hq.py <face> <d> <mu>"""
import sys, json, time
import numpy as np
from scipy.optimize import linprog
import lorenz_maillage_conforme
import lorenz3d as L, lorenz_exact as E, lorenz_global as G

def face_values(name, X):
    J = json.load(open('faces_globales_exactes.json'))['faces'][name]
    Y = (X - np.array(G.CEN, float)) / G.SC
    out = np.zeros(X.shape[:-1])
    for m in J['monomes']:
        a, b, c = m['exposants']; out += m['numerateur'] / 2**34 * Y[..., 0]**a * Y[..., 1]**b * Y[..., 2]**c
    return out

def run(name, d, mu, eta=0.05, time_limit=900):
    fr, P, tets, quad, dims = E.build()
    zone, inside, tris, eps = G.sides(name, dims, quad, tets)
    others = ['s+', 's-'] if name[0] == 'u' else ['u+', 'u-']
    tz = tets[zone]
    Bm, lam, Cinv = G.lattice(d + 1)
    cen = np.array(G.CEN, float)
    X = np.einsum('nv,tvd->tnd', lam, P[tz])
    Y = (X - cen) / G.SC; Vx = L.Vv(X.reshape(-1, 3)).reshape(X.shape) / G.SC
    ex = G.monos(d); pw = [Y ** k for k in range(d + 1)]
    rows = np.empty((len(tz), len(lam), len(ex)))
    for m, (a, b, c) in enumerate(ex):
        g = np.zeros(X.shape[:2])
        if a: g += a * pw[a - 1][..., 0] * pw[b][..., 1] * pw[c][..., 2] * Vx[..., 0]
        if b: g += b * pw[a][..., 0] * pw[b - 1][..., 1] * pw[c][..., 2] * Vx[..., 1]
        if c: g += c * pw[a][..., 0] * pw[b][..., 1] * pw[c - 1][..., 2] * Vx[..., 2]
        rows[:, :, m] = eps * g - mu * pw[a][..., 0] * pw[b][..., 1] * pw[c][..., 2]
    A1 = np.einsum('bn,tnm->tbm', Cinv, rows).reshape(-1, len(ex))
    K = np.stack([np.einsum('bn,tn->tb', Cinv, face_values(o, X)).reshape(-1) for o in others], axis=1)
    def bern_g(simplices, m):
        Bq, lq, Ci = G.lattice(d, m)
        Xs = np.einsum('nv,tvd->tnd', lq, P[simplices]); Ys = (Xs - cen) / G.SC
        vals = np.stack([Ys[..., 0] ** a * Ys[..., 1] ** b * Ys[..., 2] ** c for a, b, c in ex], axis=-1)
        return np.einsum('bn,tnm->tbm', Ci, vals).reshape(-1, len(ex))
    Gin = bern_g(tets[inside], 4); Gout = bern_g(np.array(tris), 3)
    n = len(ex); nk = len(others)
    A = np.vstack([np.hstack([-A1, -K, np.ones((len(A1), 1))]),
                   np.hstack([Gin, np.zeros((len(Gin), nk + 1))]),
                   np.hstack([-Gout, np.zeros((len(Gout), nk + 1))])])
    b = np.concatenate([np.zeros(len(A1)), -eta * np.ones(len(Gin) + len(Gout))])
    cost = np.zeros(n + nk + 1); cost[-1] = -1
    t0 = time.time()
    res = linprog(cost, A_ub=A, b_ub=b, bounds=[(-50, 50)] * n + [(0, 50)] * nk + [(None, 2.0)], method='highs', options={'time_limit': time_limit})
    out = dict(face=name, degre=d, mu=mu, coefficients=n, statut=int(res.status), t=round(time.time() - t0, 1),
               delta=None if res.x is None else float(res.x[-1]), kappa=None if res.x is None else [float(v) for v in res.x[n:n + nk]])
    print(out, flush=True)
    if res.x is not None: np.save(f'hq_{name}_d{d}_mu{mu}.npy', res.x[:n])
    json.dump(out, open(f'hq_{name}_d{d}_mu{mu}.json', 'w'))
    return out

if __name__ == '__main__':
    run(sys.argv[1], int(sys.argv[2]), float(sys.argv[3]))
