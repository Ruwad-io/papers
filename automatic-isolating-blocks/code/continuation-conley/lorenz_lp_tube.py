"""Test décisif (flottant) : tube TRANSLATÉ avec r, faces mobiles g = g0 + s g1, s = (r - rc)/h dans [-1, 1].

Le tube de r = rc (maillage conforme de lorenz-preuve-s10, repères calculés à r = rc) est déplacé tranche par tranche :
P_v(s) = P_v + s h d_k, d_k = (O_k(rc + e) - O_k(rc - e)) / (2e) (différence finie des points d'orbite de la tranche k).
(L), (I), (O) sont échantillonnés en NS valeurs de s (pas une preuve : seulement un test de faisabilité).
LP par génération de lignes (les lignes violées sont ajoutées jusqu'à ce qu'il n'y en ait plus).
Usage : python3 lorenz_lp_tube.py <face> <degre> <rc> <h> [NS=5] [echant]   ((I)(O) en Bernstein tensoriel en s par défaut)
"""
import sys, os, json, time
import numpy as np
from scipy.optimize import linprog

S10 = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'blocs-automatiques', 'lorenz-preuve-s10'))
OUT = os.path.dirname(os.path.abspath(__file__))
os.chdir(S10); sys.path.insert(0, S10)
import lorenz_maillage_conforme  # noqa
import lorenz_orbit as lo
sys.path.insert(0, OUT); import orbite_continuee  # noqa : germe de Newton continué en r
import lorenz3d as L
import lorenz_exact as E
import lorenz_global as G
from lorenz_lp_robuste import bern_g  # noqa  (même dossier que ce script)


def lie_rows_r(P, tz, d, ex, r):
    Bm, lam, Cinv = G.lattice(d + 1)
    cen = np.array(G.CEN, float)
    X = np.einsum('nv,tvd->tnd', lam, P[tz]); x, y, z = X[..., 0], X[..., 1], X[..., 2]
    V = np.stack([10 * (y - x), x * (r - z) - y, x * y - 8 / 3 * z], axis=-1) / G.SC
    Y = (X - cen) / G.SC; pw = [Y ** k for k in range(d + 1)]
    rows = np.empty((len(tz), len(lam), len(ex)))
    for m, (a, b, c) in enumerate(ex):
        g = np.zeros(X.shape[:2])
        if a: g += a * pw[a - 1][..., 0] * pw[b][..., 1] * pw[c][..., 2] * V[..., 0]
        if b: g += b * pw[a][..., 0] * pw[b - 1][..., 1] * pw[c][..., 2] * V[..., 1]
        if c: g += c * pw[a][..., 0] * pw[b][..., 1] * pw[c - 1][..., 2] * V[..., 2]
        rows[:, :, m] = g
    return np.einsum('bn,tnm->tbm', Cinv, rows).reshape(-1, len(ex))


def orbit_points(r, p=100):
    old = lo.Rr; lo.Rr = r
    try: return L.frames(p)['O']
    finally: lo.Rr = old


def main():
    name, d, rc, h = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
    NS = int(sys.argv[5]) if len(sys.argv) > 5 else 5
    lo.Rr = rc
    fr, P, tets, quad, dims = E.build()
    p, na, nb = dims
    e = 0.05
    dk = (orbit_points(rc + e) - orbit_points(rc - e)) / (2 * e)
    D = np.repeat(dk, na * nb, axis=0)
    zone, inside, tris, eps = G.sides(name, dims, quad, tets)
    ex = G.monos(d); n = len(ex)
    ss = np.linspace(-1, 1, NS)
    A_all = []                                      # lignes (>= delta) : [M, s M] ; lignes de signe : (>= eta)
    for s in ss:
        Ps = P + s * h * D; r = rc + s * h
        M = eps * lie_rows_r(Ps, tets[zone], d, ex, r)
        A_all.append(('L', np.hstack([M, s * M])))
        Gi = bern_g(Ps, tets[inside], 4, d, ex); Go = bern_g(Ps, np.array(tris), 3, d, ex)
        A_all.append(('S', np.hstack([-Gi, -s * Gi])))      # -g >= eta a l'interieur
        A_all.append(('S', np.hstack([Go, s * Go])))        # g >= eta a l'exterieur
    eta = 0.05
    if not (len(sys.argv) > 6 and sys.argv[6] == 'echant'):   # défaut : Bernstein tensoriel en s
        # (I) et (O) sur les coefficients de Bernstein TENSORIELS en s (degré d+1) : plus d'échantillonnage en s
        from math import comb
        q = d + 1; sn = np.linspace(-1, 1, q + 1); tn = (sn + 1) / 2
        Bm = np.array([[comb(q, k) * t ** k * (1 - t) ** (q - k) for k in range(q + 1)] for t in tn])
        Ci = np.linalg.inv(Bm)
        Ri, Ro = [], []
        for s in sn:
            Ps = P + s * h * D
            Gi = bern_g(Ps, tets[inside], 4, d, ex); Go = bern_g(Ps, np.array(tris), 3, d, ex)
            Ri.append(np.hstack([-Gi, -s * Gi])); Ro.append(np.hstack([Go, s * Go]))
        Srows = np.vstack([sum(Ci[k, j] * R[j] for j in range(q + 1)) for R in (Ri, Ro) for k in range(q + 1)])
        A_all = [a for a in A_all if a[0] == 'L'] + [('S', Srows)]
        print(f'(I)(O) en Bernstein tensoriel : {len(Srows)} lignes', flush=True)
    Lrows = np.vstack([A for k, A in A_all if k == 'L']); Srows = np.vstack([A for k, A in A_all if k == 'S'])
    nL = len(Lrows)
    rng = np.random.default_rng(0)
    act = rng.choice(nL, size=min(nL, 60000), replace=False)
    t0 = time.time(); it = 0
    while True:
        it += 1
        A = np.vstack([np.hstack([-Lrows[act], np.ones((len(act), 1))]), np.hstack([-Srows, np.zeros((len(Srows), 1))])])
        b = np.concatenate([np.zeros(len(act)), -eta * np.ones(len(Srows))])
        cost = np.zeros(2 * n + 1); cost[-1] = -1
        res = linprog(cost, A_ub=A, b_ub=b, bounds=[(-50, 50)] * (2 * n) + [(None, 2.0)], method='highs')
        if res.x is None:
            out = dict(statut=int(res.status), message=res.message); break
        x, delta = res.x[:-1], res.x[-1]
        val = Lrows @ x
        bad = np.where(val < min(delta, 1.0) - 1e-9)[0]   # marge 1 suffit (faces s : delta plafonne a 2)
        print(f'it {it}: lignes actives {len(act)}, delta {delta:.4f}, min sur toutes les lignes {val.min():.4f}, violées {len(bad)}', flush=True)
        if len(bad) == 0 or it > 40:
            out = dict(statut=0, delta_actif=float(delta), delta_vrai=float(val.min()))
            os.makedirs(os.path.join(OUT, 'faces_tube'), exist_ok=True)
            np.save(os.path.join(OUT, 'faces_tube', f'{name}_d{d}_rc{rc}_h{h}.npy'), x)
            fdk = os.path.join(OUT, 'faces_tube', f'd_k_rc{rc}.npy')
            if not os.path.exists(fdk): np.save(fdk, dk)        # ne jamais réécrire : les vérificateurs le lisent
            break
        add = bad[np.argsort(val[bad])[:40000]]
        act = np.union1d(act, add)
    out.update(face=name, degre=d, rc=rc, h=h, NS=NS, iterations=it, t=round(time.time() - t0, 1),
               deplacement_max_tranche=float(np.abs(dk).max() * h))
    print(json.dumps(out), flush=True)
    with open(os.path.join(OUT, 'lp_tube.jsonl'), 'a') as f: f.write(json.dumps(out) + '\n')


if __name__ == '__main__':
    sys.path.insert(0, OUT)
    main()
