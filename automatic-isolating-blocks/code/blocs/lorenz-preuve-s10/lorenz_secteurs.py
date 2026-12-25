"""Decoupage du tube de Lorenz en N secteurs par des demi-plans issus d'un axe (N < 10), verification exacte :
(T) n_k.V > 0 sur tous les tetraedres du tube que coupe le demi-plan k ; (S) (n_k + n_{k+1}).V > 0 sur tous les
tetraedres ayant un sommet dans le secteur ferme k ; aucun tetraedre ne touche deux demi-plans ; l'axe ne rencontre pas le tube."""
import sys, json, time
from fractions import Fraction as F
import numpy as np
import lorenz_orbit as lo, lorenz3d as L
import lorenz_exact as E

def run(N=8):
    fr, P, tets, quad, dims = E.build()
    x0, T, M, sol, err = lo.find_orbit()
    X = sol.sol(np.linspace(0, T, 4001))[:3].T
    c = X.mean(axis=0); U, S, Vt = np.linalg.svd(X - c)
    rq = lambda v, den: tuple(F(int(round(float(t) * den)), den) for t in v)
    cq = rq(c, 16); a = rq(Vt[2], 1024); e1 = rq(Vt[0], 1024)
    cross = lambda u, v: (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])
    dot = lambda u, v: u[0] * v[0] + u[1] * v[1] + u[2] * v[2]
    # base exacte (e1', e2) du plan orthogonal a l'axe a (pas besoin de normes)
    aa = dot(a, a); e1 = tuple(e1[k] - dot(e1, a) / aa * a[k] for k in range(3)); e2 = cross(a, e1)
    s1 = dot(e1, e1); s2 = dot(e2, e2)
    Pq = [tuple(F(float(t)) for t in row) for row in P]
    # sens de rotation : signe de la vitesse angulaire au premier point
    ang = [2 * np.pi * k / N for k in range(N)]
    dirs = []
    for th in ang:                                             # direction radiale rationnelle du demi-plan
        ct, st = F(int(round(np.cos(th) * 1024)), 1024), F(int(round(np.sin(th) * 1024)), 1024)
        # e1 et e2 n'ont pas la meme norme : on corrige par un facteur rationnel proche
        r = F(int(round(float(np.sqrt(float(s1) / float(s2))) * 1024)), 1024)
        dirs.append(tuple(ct * e1[k] + st * r * e2[k] for k in range(3)))
    R = [tuple(Pq[v][k] - cq[k] for k in range(3)) for v in range(len(Pq))]
    w0 = dot(cross(a, R[0]), E.Vq(Pq[0])); sg = 1 if w0 > 0 else -1
    nrm = [tuple(sg * t for t in cross(a, d)) for d in dirs]   # normale du demi-plan k, dans le sens du flot
    side = [[dot(nrm[k], r) for r in R] for k in range(N)]     # > 0 : apres le demi-plan k
    rad = [[dot(dirs[k], r) for r in R] for k in range(N)]     # > 0 : du bon cote de l'axe
    def ctrl(Xs):
        Vx = [E.Vq(x) for x in Xs]; out = list(Vx)
        for i in range(4):
            for j in range(i + 1, 4):
                m = tuple((Xs[i][d] + Xs[j][d]) / 2 for d in range(3)); Vm = E.Vq(m)
                out.append(tuple(2 * Vm[d] - (Vx[i][d] + Vx[j][d]) / 2 for d in range(3)))
        return out
    # distance a l'axe : |r|^2 |a|^2 - (r.a)^2 > 0 pour tout sommet (et le tube est loin : on rapporte le minimum)
    rho2 = min(dot(r, r) - dot(r, a) ** 2 / aa for r in R)
    Tmin = None; Smin = None; ncut = [0] * N; double = 0; nsec = [0] * N
    for tet in tets:
        tet = [int(v) for v in tet]; C = None
        cuts = []
        for k in range(N):
            s = [side[k][v] for v in tet]
            if min(s) <= 0 <= max(s) and max(rad[k][v] for v in tet) > 0: cuts.append(k)
        if len(cuts) > 1: double += 1
        insec = set()
        for v in tet:
            for k in range(N):
                if side[k][v] >= 0 and side[(k + 1) % N][v] <= 0 and (rad[k][v] > 0 or rad[(k + 1) % N][v] > 0): insec.add(k)
        if cuts or insec: C = ctrl([Pq[v] for v in tet])
        for k in cuts:
            ncut[k] += 1; m = min(dot(nrm[k], cv) for cv in C)
            Tmin = m if Tmin is None else min(Tmin, m)
        for k in insec:
            nsec[k] += 1; w = tuple(nrm[k][d] + nrm[(k + 1) % N][d] for d in range(3)); m = min(dot(w, cv) for cv in C)
            Smin = m if Smin is None else min(Smin, m)
    out = dict(secteurs=N, centre=[float(t) for t in cq], axe=[float(t) for t in a], rho2_min=float(rho2), tetraedres_coupes=ncut, tetraedres_par_secteur=nsec,
               tetraedres_touchant_deux_demi_plans=double, T_min=float(Tmin), S_min=float(Smin),
               ok=bool(rho2 > 0 and double == 0 and Tmin > 0 and Smin > 0 and min(ncut) > 0 and sum(nsec) >= len(tets)))
    print(out, flush=True); json.dump(out, open(f'secteurs_{N}.json', 'w'))
    return out

if __name__ == '__main__':
    for N in (8, 6, 4): run(N)
