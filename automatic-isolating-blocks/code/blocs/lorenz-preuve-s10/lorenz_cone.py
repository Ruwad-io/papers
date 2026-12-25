"""Condition de cone locale (THEORIE §10, lemme 10.1) : pour chaque face f et chaque tetraedre T de sa zone,
m_T = min des coefficients de Bernstein de sigma*dG/dt (t = direction transverse : a pour u+-, b pour s+-),
M_T = max des |coefficients de Bernstein| de dG/do (o = l'autre direction), et un drapeau « la surface {G = 0}
peut rencontrer T » (coefficients de Bernstein de G non tous de meme signe strict). Pente locale en un point de {G=0} :
<= max_{T' dans l'etoile} M_T' / min_{T' dans l'etoile} m_T' ; l'etoile d'un point est majoree par l'ensemble des
tetraedres de la zone partageant un sommet avec un tetraedre T rencontre par {G=0} qui contient ce point.
Sortie : cone_<face>.json.   Usage : python lorenz_cone.py <face>
"""
import sys, json, time
from fractions import Fraction as F
import numpy as np
import lorenz_preuve as LP
import lorenz_exact as E
import lorenz_global as G

def run(name):
    d, terms = LP.load_face(name)
    axis, c0, c1, inner, outer, eps = E.FACES[name]
    sigma = 1 if name[1] == '+' else -1
    quad, tets = LP.quad, LP.tets
    zone = np.nonzero((quad[:, 1 + axis] >= c0) & (quad[:, 1 + axis] < c1))[0]
    lam1, C1 = G.lattice_q(d - 1, 4); lam0, C0 = G.lattice_q(d, 4)
    SC, CEN = G.SC, G.CEN
    def ev(x):
        y = [(x[k] - CEN[k]) / SC for k in range(3)]
        pw = [[F(1)] + [y[k] ** e for e in range(1, d + 1)] for k in range(3)]
        g = F(0); gr = [F(0), F(0), F(0)]
        for (a, b, c), co in terms:
            if co == 0: continue
            g += co * pw[0][a] * pw[1][b] * pw[2][c]
            if a: gr[0] += co * a * pw[0][a - 1] * pw[1][b] * pw[2][c]
            if b: gr[1] += co * b * pw[0][a] * pw[1][b - 1] * pw[2][c]
            if c: gr[2] += co * c * pw[0][a] * pw[1][b] * pw[2][c - 1]
        return g, [v / SC for v in gr]
    tr, other = 1 + axis, 2 - axis
    m, M, meets = {}, {}, {}
    t0 = time.time()
    for ti in zone:
        t = tets[ti]; k = int(quad[ti, 0])
        X = [LP.PQ[int(v)] for v in t]; Jm = LP.jac(X, LP.param(t, k))
        wt = [Jm[r][tr] for r in range(3)]; wo = [Jm[r][other] for r in range(3)]
        vt, vo = [], []
        for l in lam1:
            x = tuple(sum(l[v] * X[v][dd] for v in range(4)) for dd in range(3))
            _, gr = ev(x)
            vt.append(sum(gr[r] * wt[r] for r in range(3))); vo.append(sum(gr[r] * wo[r] for r in range(3)))
        ct = [sigma * sum(a * b for a, b in zip(row, vt) if a != 0) for row in C1]
        co = [abs(sum(a * b for a, b in zip(row, vo) if a != 0)) for row in C1]
        m[ti] = min(ct); M[ti] = max(co)
        gv = [ev(tuple(sum(l[v] * X[v][dd] for v in range(4)) for dd in range(3)))[0] for l in lam0]
        bc = [sum(a * b for a, b in zip(row, gv) if a != 0) for row in C0]
        meets[ti] = not (min(bc) > 0 or max(bc) < 0)
    # etoiles : tetraedres de la zone partageant un sommet
    from collections import defaultdict
    vstar = defaultdict(list)
    for ti in zone:
        for v in tets[ti]: vstar[int(v)].append(ti)
    worst = F(0); worst_t = None; nmeet = 0
    for ti in zone:
        if not meets[ti]: continue
        nmeet += 1
        nb = set()
        for v in tets[ti]: nb.update(vstar[int(v)])
        mn = min(m[u] for u in nb); mx = max(M[u] for u in nb)
        assert mn > 0
        r = mx / mn
        if r > worst: worst, worst_t = r, int(ti)
    # meme borne restreinte aux couches b des coins (zones des faces s) pour les faces u
    out = dict(face=name, tetraedres_zone=len(zone), tetraedres_rencontres=nmeet, m_min=float(min(m.values())),
               pente_locale_max=float(worst), pente_locale_max_exacte=f'{worst.numerator}/{worst.denominator}',
               tetraedre_pire=worst_t, cellule_pire=[int(c) for c in quad[worst_t]], t=round(time.time() - t0, 1))
    print(out); json.dump(out, open(f'cone_{name}.json', 'w'), indent=1)

if __name__ == '__main__':
    run(sys.argv[1])
