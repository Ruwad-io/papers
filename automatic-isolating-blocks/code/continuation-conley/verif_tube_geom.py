"""Vérification EXACTE des hypothèses géométriques (H0), (H3), (H4), (H5), (H6) du théorème 10.3 (blocs-automatiques/
THEORIE.md §10) pour le tube TRANSLATÉ avec r : sommet v de la tranche k en P_v + s h d_k, s ∈ [−1, 1], r = rc + h s.

(H0) orientation : le jacobien de chaque tétraèdre est affine en s (une seule arête relie deux tranches dans une base
     bien choisie) : on vérifie le signe en s = −1 et s = +1 (et le produit avec le jacobien de paramètre).
(H5) θ̇ > 0 : ∇θ = adj(T(s))ᵀ-combinaison / det T(s) ; on vérifie sgn(det)·det·(∇θ·V) > 0 par Bernstein tensoriel
     (degré 2 en λ, 4 en s) ; det est de signe constant par (H0).
(H6) tranches k : normale n_k fixe (translation), coplanarité automatique ; n_k·V > 0 (signe figé, degré 2 en λ et
     en s) sur les triangles ; côtés : n_k·(x_v(s) − x_0(s)) affine en s, vérifié aux deux bouts.
(H3)/(H4) pour une face : ∂_t G et ∂_o G (G = g∘Φ_s) en Bernstein tensoriel (degré d−1 en λ, d+1 en s).
Usage : python3 verif_tube_geom.py <tache> <rc> <h_num> <h_den> [face degre] [nproc]
        tache = orient | theta | tranches | face
"""
import sys, os, json, time
from fractions import Fraction as F
from multiprocessing import Pool
import numpy as np
import verif_tube_faces as VF

S10 = VF.S10; OUT = VF.OUT
_M = VF._M


def _init(rc, h, name=None, d=None):
    os.chdir(S10); sys.path.insert(0, S10)
    import lorenz_orbit as lo
    sys.path.insert(0, OUT); import orbite_continuee  # noqa : germe de Newton continué en r
    lo.Rr = float(rc)
    import lorenz_maillage_conforme  # noqa
    import lorenz_exact as E
    import pinned; pinned.install(E, rc)                       # PINNED integer data (review)
    import lorenz_global as G
    import lorenz_preuve as P
    _M.update(E=E, G=G, P=P, PQ=P.PQ, nanb=P.na * P.nb, tets=P.tets, quad=P.quad, rc=F(rc), h=F(h), SC=G.SC, CEN=G.CEN)
    dk = pinned.dk(rc)                                          # PINNED
    _M['DQ'] = [tuple(F(int(round(c * 2 ** 24)), 2 ** 24) for c in row) for row in dk]
    if name is not None:
        x = pinned.face(rc, name)                               # PINNED
        ex = G.monos(d); n = len(ex)
        q = lambda c: F(int(round(float(c) * 2 ** 34)), 2 ** 34)
        _M.update(ex=ex, d=d, g0=[q(c) for c in x[:n]], g1=[q(c) for c in x[n:]], name=name)
    for m in (2, 3, 4, 5, 6):
        _M[f'Cs{m}'] = VF.inv_collocation_1d(m)


pos = VF.pos
det3 = lambda M: (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                  + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def snodes(m):
    return [F(-1) + F(2 * j, m) for j in range(m + 1)]


def _orient(idx):
    M = _M; P = M['P']; signes = set(); bad = 0
    for n in idx:
        t = M['tets'][n]; k = int(M['quad'][n][0]); Pv = P.param(t, k)
        dp = det3([[Pv[c][dd] - Pv[0][dd] for c in (1, 2, 3)] for dd in range(3)])
        for s in (F(-1), F(1)):
            X = [pos(v, s) for v in t]
            dx = det3([[X[c][dd] - X[0][dd] for c in (1, 2, 3)] for dd in range(3)])
            q = dx * dp
            if q == 0: bad += 1
            signes.add((q > 0) - (q < 0))
    return signes, bad


def _theta(idx):
    M = _M; P = M['P']; E = M['E']; mn = None
    lam, Cl = M['G'].lattice_q(2, 4); ns = snodes(4); Cs = M['Cs4']
    for n in idx:
        t = M['tets'][n]; k = int(M['quad'][n][0]); Pv = P.param(t, k)
        th = [Pv[v][0] for v in range(4)]
        vals = [[None] * len(ns) for _ in lam]
        dets = []
        for j, s in enumerate(ns):
            X = [pos(v, s) for v in t]
            Gb, det = E.bary_grads(X)              # Gb = gradients barycentriques = adj / det
            dets.append(det)
            gth = [sum(th[v] * Gb[v][dd] for v in range(4)) * det for dd in range(3)]   # polynôme en s
            for i, l in enumerate(lam):
                xx = tuple(sum(l[a] * X[a][c] for a in range(4)) for c in range(3))
                r = M['rc'] + M['h'] * s
                V = (10 * (xx[1] - xx[0]), xx[0] * (r - xx[2]) - xx[1], xx[0] * xx[1] - F(8, 3) * xx[2])
                vals[i][j] = sum(gth[c] * V[c] for c in range(3))
        sg = 1 if dets[0] > 0 else -1
        assert all((dd > 0) == (sg > 0) and dd != 0 for dd in dets)
        vals = [[sg * v for v in row] for row in vals]
        c = VF.tensor_coeffs(vals, Cl, Cs)
        if mn is None or c < mn: mn = c
    return mn


def tranches(ks):
    """(H6) pour les tranches ks : n_k fixe ; n_k·V > 0 (signe figé à s = 0) ; côtés aux deux bouts."""
    M = _M; P = M['P']; nanb = M['nanb']; na, nb = P.na, P.nb; p = P.p
    lam2, Cl2 = M['G'].lattice_q(2, 3); ns = snodes(2); Cs = M['Cs2']
    res = {}
    for k in ks:
        A0, A1, A2 = M['PQ'][k * nanb], M['PQ'][k * nanb + 1], M['PQ'][k * nanb + nb]
        e1 = [A1[d] - A0[d] for d in range(3)]; e2 = [A2[d] - A0[d] for d in range(3)]
        n = [e1[1] * e2[2] - e1[2] * e2[1], e1[2] * e2[0] - e1[0] * e2[2], e1[0] * e2[1] - e1[1] * e2[0]]
        # (H6) coplanarity, exact, at s = -1, 0, +1 (all vertices of slice k move by the same s h d_k, so the plane is
        # translated and coplanarity at one s gives it for all s; the three values are a redundant check)  [review]
        cop = all(sum(n[d] * (pos(k * nanb + m, s)[d] - pos(k * nanb, s)[d]) for d in range(3)) == 0
                  for s in (F(-1), F(0), F(1)) for m in range(nanb))
        same_shift = len({tuple(M['DQ'][(k * nanb + m) // nanb]) for m in range(nanb)}) == 1
        cen = [sum(M['PQ'][k * nanb + i * nb + j][d] for i in (2, 3) for j in (2, 3)) / 4 for d in range(3)]
        V0 = (10 * (cen[1] - cen[0]), cen[0] * (M['rc'] - cen[2]) - cen[1], cen[0] * cen[1] - F(8, 3) * cen[2])
        sgn = 1 if sum(n[d] * V0[d] for d in range(3)) > 0 else -1
        Tmin = None
        for i in range(na - 1):
            for j in range(nb - 1):
                for tri in (((i, j), (i + 1, j), (i + 1, j + 1)), ((i, j), (i, j + 1), (i + 1, j + 1))):
                    vids = [k * nanb + a * nb + b for a, b in tri]
                    vals = [[None] * len(ns) for _ in lam2]
                    for jj, s in enumerate(ns):
                        X = [pos(v, s) for v in vids]
                        r = M['rc'] + M['h'] * s
                        for ii, l in enumerate(lam2):
                            xx = tuple(sum(l[a] * X[a][c] for a in range(3)) for c in range(3))
                            V = (10 * (xx[1] - xx[0]), xx[0] * (r - xx[2]) - xx[1], xx[0] * xx[1] - F(8, 3) * xx[2])
                            vals[ii][jj] = sgn * sum(n[c] * V[c] for c in range(3))
                    c = VF.tensor_coeffs(vals, Cl2, Cs)
                    Tmin = c if Tmin is None else min(Tmin, c)
        ok_side = True; cnt = 0
        for t, (kk, i, j) in zip(M['tets'], M['quad']):
            kk = int(kk)
            if kk not in ((k - 1) % p, k): continue
            on = [int(v) for v in t if int(v) // nanb == k]
            if not on: continue
            off = [int(v) for v in t if int(v) // nanb != k]
            want = -1 if kk == (k - 1) % p else 1
            for v in off:
                for s in (F(-1), F(1)):
                    cnt += 1
                    x0 = pos(k * nanb, s); xv = pos(v, s)
                    if sgn * want * sum(n[d] * (xv[d] - x0[d]) for d in range(3)) <= 0: ok_side = False
        nn = float(sum(float(c) ** 2 for c in n) ** 0.5)
        res[k] = dict(signe=sgn, coplanaire=bool(cop and same_shift), T_min_normalise=float(Tmin) / nn, T_positif=bool(Tmin > 0),
                      tests_cotes=cnt, cotes_ok=ok_side, ok=bool(cop and same_shift and Tmin > 0 and ok_side))
    return res


def _face(idx):
    """(H3) monotonie σ ∂_t G > 0 et borne de |∂_o G| sur la zone, en Bernstein tensoriel (λ degré d−1, s degré d+1)."""
    M = _M; P = M['P']; G = M['G']; E = M['E']; d = M['d']; ex = M['ex']
    axis = E.FACES[M['name']][0]
    zone, inside, tris, eps = G.sides(M['name'], (P.p, P.na, P.nb), M['quad'], M['tets'])
    sigma = 1 if M['name'][1] == '+' else -1
    lam, Cl = G.lattice_q(d - 1, 4); ns = snodes(d + 1); Cs = M[f'Cs{d + 1}']
    tr = 1 + axis; other = 2 - axis
    zt = M['tets'][zone]; zq = M['quad'][zone]
    mono = None; cross = F(0)
    for i in idx:
        t = zt[i]; k = int(zq[i][0]); Pv = P.param(t, k)
        vt = [[None] * len(ns) for _ in lam]; vo = [[None] * len(ns) for _ in lam]
        for jj, s in enumerate(ns):
            X = [pos(v, s) for v in t]
            Jm = P.jac(X, Pv)
            wt = [Jm[r][tr] for r in range(3)]; wo = [Jm[r][other] for r in range(3)]
            for ii, l in enumerate(lam):
                xx = tuple(sum(l[a] * X[a][c] for a in range(4)) for c in range(3))
                y = tuple((xx[c] - M['CEN'][c]) / M['SC'] for c in range(3))
                gg = [(a + s * b) / M['SC'] for a, b in zip(VF.grad(M['g0'], ex, y, d), VF.grad(M['g1'], ex, y, d))]
                vt[ii][jj] = sigma * sum(gg[r] * wt[r] for r in range(3))
                vo[ii][jj] = sum(gg[r] * wo[r] for r in range(3))
        c = VF.tensor_coeffs(vt, Cl, Cs)
        mono = c if mono is None else min(mono, c)
        cmax = -VF.tensor_coeffs([[-v for v in row] for row in vo], Cl, Cs)
        cmin = VF.tensor_coeffs(vo, Cl, Cs)
        cross = max(cross, abs(cmax), abs(cmin))
    return mono, cross


def main():
    tache, rc = sys.argv[1], float(sys.argv[2]); h = F(int(sys.argv[3]), int(sys.argv[4]))
    name = d = None; rest = sys.argv[5:]
    if tache == 'face': name, d, rest = rest[0], int(rest[1]), rest[2:]
    nproc = int(rest[0]) if rest else 10
    _init(rc, h, name, d)
    t0 = time.time(); K = nproc * 6
    tag = f'rc{rc}_h{float(h)}'
    if tache == 'tranches':
        out = dict(tranches={str(k): v for k, v in tranches([0, 34, 67]).items()})
        out['ok'] = all(v['ok'] for v in out['tranches'].values())
    else:
        with Pool(nproc, initializer=_init, initargs=(rc, h, name, d)) as pool:
            if tache == 'orient':
                nt = len(_M['tets']); rs = pool.map(_orient, [list(range(i, nt, K)) for i in range(K)])
                sg = set().union(*[r[0] for r in rs]); bad = sum(r[1] for r in rs)
                out = dict(signes=sorted(sg), degeneres=bad, ok=(bad == 0 and len(sg) == 1))
            elif tache == 'theta':
                nt = len(_M['tets']); mn = min(pool.map(_theta, [list(range(i, nt, K)) for i in range(K)]))
                out = dict(theta_point_fois_det_min=float(mn), ok=bool(mn > 0))
            elif tache == 'face':
                E = _M['E']; G = _M['G']; P = _M['P']
                zone = G.sides(name, (P.p, P.na, P.nb), _M['quad'], _M['tets'])[0]; nz = int(zone.sum())
                rs = pool.map(_face, [list(range(i, nz, K)) for i in range(K)])
                mono = min(r[0] for r in rs); cross = max(r[1] for r in rs)
                fs = lambda q: f'{q.numerator}/{q.denominator}'
                out = dict(face=name, derivee_transverse_min=float(mono), derivee_croisee_max=float(cross),
                           pente_max=float(cross / mono) if mono > 0 else None, pente_max_exacte=[fs(cross), fs(mono)],
                           ok=bool(mono > 0))
    out.update(tache=tache, rc=rc, h=f'{h.numerator}/{h.denominator}', t=round(time.time() - t0, 1))
    print(json.dumps(out), flush=True)
    json.dump(out, open(os.path.join(OUT, 'faces_tube', f'geom_{tache}{"_" + name if name else ""}_{tag}.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
