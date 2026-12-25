"""(H1) injectivité EXACTE du tube translaté, pour tout s ∈ [−1, 1].

Positions : x_v(s) = P_v + s h d_{k(v)}, affines en s. Pour une normale n FIXE, chaque inégalité ou égalité testée par
le séparateur de lorenz-preuve-s10/lorenz_injectivite.py est de la forme n·(x_a(s) − x_b(s)) {<, ≤, =} 0, affine en s :
si elle vaut en s = −1 et en s = +1, elle vaut pour tout s. On adapte donc le test : une même normale (et, dans la
récurrence, une même direction m) doit réussir AUX DEUX BOUTS avec le même schéma (mêmes sommets sur le plan).
Paires testées : celles dont les boîtes englobantes BALAYÉES (réunion des boîtes aux deux bouts, qui contiennent les
boîtes à tout s par convexité) se rencontrent. Coordonnées entières : unités 2^-31 (h = 1/2, d_k à 2^-24).
Usage : python3 injectivite_tube.py <rc> <h_num> <h_den> [nproc]
"""
import sys, os, json, time
from fractions import Fraction as F
from multiprocessing import Pool
import numpy as np

S10 = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'blocs', 'lorenz-preuve-s10'))
OUT = os.path.dirname(os.path.abspath(__file__))
G = {}
sub = lambda a, b: (a[0] - b[0], a[1] - b[1], a[2] - b[2])
cr = lambda u, v: (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])
dt = lambda u, v: u[0] * v[0] + u[1] * v[1] + u[2] * v[2]
FACES = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]


def _init(rc, hn, hd):
    os.chdir(S10); sys.path.insert(0, S10)
    import lorenz_orbit as lo
    sys.path.insert(0, OUT); import orbite_continuee  # noqa : germe de Newton continué en r
    lo.Rr = float(rc)
    import lorenz_maillage_conforme  # noqa
    import lorenz_exact as E
    import pinned; pinned.install(E, rc)                       # PINNED integer data (review)
    fr, P, tets, quad, dims = E.build()
    p, na, nb = dims
    dk = pinned.dk(rc)                                          # PINNED
    DQ = np.round(dk * 2 ** 24).astype(np.int64)                     # d_k = DQ / 2^24
    P30 = np.round(P * 2 ** 30).astype(np.int64)
    assert np.all(P30 == P * 2 ** 30)
    h = F(hn, hd); SCALE = 2 ** 31
    # x(s) * 2^31 = 2 P30 + s * h * DQ * 2^7 ; exige h * 2^7 entier
    hk = h * 2 ** 7; assert hk.denominator == 1; hk = int(hk)
    D = np.repeat(DQ, na * nb, axis=0)
    ends = []
    for s in (-1, 1):
        Xs = 2 * P30 + s * hk * D
        ends.append([tuple(int(c) for c in row) for row in Xs])
    G.update(ends=ends, T=[tuple(int(v) for v in t) for t in tets], tets=tets, Xf=[np.array(e, dtype=float) for e in ends],
             D=[tuple(int(c) for c in row) for row in D], base=[tuple(int(c) for c in row) for row in 2 * P30], hk=hk)


def axes_all(A, B, shared):
    seen = set()
    for PI in G['ends']:
        pts = [PI[v] for v in A]; qts = [PI[v] for v in B]
        cand = []
        for tt in (pts, qts):
            for f in FACES: cand.append(cr(sub(tt[f[1]], tt[f[0]]), sub(tt[f[2]], tt[f[0]])))
        if shared:
            s0 = PI[shared[0]]; vs = [sub(PI[v], s0) for v in set(A) | set(B) if v != shared[0]]
            for a in range(len(vs)):
                for b in range(a + 1, len(vs)): cand.append(cr(vs[a], vs[b]))
        ea = [sub(pts[b], pts[a]) for a in range(4) for b in range(a + 1, 4)]
        eb = [sub(qts[b], qts[a]) for a in range(4) for b in range(a + 1, 4)]
        for u in ea:
            for v in eb: cand.append(cr(u, v))
        for n in cand:
            if n != (0, 0, 0) and n not in seen:
                seen.add(n); yield n


def _case(n, Av, Bv, shared, PI):
    """Renvoie ('sep',) si strictement séparés, ('plan', c, Ah, Bh) sinon si un plan d'appui commun, ou None."""
    if shared:
        cs = {dt(n, PI[v]) for v in shared}
        if len(cs) != 1: return None
        c = cs.pop()
        pa = [dt(n, PI[v]) for v in Av if v not in shared]; pb = [dt(n, PI[v]) for v in Bv if v not in shared]
        if (pa and max(pa) <= c) and (pb and min(pb) >= c): side = 1
        elif (pa and min(pa) >= c) and (pb and max(pb) <= c): side = -1
        else: return None
    else:
        pa = [dt(n, PI[v]) for v in Av]; pb = [dt(n, PI[v]) for v in Bv]
        if max(pa) < min(pb): return ('sep', 1)
        if min(pa) > max(pb): return ('sep', -1)
        if max(pa) == min(pb): c = max(pa); side = 1
        elif min(pa) == max(pb): c = min(pa); side = -1
        else: return None
    Ah = tuple(sorted(v for v in Av if dt(n, PI[v]) == c)); Bh = tuple(sorted(v for v in Bv if dt(n, PI[v]) == c))
    return ('plan', side, Ah, Bh)


def sep_ok(n, Av, Bv, shared):
    cases = [_case(n, Av, Bv, shared, PI) for PI in G['ends']]
    if any(c is None for c in cases): return False
    if len({c for c in cases}) != 1: return False          # même schéma (côté, sommets sur le plan) aux deux bouts
    c = cases[0]
    if c[0] == 'sep': return True
    _, side, Ah, Bh = c
    if not [v for v in Ah if v not in shared] or not [v for v in Bh if v not in shared]:
        return True
    return sep_rec(n, list(Ah), list(Bh), shared)


def sep_rec(n, Ah, Bh, shared):
    vs = sorted(set(Ah) | set(Bh))
    dirs = []
    for PI in G['ends']:
        dirs += [sub(PI[b], PI[a]) for a in vs for b in vs if a < b]
    for d in dirs:
        m = cr(n, d)
        if m == (0, 0, 0): continue
        res = []
        for PI in G['ends']:
            if shared:
                cs = {dt(m, PI[v]) for v in shared}
                if len(cs) != 1: res.append(None); continue
                c = cs.pop()
                pa = [dt(m, PI[v]) for v in Ah if v not in shared]; pb = [dt(m, PI[v]) for v in Bh if v not in shared]
                if max(pa) <= c and min(pb) >= c: side = 1
                elif min(pa) >= c and max(pb) <= c: side = -1
                else: res.append(None); continue
            else:
                pa = [dt(m, PI[v]) for v in Ah]; pb = [dt(m, PI[v]) for v in Bh]
                if max(pa) < min(pb): res.append(('sep', 1)); continue
                if min(pa) > max(pb): res.append(('sep', -1)); continue
                if max(pa) == min(pb): c = max(pa); side = 1
                elif min(pa) == max(pb): c = min(pa); side = -1
                else: res.append(None); continue
            Ah2 = tuple(sorted(v for v in Ah if dt(m, PI[v]) == c and v not in shared))
            Bh2 = tuple(sorted(v for v in Bh if dt(m, PI[v]) == c and v not in shared))
            res.append(('plan', side, Ah2, Bh2))
        if any(r is None for r in res) or len(set(res)) != 1: continue
        r = res[0]
        if r[0] == 'sep': return True
        _, side, Ah2, Bh2 = r
        if not Ah2 or not Bh2: return True
        # traces sur une droite (même règle que l'original : seulement sans sommet commun)
        if not shared:
            sides = set()
            for PI in G['ends']:
                qa = [dt(d, PI[v]) for v in Ah2]; qb = [dt(d, PI[v]) for v in Bh2]
                sides.add(1 if max(qa) < min(qb) else (-1 if min(qa) > max(qb) else 0))
            okall = (sides == {1} or sides == {-1})   # même côté aux deux bouts (différence affine en s)
            # d varie avec le bout : on exige la séparation stricte avec la direction d (fixe) aux deux bouts
            if okall: return True
    return False


def check(pair):
    A = G['T'][pair[0]]; B = G['T'][pair[1]]
    shared = sorted(set(A) & set(B))
    if len(shared) == 4: return 0
    for n in axes_all(A, B, shared):
        if sep_ok(n, A, B, shared): return len(shared) + 1
    return -1 - len(shared)


def main():
    rc = float(sys.argv[1]); hn, hd = int(sys.argv[2]), int(sys.argv[3]); nproc = int(sys.argv[4]) if len(sys.argv) > 4 else 10
    _init(rc, hn, hd)
    tets = G['tets']
    lo_ = np.minimum(G['Xf'][0][tets].min(1), G['Xf'][1][tets].min(1)); hi_ = np.maximum(G['Xf'][0][tets].max(1), G['Xf'][1][tets].max(1))
    from scipy.spatial import cKDTree
    ctr = (lo_ + hi_) / 2; rad = np.linalg.norm(hi_ - lo_, axis=1) / 2
    pairs = cKDTree(ctr).query_pairs(2 * rad.max() + 1, output_type='ndarray')
    i, j = pairs[:, 0], pairs[:, 1]
    ov = np.all((lo_[i] <= hi_[j]) & (lo_[j] <= hi_[i]), axis=1)
    pairs = pairs[ov]
    t0 = time.time()
    with Pool(nproc, initializer=_init, initargs=(rc, hn, hd)) as pool:
        res = np.array(pool.map(check2, [tuple(p) for p in pairs], chunksize=2000))
    bad = pairs[res < 0]
    out = dict(rc=rc, h=f'{hn}/{hd}', paires_testees=int(len(pairs)), separees_sans_sommet_commun=int((res == 1).sum()),
               par_sommets_communs={str(k): int((res == k + 1).sum()) for k in (1, 2, 3)},
               par_normale_mobile={str(k): int((res == 10 + k).sum()) for k in (0, 1, 2, 3)},
               echecs=int(len(bad)), echecs_exemples=bad[:20].tolist(), echecs_types=[int(r) for r in res[res < 0][:20]],
               t=round(time.time() - t0, 1))
    print(json.dumps(out), flush=True)
    json.dump(out, open(os.path.join(OUT, 'faces_tube', f'injectivite_rc{rc}_h{hn}_{hd}.json'), 'w'), indent=1)



# ---------------------------------------------------------------------------------------------------------------
# Secours pour les paires VOISINES (sommets communs) : normale MOBILE n(s) = u(s) × v(s), u, v différences de sommets
# (affines en s). Toutes les quantités testées sont des polynômes en s de degré ≤ 6, connus par leurs valeurs aux 7
# nœuds s_j = −1 + j/3 (coordonnées entières ×3·2^31). Signe sur [−1, 1] : coefficients de Bernstein de degré 6 tous
# > 0 (strict) ; « sur le plan » : polynôme identiquement nul (7 valeurs nulles).
# ---------------------------------------------------------------------------------------------------------------
NN = 7


def _init_poly():
    if 'nodes' in G: return
    P30x2 = None
    D = G['D']; base = G['base']; hk = G['hk']
    # 3·x(s_j)·2^31 = 3·base + (j − 3)·hk·D  (s_j = (j − 3)/3)
    G['nodes'] = [[tuple(3 * base[v][c] + (j - 3) * hk * D[v][c] for c in range(3)) for v in range(len(base))] for j in range(NN)]
    from math import comb
    t = [F(j, NN - 1) for j in range(NN)]
    A = [[comb(NN - 1, k) * t[j] ** k * (1 - t[j]) ** (NN - 1 - k) for k in range(NN)] for j in range(NN)]
    sys.path.insert(0, S10); import lorenz_exact as E
    G['Cinv'] = E.inv_exact(A)


def _sign(vals):
    """vals : 7 valeurs nodales d'un polynôme de degré ≤ 6. Renvoie 0 si identiquement nul, +1 / −1 si strictement
    positif / négatif sur [−1, 1] (Bernstein), None sinon."""
    if all(v == 0 for v in vals): return 0
    co = [sum(a * v for a, v in zip(row, vals) if a != 0) for row in G['Cinv']]
    if all(c > 0 for c in co): return 1
    if all(c < 0 for c in co): return -1
    return None


def _vecs(a, b):
    return [sub(G['nodes'][j][b], G['nodes'][j][a]) for j in range(NN)]


def _poly_side(nv, Av, Bv, shared):
    """nv : normale mobile (liste de 7 vecteurs). Classe les sommets ; renvoie ('sep',), ('plan', Ah, Bh) ou None."""
    ref = shared[0] if shared else None
    if shared:
        for v in shared[1:]:
            if _sign([dt(nv[j], sub(G['nodes'][j][v], G['nodes'][j][ref])) for j in range(NN)]) != 0: return None
        sa = {v: _sign([dt(nv[j], sub(G['nodes'][j][v], G['nodes'][j][ref])) for j in range(NN)]) for v in Av if v not in shared}
        sb = {v: _sign([dt(nv[j], sub(G['nodes'][j][v], G['nodes'][j][ref])) for j in range(NN)]) for v in Bv if v not in shared}
        if None in sa.values() or None in sb.values(): return None
        for side in (1, -1):
            if all(x in (0, -side) for x in sa.values()) and all(x in (0, side) for x in sb.values()):
                Ah = tuple(v for v, x in sa.items() if x == 0); Bh = tuple(v for v, x in sb.items() if x == 0)
                return ('plan', Ah, Bh)
        return None
    return None


def sep_poly(A, B, shared):
    _init_poly()
    verts = sorted(set(A) | set(B))
    diffs = [(a, b) for a in verts for b in verts if a < b]
    tried = 0
    for (a1, b1) in diffs:
        u = _vecs(a1, b1)
        for (a2, b2) in diffs:
            if (a2, b2) <= (a1, b1): continue
            v = _vecs(a2, b2)
            nv = [cr(u[j], v[j]) for j in range(NN)]
            if all(x == (0, 0, 0) for x in nv): continue
            tried += 1
            r = _poly_side(nv, A, B, shared)
            if r is None: continue
            _, Ah, Bh = r
            if not Ah or not Bh: return True
            # récurrence dans le plan : m(s) = n(s) × d(s), d entre sommets du plan
            pv = sorted(set(Ah) | set(Bh) | set(shared))
            for (c1, c2) in [(x, y) for x in pv for y in pv if x < y]:
                dvec = _vecs(c1, c2)
                mv = [cr(nv[j], dvec[j]) for j in range(NN)]
                if all(x == (0, 0, 0) for x in mv): continue
                r2 = _poly_side(mv, list(Ah) + list(shared), list(Bh) + list(shared), shared)
                if r2 is None: continue
                if not r2[1] or not r2[2]: return True
    return False


def check2(pair):
    r = check(pair)
    if r >= 0: return r
    A = G['T'][pair[0]]; B = G['T'][pair[1]]
    shared = sorted(set(A) & set(B))
    if shared and sep_poly(A, B, shared): return 10 + len(shared)
    if not shared and sep_poly_libre(A, B): return 10
    return r


def sep_poly_libre(A, B):
    """Paires sans sommet commun : normale mobile n(s) ; séparation stricte si n·(x_b − x_a) a le même signe strict
    sur [−1, 1] pour tous les couples (a, b) ∈ A × B (Bernstein degré 6)."""
    _init_poly()
    verts = sorted(set(A) | set(B))
    diffs = [(a, b) for a in verts for b in verts if a < b]
    for (a1, b1) in diffs:
        u = _vecs(a1, b1)
        for (a2, b2) in diffs:
            if (a2, b2) <= (a1, b1): continue
            v = _vecs(a2, b2)
            nv = [cr(u[j], v[j]) for j in range(NN)]
            if all(x == (0, 0, 0) for x in nv): continue
            sg = set()
            for a in A:
                for b in B:
                    sg.add(_sign([dt(nv[j], sub(G['nodes'][j][b], G['nodes'][j][a])) for j in range(NN)]))
                    if None in sg or 0 in sg or len(sg) > 1: break
                if None in sg or 0 in sg or len(sg) > 1: break
            if len(sg) == 1 and sg <= {1, -1}: return True
    return False


if __name__ == '__main__':
    main()
