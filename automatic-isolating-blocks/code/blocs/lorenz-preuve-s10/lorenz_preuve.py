"""Verification exacte (rationnels) de toutes les hypotheses du theoreme d'orbite periodique pour Lorenz r=18 (THEORIE §10),
sur le maillage CONFORME (lorenz_maillage_conforme). Coordonnees de parametre : (theta, a, b), theta = indice de tranche
(theta = p pour le haut de la derniere couche), a = ALPH[i], b = BET[j].
Usage : python lorenz_preuve.py orient | face <nom> | theta | tranches <k1,k2,...>
"""
import sys, json, time
from fractions import Fraction as F
from itertools import product
import numpy as np
import lorenz_maillage_conforme
import lorenz_exact as E
import lorenz_global as G

FACES = {'u+': 4, 'u-': 4, 's+': 3, 's-': 3}
fr, P, tets, quad, dims = E.build()
p, na, nb = dims
assert np.all(np.round(P * 2**30) == P * 2**30)
PQ = [tuple(F(int(c), 2**30) for c in row) for row in np.round(P * 2**30).astype(np.int64)]
ALPH = [F(int(round(a * 64)), 64) for a in E.ALPH]; BET = [F(int(round(b * 64)), 64) for b in E.BET]

def param(tet, k):
    out = []
    for v in tet:
        v = int(v); kv = v // (na * nb); i = (v // nb) % na; j = v % nb
        th = k if kv == k else k + 1
        assert kv == k or kv == (k + 1) % p
        out.append((F(th), ALPH[i], BET[j]))
    return out

def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))

def jac(Xv, Pv):
    """J tel que x - x0 = J (q - q0) sur le tetraedre ; renvoie J (3x3, colonnes = images de e_theta, e_a, e_b)."""
    Xe = [[Xv[c][d] - Xv[0][d] for c in (1, 2, 3)] for d in range(3)]
    Pe = [[Pv[c][d] - Pv[0][d] for c in (1, 2, 3)] for d in range(3)]
    Pi = E.inv_exact(Pe)
    return [[sum(Xe[r][m] * Pi[m][c] for m in range(3)) for c in range(3)] for r in range(3)]

def ctrl2(X):
    Vx = [E.Vq(x) for x in X]; out = list(Vx)
    for a in range(len(X)):
        for b in range(a + 1, len(X)):
            m = tuple((X[a][d] + X[b][d]) / 2 for d in range(3)); Vm = E.Vq(m)
            out.append(tuple(2 * Vm[d] - (Vx[a][d] + Vx[b][d]) / 2 for d in range(3)))
    return out

def orient():
    s = {1: 0, -1: 0, 0: 0}
    for t, (k, i, j) in zip(tets, quad):
        X = [PQ[int(v)] for v in t]; Pv = param(t, int(k))
        dx = det3([[X[c][d] - X[0][d] for c in (1, 2, 3)] for d in range(3)])
        dp = det3([[Pv[c][d] - Pv[0][d] for c in (1, 2, 3)] for d in range(3)])
        q = dx * dp
        s[(q > 0) - (q < 0)] += 1
    out = dict(tetraedres=len(tets), jacobien_positif=s[1], jacobien_negatif=s[-1], degeneres=s[0], ok=(s[0] == 0 and min(s[1], s[-1]) == 0))
    print(out); json.dump(out, open('preuve_orientation.json', 'w'), indent=1); return out

def load_face(name):
    d = FACES[name]; J = json.load(open('faces_globales_exactes.json'))['faces'][name]
    ex = G.monos(d); co = {tuple(m['exposants']): F(m['numerateur'], 2**34) for m in J['monomes']}
    return d, [(e, co[tuple(e)]) for e in ex]

def face(name):
    """Monotonie transverse et bornes pour la condition de cone, sur la zone de la face.
    u+/u- : derivee de G = g o Phi selon a (signe +/-), et |derivee selon b| ; s+/s- : l'inverse."""
    d, terms = load_face(name)
    axis, c0, c1, inner, outer, eps = E.FACES[name]
    sigma = 1 if name[1] == '+' else -1
    zone = (quad[:, 1 + axis] >= c0) & (quad[:, 1 + axis] < c1)
    lam, Ci = G.lattice_q(d - 1, 4)
    SC = G.SC; CEN = G.CEN
    def grad(x):
        y = [(x[k] - CEN[k]) / SC for k in range(3)]
        pw = [[F(1)] + [y[k] ** e for e in range(1, d + 1)] for k in range(3)]
        g = [F(0), F(0), F(0)]
        for (a, b, c), co in terms:
            if co == 0: continue
            if a: g[0] += co * a * pw[0][a - 1] * pw[1][b] * pw[2][c]
            if b: g[1] += co * b * pw[0][a] * pw[1][b - 1] * pw[2][c]
            if c: g[2] += co * c * pw[0][a] * pw[1][b] * pw[2][c - 1]
        return [gi / SC for gi in g]
    mono_min = None; cross_max = F(0); nbad = 0; t0 = time.time()
    tr = 1 + axis            # colonne de J : 1 = a, 2 = b
    other = 2 - axis         # 2 si axis=0 (b), 1 si axis=1 (a)
    for t, (k, i, j) in zip(tets[zone], quad[zone]):
        X = [PQ[int(v)] for v in t]; Jm = jac(X, param(t, int(k)))
        wt = [Jm[r][tr] for r in range(3)]; wo = [Jm[r][other] for r in range(3)]
        vt, vo = [], []
        for l in lam:
            x = tuple(sum(l[v] * X[v][dd] for v in range(4)) for dd in range(3))
            gr = grad(x)
            vt.append(sum(gr[r] * wt[r] for r in range(3))); vo.append(sum(gr[r] * wo[r] for r in range(3)))
        for row in Ci:
            ct = sigma * sum(a * b for a, b in zip(row, vt) if a != 0)
            co_ = abs(sum(a * b for a, b in zip(row, vo) if a != 0))
            if mono_min is None or ct < mono_min: mono_min = ct
            if ct <= 0: nbad += 1
            if co_ > cross_max: cross_max = co_
    out = dict(face=name, tetraedres_zone=int(zone.sum()), derivee_transverse_min=float(mono_min), coefficients_non_positifs=nbad,
               derivee_croisee_max=float(cross_max), pente_max=float(cross_max / mono_min) if mono_min > 0 else None,
               pente_max_exacte=[str(cross_max.numerator) + '/' + str(cross_max.denominator), str(mono_min.numerator) + '/' + str(mono_min.denominator)],
               ok=bool(nbad == 0), t=round(time.time() - t0, 1))
    print(out); json.dump(out, open(f'preuve_face_{name}.json', 'w'), indent=1); return out

def theta():
    mn = None; nbad = 0
    for t, (k, i, j) in zip(tets, quad):
        X = [PQ[int(v)] for v in t]; Pv = param(t, int(k))
        Gb, det = E.bary_grads(X)
        gth = [sum(Pv[v][0] * Gb[v][d] for v in range(4)) for d in range(3)]
        for c in ctrl2(X):
            val = sum(gth[d] * c[d] for d in range(3))
            if mn is None or val < mn: mn = val
            if val <= 0: nbad += 1
    out = dict(tetraedres=len(tets), theta_point_min=float(mn), coefficients_non_positifs=nbad, ok=nbad == 0)
    print(out); json.dump(out, open('preuve_theta.json', 'w'), indent=1); return out

def tranches(ks):
    """Pour chaque tranche k choisie : (T) n_k.V > 0 sur les triangles de la tranche (vecteurs de controle exacts),
    et (K2) : les tetraedres de la couche k-1 (resp. k) ayant un sommet sur la tranche k ont leurs autres sommets
    strictement du cote n_k.(x - O_k) < 0 (resp. > 0)."""
    res = {}
    for k in ks:
        V0 = PQ[k * na * nb]; V1 = PQ[k * na * nb + 1]; V2 = PQ[k * na * nb + nb]
        e1 = [V1[d] - V0[d] for d in range(3)]; e2 = [V2[d] - V0[d] for d in range(3)]
        n = [e1[1] * e2[2] - e1[2] * e2[1], e1[2] * e2[0] - e1[0] * e2[2], e1[0] * e2[1] - e1[1] * e2[0]]
        s = lambda x: sum(n[d] * (x[d] - V0[d]) for d in range(3))
        cop = all(s(PQ[k * na * nb + m]) == 0 for m in range(na * nb))
        Tmin = None
        for i in range(na - 1):
            for j in range(nb - 1):
                for tri in (((i, j), (i + 1, j), (i + 1, j + 1)), ((i, j), (i, j + 1), (i + 1, j + 1))):
                    for c in ctrl2([PQ[k * na * nb + a * nb + b] for a, b in tri]):
                        val = sum(n[d] * c[d] for d in range(3))
                        Tmin = val if Tmin is None else min(Tmin, val)
        # orientation de n_k : dans le sens du flot au point O_k de l'orbite (sommet central (a,b)=(0,0) absent : on prend
        # la moyenne des quatre sommets centraux, qui entourent O_k)
        cen = [sum(PQ[k * na * nb + i * nb + j][d] for i in (2, 3) for j in (2, 3)) / 4 for d in range(3)]
        sgn = 1 if sum(n[d] * E.Vq(cen)[d] for d in range(3)) > 0 else -1
        Tmin = None
        for i in range(na - 1):
            for j in range(nb - 1):
                for tri in (((i, j), (i + 1, j), (i + 1, j + 1)), ((i, j), (i, j + 1), (i + 1, j + 1))):
                    for c in ctrl2([PQ[k * na * nb + a * nb + b] for a, b in tri]):
                        val = sgn * sum(n[d] * c[d] for d in range(3))
                        Tmin = val if Tmin is None else min(Tmin, val)
        ok_side = True; cnt = 0
        for t, (kk, i, j) in zip(tets, quad):
            kk = int(kk)
            if kk not in ((k - 1) % p, k): continue
            on = [int(v) for v in t if int(v) // (na * nb) == k]
            if not on: continue
            off = [int(v) for v in t if int(v) // (na * nb) != k]
            want = -1 if kk == (k - 1) % p else 1
            for v in off:
                cnt += 1
                if sgn * want * s(PQ[v]) <= 0: ok_side = False
        nn = sum(c * c for c in n) ** 0.5 if False else float(sum(float(c) ** 2 for c in n) ** 0.5)
        res[k] = dict(coplanaire=cop, T_min_normalise=float(Tmin) / nn, T_positif=bool(Tmin > 0), sommets_testes=cnt, cotes_ok=ok_side, ok=bool(cop and ok_side and Tmin > 0))
    out = dict(tranches=res, ok=all(r['ok'] for r in res.values()))
    print(out); json.dump(out, open('preuve_tranches.json', 'w'), indent=1); return out

def faces_LIO(name):
    """(L), (I), (O) de THEORIE §9 sur le maillage conforme, par le verificateur d'origine (lorenz_global.exact_global_face)."""
    d, terms = load_face(name)
    np.save(f'global_{name}_d{d}.npy', np.array([float(c) for e, c in terms]))   # numerateurs < 2^53 : conversion exacte
    return G.exact_global_face(name, d)

if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'orient': orient()
    elif cmd == 'face': face(sys.argv[2])
    elif cmd == 'lio': faces_LIO(sys.argv[2])
    elif cmd == 'theta': theta()
    elif cmd == 'tranches': tranches([int(x) for x in sys.argv[2].split(',')])
