"""Vérification EXACTE (rationnels) des conditions de faces (L), (I), (O) d'un bloc de Lorenz dans un tube TRANSLATÉ avec r.

Tube : maillage conforme de lorenz-preuve-s10 construit à r = rc ; sommet v de la tranche k déplacé de s·h·d_k,
s ∈ [−1, 1], r = rc + h s. d_k : vecteurs dyadiques (arrondis à 2^-24) lus dans faces_tube/d_k_rc<rc>.npy.
Face : g = g0 + s g1 (polynômes de degré d en y = (x − CEN)/SC), coefficients arrondis à 2^-34.
(L) : F(λ, s) = ε ∇_x g(x(λ, s), s) · V(x(λ, s), rc + h s), x(λ, s) = Σ λ_v (P_v + s h d_v).
      Degré d+1 en λ, d+2 en s. Coefficients de Bernstein sur simplexe × [−1, 1] (produit tensoriel) ≥ marge > 0.
(I) : −g sur les tétraèdres intérieurs, (O) : g sur les triangles extérieurs ; degré d en λ, d+1 en s ; coefficients ≥ 0
      stricts. La propriété d'enveloppe convexe de Bernstein (produit tensoriel) donne les inégalités ponctuelles.
Usage : python3 verif_tube_faces.py <face> <degre> <rc> <h_num> <h_den> [nproc]
"""
import sys, os, json, time
from fractions import Fraction as F
from math import comb
from multiprocessing import Pool
import numpy as np

S10 = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'blocs', 'lorenz-preuve-s10'))
OUT = os.path.dirname(os.path.abspath(__file__))
_M = {}


def inv_collocation_1d(m):
    """Matrice C telle que (coefficients de Bernstein de degré m sur [-1, 1]) = C · (valeurs aux nœuds s_j = -1 + 2j/m)."""
    t = [F(j, m) for j in range(m + 1)]
    A = [[comb(m, k) * t[j] ** k * (1 - t[j]) ** (m - k) for k in range(m + 1)] for j in range(m + 1)]
    sys.path.insert(0, S10); import lorenz_exact as E
    return E.inv_exact(A)


def _init(name, d, rc, h):
    os.chdir(S10); sys.path.insert(0, S10)
    import lorenz_orbit as lo
    sys.path.insert(0, OUT); import orbite_continuee  # noqa : germe de Newton continué en r
    lo.Rr = float(rc)
    import lorenz_maillage_conforme  # noqa
    import lorenz_exact as E
    import pinned; pinned.install(E, rc)                       # PINNED integer data (review)
    import lorenz_global as G
    fr, P, tets, quad, dims = E.build()
    p, na, nb = dims
    PQ = [tuple(F(int(c), 2 ** 30) for c in row) for row in np.round(P * 2 ** 30).astype(np.int64)]
    dk = pinned.dk(rc)                                          # PINNED
    DQ = [tuple(F(int(round(c * 2 ** 24)), 2 ** 24) for c in row) for row in dk]
    x = pinned.face(rc, name)                                   # PINNED
    ex = G.monos(d); n = len(ex)
    q = lambda c: F(int(round(float(c) * 2 ** 34)), 2 ** 34)
    g0 = [q(c) for c in x[:n]]; g1 = [q(c) for c in x[n:]]
    zone, inside, tris, eps = G.sides(name, dims, quad, tets)
    _M.update(E=E, G=G, PQ=PQ, DQ=DQ, nanb=na * nb, tets=tets, zone=zone, inside=inside, tris=tris, eps=eps,
              ex=ex, g0=g0, g1=g1, d=d, rc=F(rc), h=F(h), SC=G.SC, CEN=G.CEN)


def pos(v, s):
    M = _M; k = int(v) // M['nanb']
    return tuple(M['PQ'][int(v)][c] + s * M['h'] * M['DQ'][k][c] for c in range(3))


def poly(coefs, ex, y, d):
    pw = [[F(1)] + [y[k] ** e for e in range(1, d + 1)] for k in range(3)]
    return sum(c * pw[0][a] * pw[1][b] * pw[2][e] for c, (a, b, e) in zip(coefs, ex) if c != 0)


def grad(coefs, ex, y, d):
    pw = [[F(1)] + [y[k] ** e for e in range(1, d + 1)] for k in range(3)]
    g = [F(0), F(0), F(0)]
    for c, (a, b, e) in zip(coefs, ex):
        if c == 0: continue
        if a: g[0] += c * a * pw[0][a - 1] * pw[1][b] * pw[2][e]
        if b: g[1] += c * b * pw[0][a] * pw[1][b - 1] * pw[2][e]
        if e: g[2] += c * e * pw[0][a] * pw[1][b] * pw[2][e - 1]
    return g


def tensor_coeffs(vals, Cl, Cs):
    """vals[i][j] : valeur au nœud λ_i, s_j. Renvoie le minimum des coefficients de Bernstein (Cl · vals · Csᵀ)."""
    tmp = [[sum(a * vals[i][j] for i, a in enumerate(row) if a != 0) for j in range(len(vals[0]))] for row in Cl]
    mn = None
    for t in tmp:
        for row in Cs:
            c = sum(a * b for a, b in zip(row, t) if a != 0)
            if mn is None or c < mn: mn = c
    return mn


def _L(idx):
    M = _M; G = M['G']; d = M['d']; ex = M['ex']
    lam, Cl = G.lattice_q(d + 1, 4); ms = d + 2; Cs = M['Cs_L']
    snodes = [F(-1) + F(2 * j, ms) for j in range(ms + 1)]
    zt = M['tets'][M['zone']]; mn = None
    for i in idx:
        tet = zt[i]; vals = []
        XS = [[pos(v, s) for v in tet] for s in snodes]
        for l in lam:
            row = []
            for s, X in zip(snodes, XS):
                xx = tuple(sum(l[a] * X[a][c] for a in range(4)) for c in range(3))
                y = tuple((xx[c] - M['CEN'][c]) / M['SC'] for c in range(3))
                r = M['rc'] + M['h'] * s
                V = (10 * (xx[1] - xx[0]), xx[0] * (r - xx[2]) - xx[1], xx[0] * xx[1] - F(8, 3) * xx[2])
                gg = [a + s * b for a, b in zip(grad(M['g0'], ex, y, d), grad(M['g1'], ex, y, d))]
                row.append(M['eps'] * sum(gg[c] * V[c] for c in range(3)) / M['SC'])
            vals.append(row)
        c = tensor_coeffs(vals, Cl, Cs)
        if mn is None or c < mn: mn = c
    return mn


def _S(args):
    """(I) sur tétraèdres intérieurs (signe −1) ou (O) sur triangles extérieurs (signe +1)."""
    kind, idx = args
    M = _M; G = M['G']; d = M['d']; ex = M['ex']
    m = 4 if kind == 'I' else 3; sign = -1 if kind == 'I' else 1
    lam, Cl = G.lattice_q(d, m); ms = d + 1; Cs = M['Cs_S']
    snodes = [F(-1) + F(2 * j, ms) for j in range(ms + 1)]
    simp = M['tets'][M['inside']] if kind == 'I' else M['tris']
    mn = None
    for i in idx:
        sx = simp[i]; vals = []
        XS = [[pos(v, s) for v in sx] for s in snodes]
        for l in lam:
            row = []
            for s, X in zip(snodes, XS):
                xx = tuple(sum(l[a] * X[a][c] for a in range(m)) for c in range(3))
                y = tuple((xx[c] - M['CEN'][c]) / M['SC'] for c in range(3))
                row.append(sign * (poly(M['g0'], ex, y, d) + s * poly(M['g1'], ex, y, d)))
            vals.append(row)
        c = tensor_coeffs(vals, Cl, Cs)
        if mn is None or c < mn: mn = c
    return mn


def _initp(name, d, rc, h):
    _init(name, d, rc, h)
    _M['Cs_L'] = inv_collocation_1d(d + 2); _M['Cs_S'] = inv_collocation_1d(d + 1)


def main():
    name, d, rc = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
    h = F(int(sys.argv[4]), int(sys.argv[5])); nproc = int(sys.argv[6]) if len(sys.argv) > 6 else 10
    _initp(name, d, rc, h)
    nz = int(_M['zone'].sum()); ni = int(_M['inside'].sum()); no = len(_M['tris'])
    K = nproc * 6; t0 = time.time()
    with Pool(nproc, initializer=_initp, initargs=(name, d, rc, h)) as pool:
        mL = min(pool.map(_L, [list(range(i, nz, K)) for i in range(K)]))
        tL = time.time() - t0
        mI = min(pool.map(_S, [('I', list(range(i, ni, K))) for i in range(K)]))
        mO = min(pool.map(_S, [('O', list(range(i, no, K))) for i in range(K)]))
    fs = lambda q: f'{q.numerator}/{q.denominator}'
    out = dict(face=name, degre=d, rc=rc, h=fs(h), r_intervalle=[float(F(rc) - h), float(F(rc) + h)],
               tetraedres_zone=nz, marge_L=float(mL), marge_L_exacte=fs(mL), tetraedres_interieurs=ni, marge_I=float(mI),
               triangles_exterieurs=no, marge_O=float(mO), ok=bool(mL > 0 and mI > 0 and mO > 0),
               t_L=round(tL, 1), t=round(time.time() - t0, 1))
    print(json.dumps(out), flush=True)
    json.dump(out, open(os.path.join(OUT, 'faces_tube', f'exact_{name}_rc{rc}_h{float(h)}.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
