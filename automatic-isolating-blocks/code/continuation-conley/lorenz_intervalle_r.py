"""Intervalle de r sur lequel le certificat de Lorenz r = 18 (blocs-automatiques/lorenz-preuve-s10, THEORIE §10) reste valable.

Le champ V_r = V_0 + r V_1 avec V_1 = (0, x, 0) est affine en r. Les hypotheses (H0) orientation, (H1) injectivite,
(I), (O) signes de g, (H3) monotonie, (H4) cone et la coplanarite de (H6) ne font pas intervenir V : elles restent vraies
pour tout r. Les hypotheses qui font intervenir V sont :
  (L)  eps_f * coefficients de Bernstein de grad g_f . V  > 0 sur la zone de chaque face f ;
  (H5) coefficients de Bernstein de grad theta . V > 0 sur tous les tetraedres ;
  (H6) sgn_k * n_k . (vecteurs de controle de V) > 0 sur les triangles des tranches choisies.
Chaque coefficient est une forme affine A + r B (calcul exact : V est remplace par un objet Lin(A, B)). La condition
A + r B > 0 donne une demi-droite ouverte (ou tout R, ou rien) ; l'intersection est un intervalle ouvert ]r_bas, r_haut[
a bornes rationnelles exactes. On garde le signe sgn_k des tranches tel qu'a r = 18 (il est impose, pas recalcule).

Usage (dans ce dossier) : python3 lorenz_intervalle_r.py [nb_processus]   -> intervalle_r.json
"""
import sys, os, json, time
from fractions import Fraction as F
from multiprocessing import Pool

S10 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'blocs-automatiques', 'lorenz-preuve-s10')
S10 = os.path.normpath(S10)


class Lin:
    """Forme affine a + r b a coefficients rationnels. Seules les operations lineaires sont permises."""
    __slots__ = ('a', 'b')
    def __init__(self, a, b=0):
        self.a = F(a); self.b = F(b)
    def __add__(self, o):
        if isinstance(o, Lin): return Lin(self.a + o.a, self.b + o.b)
        return Lin(self.a + o, self.b)
    __radd__ = __add__
    def __sub__(self, o):
        if isinstance(o, Lin): return Lin(self.a - o.a, self.b - o.b)
        return Lin(self.a - o, self.b)
    def __rsub__(self, o):
        return Lin(o - self.a, -self.b)
    def __neg__(self):
        return Lin(-self.a, -self.b)
    def __mul__(self, o):
        if isinstance(o, Lin): raise TypeError('produit de deux formes affines en r : non lineaire')
        return Lin(self.a * o, self.b * o)
    __rmul__ = __mul__
    def __truediv__(self, o):
        if isinstance(o, Lin): raise TypeError
        return Lin(self.a / o, self.b / o)


def Vlin(x):
    """Champ de Lorenz sigma = 10, beta = 8/3, r libre : V = V_0 + r V_1."""
    return (Lin(10 * (x[1] - x[0])), Lin(-x[0] * x[2] - x[1], x[0]), Lin(x[0] * x[1] - F(8, 3) * x[2]))


class Borne:
    """Intersection des {r : A + r B > 0}. bas/haut = None pour -inf/+inf ; vide = True si une contrainte est 0 > 0."""
    def __init__(self):
        self.bas = None; self.haut = None; self.vide = False; self.n = 0
    def ajoute(self, c):
        self.n += 1
        A, B = c.a, c.b
        if B == 0:
            if A <= 0: self.vide = True
        elif B > 0:
            t = -A / B
            if self.bas is None or t > self.bas: self.bas = t
        else:
            t = -A / B
            if self.haut is None or t < self.haut: self.haut = t
    def fusion(self, o):
        self.n += o.n; self.vide |= o.vide
        if o.bas is not None and (self.bas is None or o.bas > self.bas): self.bas = o.bas
        if o.haut is not None and (self.haut is None or o.haut < self.haut): self.haut = o.haut
    def dico(self):
        s = lambda q: None if q is None else f'{q.numerator}/{q.denominator}'
        return dict(coefficients=self.n, vide=self.vide, r_bas=s(self.bas), r_haut=s(self.haut),
                    r_bas_approx=None if self.bas is None else float(self.bas),
                    r_haut_approx=None if self.haut is None else float(self.haut))


_M = {}
def _init():
    os.chdir(S10); sys.path.insert(0, S10)
    import lorenz_maillage_conforme  # noqa : remplace le maillage non conforme (voir README de lorenz-preuve-s10)
    import lorenz_exact as E
    E.Vq = Vlin
    import lorenz_preuve as P
    import lorenz_global as G
    _M.update(E=E, P=P, G=G)


def _faceL(args):
    """(L) pour la face name sur les tetraedres d'indices idx de la zone."""
    name, idx = args
    E, P, G = _M['E'], _M['P'], _M['G']
    d = P.FACES[name]
    _, terms = P.load_face(name)
    fr, Pm, tets, quad, dims = P.fr, P.P, P.tets, P.quad, P.dims
    zone, inside, tris, eps = G.sides(name, dims, quad, tets)
    SC, CEN = G.SC, G.CEN
    lam1, C1 = G.lattice_q(d + 1, 4)
    B = Borne()
    def lie(y):
        pw = [[F(1)] + [y[k] ** e for e in range(1, d + 1)] for k in range(3)]
        x = tuple(y[k] * SC + CEN[k] for k in range(3)); V = Vlin(x)
        s = Lin(0)
        for (a, b, e), c in terms:
            if c == 0: continue
            if a: s = s + V[0] * (c * a * pw[0][a - 1] * pw[1][b] * pw[2][e])
            if b: s = s + V[1] * (c * b * pw[0][a] * pw[1][b - 1] * pw[2][e])
            if e: s = s + V[2] * (c * e * pw[0][a] * pw[1][b] * pw[2][e - 1])
        return s / SC
    zt = tets[zone]
    for i in idx:
        tet = zt[i]
        Y = [tuple((F(float(Pm[int(v)][k])) - CEN[k]) / SC for k in range(3)) for v in tet]
        vals = [lie(tuple(sum(l[v] * Y[v][k] for v in range(4)) for k in range(3))) for l in lam1]
        for row in C1:
            acc = Lin(0)
            for a, v in zip(row, vals):
                if a != 0: acc = acc + v * a
            B.ajoute(acc * eps)
    return B


def _theta(idx):
    E, P = _M['E'], _M['P']
    B = Borne()
    for n in idx:
        t = P.tets[n]; k = int(P.quad[n][0])
        X = [P.PQ[int(v)] for v in t]; Pv = P.param(t, k)
        Gb, det = E.bary_grads(X)
        gth = [sum(Pv[v][0] * Gb[v][dd] for v in range(4)) for dd in range(3)]
        for c in P.ctrl2(X):
            B.ajoute(c[0] * gth[0] + c[1] * gth[1] + c[2] * gth[2])
    return B


def _tranche(k):
    """(H6) : n_k . V > 0 sur les triangles de la tranche k, avec l'orientation sgn_k figee a sa valeur pour r = 18."""
    E, P = _M['E'], _M['P']
    PQ, na, nb = P.PQ, P.na, P.nb
    V0 = PQ[k * na * nb]; V1 = PQ[k * na * nb + 1]; V2 = PQ[k * na * nb + nb]
    e1 = [V1[d] - V0[d] for d in range(3)]; e2 = [V2[d] - V0[d] for d in range(3)]
    n = [e1[1] * e2[2] - e1[2] * e2[1], e1[2] * e2[0] - e1[0] * e2[2], e1[0] * e2[1] - e1[1] * e2[0]]
    cen = [sum(PQ[k * na * nb + i * nb + j][d] for i in (2, 3) for j in (2, 3)) / 4 for d in range(3)]
    v18 = Vlin(cen)
    s18 = sum(n[d] * (v18[d].a + 18 * v18[d].b) for d in range(3))
    sgn = 1 if s18 > 0 else -1
    B = Borne()
    for i in range(na - 1):
        for j in range(nb - 1):
            for tri in (((i, j), (i + 1, j), (i + 1, j + 1)), ((i, j), (i, j + 1), (i + 1, j + 1))):
                for c in P.ctrl2([PQ[k * na * nb + a * nb + b] for a, b in tri]):
                    B.ajoute((c[0] * n[0] + c[1] * n[1] + c[2] * n[2]) * sgn)
    return k, B


def main():
    nproc = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    _init()
    P, G = _M['P'], _M['G']
    out = dict(source='blocs-automatiques/lorenz-preuve-s10 (certificat r = 18, THEORIE §10)', sigma=10, beta='8/3',
               methode='coefficients de Bernstein affines en r, calcul en rationnels exacts')
    t0 = time.time()
    with Pool(nproc, initializer=_init) as pool:
        tot = Borne()
        for name in ('u+', 'u-', 's+', 's-'):
            zone, inside, tris, eps = G.sides(name, P.dims, P.quad, P.tets)
            nz = int(zone.sum()); ch = [list(range(i, nz, nproc * 4)) for i in range(nproc * 4)]
            Bf = Borne()
            for b in pool.map(_faceL, [(name, c) for c in ch]): Bf.fusion(b)
            out['L_' + name] = Bf.dico(); tot.fusion(Bf)
            print(name, Bf.dico(), round(time.time() - t0), 's', flush=True)
        nt = len(P.tets); ch = [list(range(i, nt, nproc * 4)) for i in range(nproc * 4)]
        Bt = Borne()
        for b in pool.map(_theta, ch): Bt.fusion(b)
        out['H5_theta'] = Bt.dico(); tot.fusion(Bt)
        print('theta', Bt.dico(), flush=True)
        Bk = {}
        for k, b in pool.map(_tranche, [0, 25, 34, 50, 67, 75]): Bk[k] = b; out[f'H6_tranche_{k}'] = b.dico()
        print('tranches', {k: b.dico() for k, b in Bk.items()}, flush=True)
    for N, ks in (('N3', (0, 34, 67)), ('N4', (0, 25, 50, 75))):
        b = Borne(); b.fusion(tot)
        for k in ks: b.fusion(Bk[k])
        out['intervalle_' + N] = b.dico()
    out['t_s'] = round(time.time() - t0, 1)
    print(json.dumps(out, indent=1))
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'intervalle_r.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
