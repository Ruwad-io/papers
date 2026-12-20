import os
# rapporteur_verif.py -- verificateur independant (rapporteur), sans forme de Bernstein et sans sympy.
# Methode : polynomes exacts sur Q (fractions.Fraction), composes par arithmetique polynomiale
# (pas par interpolation), puis comptage des racines reelles sur [0,1] par suites de Sturm.
# Pour (S) : positivite exacte sur le bord du carre + resultant Res_w(F, dF/dw)(t) sans racine
# dans [0,1] (donc aucun zero interieur), le resultant etant le determinant de Sylvester 5x5
# calcule sur Q[t].  S'y ajoute un echantillonnage dense en flottants.
# N'utilise de planar.py que run() (pour obtenir l'anneau) et verify() (pour comparer les verdicts).
import sys, time
from fractions import Fraction as Fr
import numpy as np

# ---------- polynomes a une variable : listes de Fraction, degre croissant ----------
def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p

def padd(p, q):
    n = max(len(p), len(q))
    return trim([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)])

def pscal(a, p):
    return trim([a * v for v in p])

def pmul(p, q):
    if not p or not q:
        return []
    r = [Fr(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] += a * b
    return trim(r)

def ppow(p, n):
    r = [Fr(1)]
    for _ in range(n):
        r = pmul(r, p)
    return r

def pval(p, x):
    r = Fr(0)
    for a in reversed(p):
        r = r * x + a
    return r

def pder(p):
    return trim([i * p[i] for i in range(1, len(p))])

def prem(p, q):
    p = trim(p); q = trim(q)
    while len(p) >= len(q) and p:
        f = p[-1] / q[-1]; s = len(p) - len(q)
        p = trim([p[i] - (f * q[i - s] if i >= s else 0) for i in range(len(p) - 1)])
    return p

def sturm_count(p, a=Fr(0), b=Fr(1)):
    """Nombre de racines reelles distinctes dans ]a,b[, en supposant p(a) != 0 et p(b) != 0."""
    seq = [trim(p), pder(p)]
    while seq[-1]:
        seq.append(pscal(-1, prem(seq[-2], seq[-1])))
    seq.pop()
    def var(x):
        s = [v for v in (pval(q, x) for q in seq) if v != 0]
        return sum(1 for i in range(len(s) - 1) if (s[i] > 0) != (s[i + 1] > 0))
    return var(a) - var(b)

def pos01(p):
    """Exact : p > 0 sur [0,1] ?"""
    p = trim(p)
    if not p:
        return False
    if pval(p, Fr(0)) <= 0 or pval(p, Fr(1)) <= 0:
        return False
    return len(p) == 1 or sturm_count(p) == 0

def nonvanishing01(p):
    p = trim(p)
    if not p:
        return False
    if pval(p, Fr(0)) == 0 or pval(p, Fr(1)) == 0:
        return False
    return len(p) == 1 or sturm_count(p) == 0

# ---------- polynomes a deux variables : dict {(i,j): coef} en (t,w) ----------
def badd(P, Qd):
    R = dict(P)
    for k, v in Qd.items():
        R[k] = R.get(k, 0) + v
    return {k: v for k, v in R.items() if v != 0}

def bmul(P, Qd):
    R = {}
    for (i, j), a in P.items():
        for (k, l), b in Qd.items():
            R[(i + k, j + l)] = R.get((i + k, j + l), 0) + a * b
    return {k: v for k, v in R.items() if v != 0}

def bscal(a, P):
    return {k: a * v for k, v in P.items() if a * v != 0}

def bpow(P, n):
    R = {(0, 0): Fr(1)}
    for _ in range(n):
        R = bmul(R, P)
    return R

def compose_b(Vp, PX, PY):
    R = {}
    for (i, j), cf in Vp.items():
        R = badd(R, bscal(Fr(cf), bmul(bpow(PX, i), bpow(PY, j))))
    return R

def compose_1(Vp, px, py):
    R = []
    for (i, j), cf in Vp.items():
        R = padd(R, pscal(Fr(cf), pmul(ppow(px, i), ppow(py, j))))
    return R

def det_poly(M):
    """Determinant d'une matrice de polynomes (developpement de Laplace, petite taille)."""
    n = len(M)
    if n == 1:
        return M[0][0]
    r = []
    for j in range(n):
        if M[0][j]:
            sub = [row[:j] + row[j + 1:] for row in M[1:]]
            term = pmul(M[0][j], det_poly(sub))
            r = padd(r, pscal(Fr(-1) ** j, term))
    return r

def resultant_w(F):
    """Res_w(F, dF/dw) comme polynome en t (Sylvester avec degres formels)."""
    dw = max(j for (_, j) in F)
    if dw < 1:
        return None
    co = lambda Pd, j: trim([Pd.get((i, j), Fr(0)) for i in range(max((i for (i, _) in Pd), default=0) + 1)])
    G = {(i, j - 1): j * v for (i, j), v in F.items() if j >= 1}
    f = [co(F, j) for j in range(dw, -1, -1)]          # coefficients en w, degre decroissant
    g = [co(G, j) for j in range(dw - 1, -1, -1)]
    n = 2 * dw - 1
    M = []
    for r in range(dw - 1):
        M.append([[]] * r + f + [[]] * (n - r - len(f)))
    for r in range(dw):
        M.append([[]] * r + g + [[]] * (n - r - len(g)))
    return det_poly(M)

def swap(F):
    return {(j, i): v for (i, j), v in F.items()}

def restrict(F, var, val):
    """Restriction a t = val (var=0) ou w = val (var=1) : polynome en l'autre variable."""
    r = []
    for (i, j), v in F.items():
        e, o = (i, j) if var == 0 else (j, i)
        r = padd(r, [Fr(0)] * o + [v * Fr(val) ** e])
    return r

def shift_box(F, t0, h, w0, g):
    """Coefficients monomiaux de (t',w') -> F(t0 + h t', w0 + g w')."""
    PT = {(0, 0): Fr(t0), (1, 0): Fr(h)}; PW = {(0, 0): Fr(w0), (0, 1): Fr(g)}
    PT = {k: v for k, v in PT.items() if v != 0}; PW = {k: v for k, v in PW.items() if v != 0}
    R = {}
    for (i, j), v in F.items():
        R = badd(R, bscal(v, bmul(bpow(PT, i), bpow(PW, j))))
    return R

def pos_box(F, t0=Fr(0), h=Fr(1), w0=Fr(0), g=Fr(1), depth=10):
    """Exact : F > 0 sur [t0,t0+h]x[w0,w0+g] ? Borne inferieure en base monomiale :
    sur [0,1]^2, G >= G(0,0) + somme des coefficients negatifs d'ordre >= 1 ; subdivision sinon."""
    G = shift_box(F, t0, h, w0, g)
    lb = G.get((0, 0), Fr(0)) + sum(v for k, v in G.items() if k != (0, 0) and v < 0)
    if lb > 0:
        return True
    if G.get((0, 0), Fr(0)) <= 0 or depth == 0:
        return False
    return all(pos_box(F, t0 + a * h / 2, h / 2, w0 + b * g / 2, g / 2, depth - 1) for a in (0, 1) for b in (0, 1))

def fval1(p, xs):
    c = [float(v) for v in p]
    return np.polynomial.polynomial.polyval(xs, c)

# ---------- verification ----------
def check(V, c, U, ro, ri, mode, sigma, do_S=True, sample=True):
    p = len(U)
    rep = {'ok': True, 'echecs': [], 'deg_L': set(), 'deg_T': set(), 'bideg_S': set(),
           'min_L': np.inf, 'min_T': np.inf, 'min_S': np.inf, 'S_resultant_inconclusif': 0}
    def fail(m):
        rep['ok'] = False; rep['echecs'].append(m)
    xs = np.linspace(0, 1, 401)
    # (G)
    dets = [U[k][0] * U[(k + 1) % p][1] - U[k][1] * U[(k + 1) % p][0] for k in range(p)]
    dots = [U[k][0] * U[(k + 1) % p][0] + U[k][1] * U[(k + 1) % p][1] for k in range(p)]
    if not all(d > 0 for d in dets):
        fail('G: det')
    ang = sum(float(np.arctan2(float(dets[k]), float(dots[k]))) for k in range(p))
    if abs(ang - 2 * np.pi) > 1e-6:
        fail('G: tour (somme des angles = %r)' % ang)
    if not all(0 < ri[k] < ro[k] for k in range(p)):
        fail('G: anneau')
    for k in range(p):
        k1 = (k + 1) % p
        # (L) normale exacte par a.(A-c) = a.(B-c) = 1 (Cramer ; formule independante de minvT)
        for curve, rho in ((0, ro), (1, ri)):
            s = (-1 if mode == 'attr' else 1) * (1 if curve == 0 else -1)
            A = (rho[k] * U[k][0], rho[k] * U[k][1]); B = (rho[k1] * U[k1][0], rho[k1] * U[k1][1])
            d = A[0] * B[1] - A[1] * B[0]
            a = ((B[1] - A[1]) / d, (A[0] - B[0]) / d)
            assert a[0] * A[0] + a[1] * A[1] == 1 and a[0] * B[0] + a[1] * B[1] == 1
            px = [c[0] + A[0], B[0] - A[0]]; py = [c[1] + A[1], B[1] - A[1]]
            f = pscal(Fr(s), padd(pscal(a[0], compose_1(V[0], px, py)), pscal(a[1], compose_1(V[1], px, py))))
            rep['deg_L'].add(len(f) - 1)
            if sample:
                rep['min_L'] = min(rep['min_L'], float(np.min(fval1(f, xs))))
            if not pos01(f):
                fail('L courbe %d secteur %d' % (curve, k))
        # (T)
        px = [c[0] + ri[k] * U[k][0], (ro[k] - ri[k]) * U[k][0]]; py = [c[1] + ri[k] * U[k][1], (ro[k] - ri[k]) * U[k][1]]
        f = pscal(Fr(sigma), padd(pscal(-U[k][1], compose_1(V[0], px, py)), pscal(U[k][0], compose_1(V[1], px, py))))
        rep['deg_T'].add(len(f) - 1)
        if sample:
            rep['min_T'] = min(rep['min_T'], float(np.min(fval1(f, xs))))
        if not pos01(f):
            fail('T tranche %d' % k)
        # (S)
        if do_S:
            # X = c + (1-t) r_k(w) u_k + t r_k1(w) u_k1 ; r(w) = ri + w (ro - ri)
            def coord(e):
                a0, a1 = ri[k] * U[k][e], (ro[k] - ri[k]) * U[k][e]
                b0, b1 = ri[k1] * U[k1][e], (ro[k1] - ri[k1]) * U[k1][e]
                d_ = {(0, 0): c[e] + a0, (0, 1): a1, (1, 0): b0 - a0, (1, 1): b1 - a1}
                return {kk: v for kk, v in d_.items() if v != 0}
            PX, PY = coord(0), coord(1)
            n0, n1 = -(U[k][1] + U[k1][1]), U[k][0] + U[k1][0]
            F = bscal(Fr(sigma), badd(bscal(n0, compose_b(V[0], PX, PY)), bscal(n1, compose_b(V[1], PX, PY))))
            rep['bideg_S'].add((max(i for i, _ in F), max(j for _, j in F)))
            okb = all(pos01(restrict(F, var, val)) for var in (0, 1) for val in (0, 1))
            R = resultant_w(F)
            oki = R is not None and nonvanishing01(R)
            if not oki:
                R2 = resultant_w(swap(F))
                oki = R2 is not None and nonvanishing01(R2)
                if not oki:
                    rep['S_resultant_inconclusif'] += 1
                    # repli exact : bornes en base monomiale sur sous-carres dyadiques (pas Bernstein)
                    oki = okb = pos_box(F)
                    rep['S_repli_monomial'] = rep.get('S_repli_monomial', 0) + int(bool(oki))
            if sample:
                tt = np.linspace(0, 1, 201)
                Cm = np.zeros((4 + 1, 4 + 1))
                for (i, j), v in F.items():
                    Cm[i, j] = float(v)
                m = float(np.min(np.polynomial.polynomial.polygrid2d(tt, tt, Cm)))
                rep['min_S'] = min(rep['min_S'], m)
                if m <= 0:
                    fail('S echantillon secteur %d' % k)
            if not (okb and oki):
                fail('S exact secteur %d (bord %s, interieur %s)' % (k, okb, oki))
    return rep


if __name__ == '__main__':
    # auto-tests du comptage de Sturm et du resultant
    assert sturm_count([Fr(-1, 8), Fr(1), Fr(-2), Fr(1)][:0] or pmul([Fr(-1, 3), Fr(1)], [Fr(-2, 3), Fr(1)])) == 2
    assert pos01(padd(pmul([Fr(-1, 2), Fr(1)], [Fr(-1, 2), Fr(1)]), [Fr(1, 1000)]))          # (t-1/2)^2 + 1e-3
    assert not pos01(padd(pmul([Fr(-1, 2), Fr(1)], [Fr(-1, 2), Fr(1)]), [Fr(-1, 1000)]))     # (t-1/2)^2 - 1e-3
    assert not pos01(pmul([Fr(-1, 2), Fr(1)], [Fr(-1, 2), Fr(1)]))                           # racine double
    Ftest = {(2, 0): Fr(1), (1, 0): Fr(-1), (0, 2): Fr(1), (0, 1): Fr(-1), (0, 0): Fr(1, 2) - Fr(1, 100)}  # cercle interieur
    assert all(pos01(restrict(Ftest, v, a)) for v in (0, 1) for a in (0, 1)) and not nonvanishing01(resultant_w(Ftest))
    print('auto-tests Sturm / resultant : OK')

    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from planar import run, verify, cert1, bern1
    # test de cert1 sur des cas limites
    for name, f, attendu in (('(t-1/2)^2+1e-3', lambda t: (t - Fr(1, 2))**2 + Fr(1, 1000), True),
                             ('(t-1/2)^2-1e-3', lambda t: (t - Fr(1, 2))**2 - Fr(1, 1000), False),
                             ('(t-1/2)^2', lambda t: (t - Fr(1, 2))**2, False),
                             ('(t-1/3)^2(t+1)+1e-6', lambda t: (t - Fr(1, 3))**2 * (t + 1) + Fr(1, 10**6), True)):
        print('  cert1 %-22s -> %s (attendu %s)' % (name, cert1(bern1(f, 3))[0], attendu))

    V = [{(0, 1): Fr(1)}, {(0, 1): Fr(1), (2, 1): Fr(-1), (1, 0): Fr(-1)}]
    c = (Fr(0), Fr(0))
    t0 = time.time()
    out, cert = run('VdP', V, c, [2.0, 0.0], 96, 0.05, 0.3, 'attr')
    print('run(): ok =', out.get('ok'), ' delta_lp =', out.get('delta_lp'), ' sigma =', out.get('sigma'),
          ' marges verify =', out.get('marges'), ' subdiv =', out.get('subdiv'), ' echecs =', out.get('echecs'),
          ' (%.1f s)' % (time.time() - t0))
    U = [(Fr(a), Fr(b)) for a, b in cert['rayons']]
    ro = [Fr(v) for v in cert['rho_ext']]
    ri = [Fr(v) for v in cert['rho_int']]
    sig = cert['sigma']
    Rn = cert['R_num']
    print('rho_ext/R_num in [%.4f, %.4f], rho_int/R_num in [%.4f, %.4f]' % (
        min(float(a) / b for a, b in zip(ro, Rn)), max(float(a) / b for a, b in zip(ro, Rn)),
        min(float(a) / b for a, b in zip(ri, Rn)), max(float(a) / b for a, b in zip(ri, Rn))))
    t0 = time.time()
    rep = check(V, c, U, ro, ri, 'attr', sig)
    print('RAPPORTEUR : ok =', rep['ok'], ' echecs =', rep['echecs'][:5])
    print('  degres L', rep['deg_L'], ' T', rep['deg_T'], ' bidegres S', rep['bideg_S'],
          ' S resultant inconclusif :', rep['S_resultant_inconclusif'])
    print('  S : secteurs certifies par le repli monomial :', rep.get('S_repli_monomial', 0))
    print('  minima echantillonnes : L %.6g  T %.6g  S %.6g   (%.1f s)' % (rep['min_L'], rep['min_T'], rep['min_S'], time.time() - t0))

    def both(label, U_, ro_, ri_, mode_, sig_):
        a = verify(V, c, U_, ro_, ri_, mode_, sig_)
        b = check(V, c, U_, ro_, ri_, mode_, sig_, sample=False)
        print('MUTATION %-32s verify ok=%s (%d echecs) | rapporteur ok=%s (%d echecs)' % (
            label, a['ok'], len(a.get('echecs', [])), b['ok'], len(b['echecs'])))
        return a, b
    both('sigma inverse', U, ro, ri, 'attr', -sig)
    both("mode 'rep' sur anneau attractif", U, ro, ri, 'rep', sig)
    for fac in (Fr(21, 20), Fr(101, 100)):
        ro2 = list(ro); ro2[10] = ro[10] * fac
        a, b = both('rho_ext[10] x %s' % fac, U, ro2, ri, 'attr', sig)
        print('    echecs verify :', a.get('echecs'), '| rapporteur :', b['echecs'])
    ri2 = list(ri); ri2[40] = ri[40] * Fr(9, 10)
    a, b = both('rho_int[40] x 9/10', U, ro, ri2, 'attr', sig)
    print('    echecs verify :', a.get('echecs'), '| rapporteur :', b['echecs'])
