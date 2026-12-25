# vdp_amp.py -- Bornes d'amplitude certifiees pour le cycle de van der Pol par anneau polygonal.
# Reprend planar.py (meme LP, meme verification exacte) avec : choix des courbes (externe/interne
# separement), rayons a 20 bits, et parametre mu traite par intervalles (champ affine en mu).
import math, numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
import planar as PL

def vdp(mu):
    """x' = y, y' = -x + mu (1 - x^2) y  (coordonnees standard)."""
    return [{(0, 1): Fr(1)}, {(1, 0): Fr(-1), (0, 1): Fr(mu), (2, 1): -Fr(mu)}]

def rays(p, bits=20):
    return PL.rays(p, bits)

def lp_curve(Vs, U, R, eta_lo, eta_hi, curve, LO=None, HI=None):
    """LP sur une seule courbe. curve 0 = externe (flot entrant), 1 = interne (flot sortant vers l'exterieur).
    Vs : liste de champs (un par valeur de mu ; le champ etant affine en mu, les extremites suffisent)."""
    p = len(U); D = 3
    Ai = np.array([[float(v) for v in r] for r in PL.ainv(D)])
    Uf = [(float(a), float(b)) for a, b in U]; nodes = [i / D for i in range(D + 1)]
    s = -1 if curve == 0 else 1
    lo = [R[k] * (1 + eta_lo) if curve == 0 else R[k] * (1 - eta_hi) for k in range(p)]
    hi = [R[k] * (1 + eta_hi) if curve == 0 else R[k] * (1 - eta_lo) for k in range(p)]
    if LO is not None:
        lo, hi = list(LO), list(HI)
    rows = []
    for V in Vs:
        Vf = [{k: float(v) for k, v in P.items()} for P in V]
        for k in range(p):
            k1 = (k + 1) % p
            X = PL.cellmap((0.0, 0.0), Uf[k], Uf[k1], lo[k], hi[k], lo[k1], hi[k1])
            vals = np.array([[[PL.peval(Vf[j], *X(t, w)) for w in nodes] for t in nodes] for j in (0, 1)])
            B = [Ai @ vals[j] @ Ai.T for j in (0, 1)]
            Mi = np.array(PL.minvT(Uf[k], Uf[k1]))
            for i in range(D + 1):
                for j in range(D + 1):
                    co = s * (np.array([B[0][i, j], B[1][i, j]]) @ Mi)
                    row = np.zeros(p + 1); row[k] -= co[0]; row[k1] -= co[1]; row[-1] = 1.0
                    rows.append(row)
    cost = np.zeros(p + 1); cost[-1] = -1.0
    bounds = [(1 / hi[k], 1 / lo[k]) for k in range(p)] + [(None, 10.0)]
    res = linprog(cost, A_ub=np.array(rows), b_ub=np.zeros(len(rows)), bounds=bounds, method='highs')
    if res.status != 0:
        return None, None
    return res.x[:p], res.x[-1]

def verify_curve(Vs, U, rho, curve):
    """Verification exacte (rationnels, Bernstein) de la condition (L) sur chaque arete, pour chaque champ."""
    p = len(U); s = -1 if curve == 0 else 1; marg = None; fails = []; sub = 0
    for V in Vs:
        for k in range(p):
            k1 = (k + 1) % p
            A = (rho[k] * U[k][0], rho[k] * U[k][1]); B = (rho[k1] * U[k1][0], rho[k1] * U[k1][1])
            Mi = PL.minvT(U[k], U[k1]); mk, mk1 = 1 / rho[k], 1 / rho[k1]
            a = (Mi[0][0] * mk + Mi[0][1] * mk1, Mi[1][0] * mk + Mi[1][1] * mk1)
            f = lambda t: s * (a[0] * PL.peval(V[0], A[0] + t * (B[0] - A[0]), A[1] + t * (B[1] - A[1]))
                               + a[1] * PL.peval(V[1], A[0] + t * (B[0] - A[0]), A[1] + t * (B[1] - A[1])))
            ok, m, sd = PL.cert1(PL.bern1(f, 3), depth=12); sub += sd
            marg = m if marg is None else min(marg, m)
            if not ok: fails.append(k)
    return {'ok': not fails, 'marge': float(marg), 'echecs': fails[:5], 'n_echecs': len(fails), 'subdiv': sub}

def geometry_ok(U):
    p = len(U)
    conv = all(U[k][0] * U[(k + 1) % p][1] - U[k][1] * U[(k + 1) % p][0] > 0 for k in range(p))
    tour = sum(1 for k in range(p) if U[k][1] < 0 and U[(k + 1) % p][1] >= 0) == 1
    return conv and tour

def neighbour_radii(V, U, x0, turns=1, sense=1.0):
    """Rayons, le long des rayons U, d'une trajectoire numerique partant de x0 (un tour, sans transitoire).
    Sert de gabarit : une orbite voisine du cycle, dont l'ecart suit l'equation variationnelle."""
    import numpy as np
    from scipy.integrate import solve_ivp
    Vf = [{k: float(v) for k, v in P.items()} for P in V]
    f = lambda t, z: [sense * PL.peval(Vf[0], *z), sense * PL.peval(Vf[1], *z)]
    # duree d'un tour : integrer jusqu'a revenir a l'angle initial apres un tour complet
    s = solve_ivp(f, [0, 60.0], x0, rtol=1e-12, atol=1e-13, dense_output=True, max_step=2e-3)
    Z = s.y; ang = np.unwrap(np.arctan2(Z[1], Z[0])); a0 = ang[0]
    sgn = np.sign(ang[-1] - a0)
    n = np.nonzero(sgn * (ang - a0) >= 2 * np.pi * turns)[0][0]
    ang, rad = ang[:n + 1], np.hypot(Z[0][:n + 1], Z[1][:n + 1])
    out = []
    for (ux, uy) in U:
        a = math.atan2(float(uy), float(ux))
        # premiere traversee de l'angle a apres le depart
        rel = (a - a0) % (2 * np.pi) if sgn > 0 else (a0 - a) % (2 * np.pi)
        target = a0 + sgn * rel
        i = np.nonzero(sgn * (ang - target) >= 0)[0][0]
        out.append(float(np.interp(sgn * target, sgn * ang[max(i-1,0):i+1], rad[max(i-1,0):i+1])) / math.hypot(float(ux), float(uy)))
    return out

def lp_curve_sparse(Vs, U, LO, HI, curve, dmax=10.0):
    """Meme LP que lp_curve, matrice creuse (p grand). LO, HI : bornes des rayons des sommets."""
    from scipy.sparse import coo_matrix
    p = len(U); D = 3
    Ai = np.array([[float(v) for v in r] for r in PL.ainv(D)])
    Uf = [(float(a), float(b)) for a, b in U]; nodes = np.array([i / D for i in range(D + 1)])
    s = -1 if curve == 0 else 1
    I, J, X_ = [], [], []; r = 0
    for V in Vs:
        Vf = [{k: float(v) for k, v in P.items()} for P in V]
        for k in range(p):
            k1 = (k + 1) % p
            X = PL.cellmap((0.0, 0.0), Uf[k], Uf[k1], LO[k], HI[k], LO[k1], HI[k1])
            pts = [[X(t, w) for w in nodes] for t in nodes]
            vals = np.array([[[PL.peval(Vf[j], *pts[a][b]) for b in range(D + 1)] for a in range(D + 1)] for j in (0, 1)])
            B0 = Ai @ vals[0] @ Ai.T; B1 = Ai @ vals[1] @ Ai.T
            Mi = np.array(PL.minvT(Uf[k], Uf[k1]))
            co = s * (np.stack([B0, B1], -1) @ Mi)          # (D+1, D+1, 2)
            for a in range(D + 1):
                for b in range(D + 1):
                    I += [r, r, r]; J += [k, k1, p]; X_ += [-co[a, b, 0], -co[a, b, 1], 1.0]; r += 1
    A = coo_matrix((X_, (I, J)), shape=(r, p + 1)).tocsr()
    cost = np.zeros(p + 1); cost[-1] = -1.0
    bounds = [(1 / HI[k], 1 / LO[k]) for k in range(p)] + [(None, dmax)]
    res = linprog(cost, A_ub=A, b_ub=np.zeros(r), bounds=bounds, method='highs')
    if res.status != 0:
        return None, None
    return res.x[:p], res.x[-1]

def bands(U, R, curve, near, far, theta0):
    """Bande relative etroite (near) pour |angle| < theta0 (autour du maximum de x), large (far) ailleurs."""
    LO, HI = [], []
    for k, (ux, uy) in enumerate(U):
        a = abs(math.atan2(float(uy), float(ux)))
        lo, hi = near if a < theta0 else far
        if curve == 0:
            LO.append(R[k] * (1 + lo)); HI.append(R[k] * (1 + hi))
        else:
            LO.append(R[k] * (1 - hi)); HI.append(R[k] * (1 - lo))
    return LO, HI

def rays_dense(p, extra, w, bits=24):
    """Rayons : p rayons uniformes + 'extra' rayons concentres (densite gaussienne de largeur w) autour de l'angle 0."""
    # fonction de repartition de la densite 1/(2pi) * p + extra * gauss(theta; w), inversee numeriquement
    th = np.linspace(-math.pi, math.pi, 400001)
    dens = p / (2 * math.pi) + extra * np.exp(-0.5 * (th / w) ** 2) / (w * math.sqrt(2 * math.pi))
    cdf = np.concatenate([[0], np.cumsum((dens[1:] + dens[:-1]) / 2 * np.diff(th))])
    n = int(round(cdf[-1])); targets = (np.arange(n) + 0.5) * cdf[-1] / n
    angs = np.interp(targets, cdf, th)
    angs = np.sort(np.mod(angs, 2 * math.pi))
    q = 2 ** bits
    return [(Fr(round(math.cos(a) * q), q), Fr(round(math.sin(a) * q), q)) for a in angs]

def bands_graded(U, R, curve, near, far, theta1):
    """Bande relative qui passe lineairement de 'near' (angle 0) a 'far' (|angle| >= theta1)."""
    LO, HI = [], []
    for k, (ux, uy) in enumerate(U):
        s = min(1.0, abs(math.atan2(float(uy), float(ux))) / theta1)
        lo = near[0] + s * (far[0] - near[0]); hi = near[1] + s * (far[1] - near[1])
        if curve == 0:
            LO.append(R[k] * (1 + lo)); HI.append(R[k] * (1 + hi))
        else:
            LO.append(R[k] * (1 - hi)); HI.append(R[k] * (1 - lo))
    return LO, HI
