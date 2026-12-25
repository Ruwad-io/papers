# planar.py -- Blocs isolants segmentes automatiques, cas plan.
# Gabarit : deux jauges polygonales (sommets sur p rayons issus de c), anneau B entre les deux,
# decoupe en p secteurs (segments).  Inconnues du LP : inverses des rayons m_k = 1/rho_k.
# Verification : arithmetique rationnelle exacte (forme de Bernstein), independante du LP.
import json, math
from fractions import Fraction as Fr
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.integrate import solve_ivp

# ---------- polynomes (dictionnaires {(i,j): coef}) ----------
def peval(P, x, y):
    return sum(c * x**i * y**j for (i, j), c in P.items())

def pdeg(P):
    return max(i + j for (i, j) in P)

# ---------- Bernstein ----------
_AINV = {}
def ainv(D):
    """Inverse exacte de la matrice de collocation de Bernstein aux noeuds i/D."""
    if D in _AINV:
        return _AINV[D]
    n = D + 1
    A = [[Fr(comb(D, j)) * Fr(i, D)**j * (1 - Fr(i, D))**(D - j) for j in range(n)] for i in range(n)]
    M = [row[:] + [Fr(int(i == j)) for j in range(n)] for i, row in enumerate(A)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [v / pv for v in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [a - f * b for a, b in zip(M[r], M[col])]
    _AINV[D] = [row[n:] for row in M]
    return _AINV[D]

def bern1(f, D):
    """Coefficients de Bernstein exacts de t -> f(t), polynome de degre <= D sur [0,1]."""
    Ai = ainv(D)
    vals = [f(Fr(i, D)) for i in range(D + 1)]
    return [sum(Ai[i][j] * vals[j] for j in range(D + 1)) for i in range(D + 1)]

def bern2(f, D):
    """Coefficients de Bernstein exacts de (t,w) -> f(t,w), bidegre <= (D,D) sur [0,1]^2."""
    Ai = ainv(D)
    n = D + 1
    vals = [[f(Fr(i, D), Fr(j, D)) for j in range(n)] for i in range(n)]
    tmp = [[sum(Ai[i][a] * vals[a][j] for a in range(n)) for j in range(n)] for i in range(n)]
    return [[sum(tmp[i][b] * Ai[j][b] for b in range(n)) for j in range(n)] for i in range(n)]

def split1(b):
    """de Casteljau en 1/2 : deux listes de coefficients."""
    left, right, cur = [b[0]], [b[-1]], list(b)
    while len(cur) > 1:
        cur = [(cur[i] + cur[i + 1]) / 2 for i in range(len(cur) - 1)]
        left.append(cur[0]); right.append(cur[-1])
    return left, right[::-1]

def cert1(b, depth=8):
    """Certifie b > 0 sur [0,1]. Renvoie (ok, marge_min, nb_subdivisions)."""
    if min(b) > 0:
        return True, min(b), 0
    if b[0] <= 0 or b[-1] <= 0 or depth == 0:
        return False, min(b), 0
    l, r = split1(b)
    o1, m1, s1 = cert1(l, depth - 1)
    if not o1:
        return False, m1, s1
    o2, m2, s2 = cert1(r, depth - 1)
    return o2, min(m1, m2), s1 + s2 + 1

def cert2(C, depth=6):
    """Certifie C > 0 sur [0,1]^2 (coefficients tensoriels)."""
    mn = min(min(r) for r in C)
    if mn > 0:
        return True, mn, 0
    if min(C[0][0], C[0][-1], C[-1][0], C[-1][-1]) <= 0 or depth == 0:
        return False, mn, 0
    rows = [split1(r) for r in C]                       # coupe en w
    halves = ([r[0] for r in rows], [r[1] for r in rows])
    tot, marg = 1, None
    for H in halves:
        cols = [split1([H[i][j] for i in range(len(H))]) for j in range(len(H[0]))]  # coupe en t
        for side in (0, 1):
            Csub = [[cols[j][side][i] for j in range(len(cols))] for i in range(len(H))]
            o, m, s = cert2(Csub, depth - 1)
            if not o:
                return False, m, tot + s
            marg = m if marg is None else min(marg, m)
            tot += s
    return True, marg, tot

# ---------- geometrie ----------
def rays(p, bits=10):
    q = 2**bits
    return [(Fr(round(math.cos(2 * math.pi * k / p) * q), q), Fr(round(math.sin(2 * math.pi * k / p) * q), q)) for k in range(p)]

def cycle_radii(V, c, U, x0, T_trans=60.0, T_run=40.0, sense=1.0):
    """Rayons (en unites de |u_k|) du cycle numerique le long des rayons. sense=-1 : temps renverse."""
    f = lambda t, z: [sense * float(peval(V[0], z[0], z[1])), sense * float(peval(V[1], z[0], z[1]))]
    s1 = solve_ivp(f, [0, T_trans], x0, rtol=1e-11, atol=1e-12)
    s2 = solve_ivp(f, [0, T_run], s1.y[:, -1], rtol=1e-11, atol=1e-12, dense_output=True)
    ts = np.linspace(0, T_run, 400001)
    Z = s2.sol(ts)
    dx, dy = Z[0] - float(c[0]), Z[1] - float(c[1])
    ang = np.unwrap(np.arctan2(dy, dx)); rad = np.hypot(dx, dy)
    R = []
    for (ux, uy) in U:
        a = math.atan2(float(uy), float(ux))
        # derniere traversee de l'angle a (mod 2 pi)
        kk = np.floor((ang - a) / (2 * np.pi))
        idx = np.nonzero(np.diff(kk) != 0)[0]
        i = idx[-1]
        R.append(float(rad[i] + rad[i + 1]) / 2 / math.hypot(float(ux), float(uy)))
    return R

def cellmap(c, uk, uk1, lo_k, hi_k, lo_k1, hi_k1):
    """Parametrage bilineaire de la cellule du secteur entre les rayons k et k+1."""
    def X(t, w):
        rk = lo_k + w * (hi_k - lo_k); rk1 = lo_k1 + w * (hi_k1 - lo_k1)
        return (c[0] + (1 - t) * rk * uk[0] + t * rk1 * uk1[0], c[1] + (1 - t) * rk * uk[1] + t * rk1 * uk1[1])
    return X

def minvT(uk, uk1):
    """a = Minv @ (m_k, m_{k+1}) ou a.u_k = m_k et a.u_{k+1} = m_{k+1}."""
    det = uk[0] * uk1[1] - uk[1] * uk1[0]
    return [[uk1[1] / det, -uk[1] / det], [-uk1[0] / det, uk[0] / det]]

# ---------- LP ----------
def solve_lp(V, c, U, R, eta_lo, eta_hi, mode):
    """mode 'attr' : faces laterales entrantes ; 'rep' : sortantes. Maximise la marge delta."""
    p, D = len(U), max(pdeg(V[0]), pdeg(V[1]))
    Ai = np.array([[float(v) for v in r] for r in ainv(D)])
    cf = [float(c[0]), float(c[1])]; Uf = [(float(a), float(b)) for a, b in U]
    nodes = [i / D for i in range(D + 1)]
    rows, rhs, bounds = [], [], [None] * (2 * p)
    for curve in (0, 1):                                  # 0 : externe, 1 : interne
        s = (-1 if mode == 'attr' else 1) * (1 if curve == 0 else -1)
        lo = [R[k] * (1 + eta_lo) if curve == 0 else R[k] * (1 - eta_hi) for k in range(p)]
        hi = [R[k] * (1 + eta_hi) if curve == 0 else R[k] * (1 - eta_lo) for k in range(p)]
        for k in range(p):
            bounds[curve * p + k] = (1 / hi[k], 1 / lo[k])
            k1 = (k + 1) % p
            X = cellmap(cf, Uf[k], Uf[k1], lo[k], hi[k], lo[k1], hi[k1])
            vals = np.array([[[float(peval(V[j], *X(t, w))) for w in nodes] for t in nodes] for j in (0, 1)])
            B = [Ai @ vals[j] @ Ai.T for j in (0, 1)]
            Mi = np.array(minvT(Uf[k], Uf[k1]))
            for i in range(D + 1):
                for j in range(D + 1):
                    co = s * (np.array([B[0][i, j], B[1][i, j]]) @ Mi)
                    row = np.zeros(2 * p + 1)
                    row[curve * p + k] -= co[0]; row[curve * p + k1] -= co[1]; row[-1] = 1.0
                    rows.append(row); rhs.append(0.0)
    cost = np.zeros(2 * p + 1); cost[-1] = -1.0
    res = linprog(cost, A_ub=np.array(rows), b_ub=np.array(rhs), bounds=bounds + [(None, 10.0)], method='highs')
    if res.status != 0:
        return None, None
    return res.x[:2 * p], res.x[-1]

# ---------- verification exacte ----------
def verify(V, c, U, rho_out, rho_in, mode, sigma):
    """Verifie en arithmetique rationnelle les hypotheses du theoreme pour l'anneau polygonal.
    sigma = +1 si le flot tourne dans le sens direct, -1 sinon."""
    p, D = len(U), max(pdeg(V[0]), pdeg(V[1]))
    rep = {'p': p, 'mode': mode, 'ok': True, 'subdiv': 0}
    def fail(msg):
        rep['ok'] = False; rep.setdefault('echecs', []).append(msg)
    # (G) geometrie : secteurs convexes, un seul tour, anneau non degenere
    if not all(U[k][0] * U[(k + 1) % p][1] - U[k][1] * U[(k + 1) % p][0] > 0 for k in range(p)): fail('angles')
    if sum(1 for k in range(p) if U[k][1] < 0 and U[(k + 1) % p][1] >= 0) != 1: fail('tour')
    if not all(0 < rho_in[k] < rho_out[k] for k in range(p)): fail('anneau')
    P = lambda rho, k: (c[0] + rho[k] * U[k][0], c[1] + rho[k] * U[k][1])
    marg = {'lateral': None, 'tranche': None, 'segment': None}
    def upd(key, m):
        marg[key] = m if marg[key] is None else min(marg[key], m)
    for k in range(p):
        k1 = (k + 1) % p
        # (L) faces laterales : signe de la derivee de Lie de la jauge sur l'arete reelle
        for curve, rho in ((0, rho_out), (1, rho_in)):
            s = (-1 if mode == 'attr' else 1) * (1 if curve == 0 else -1)
            A, B = P(rho, k), P(rho, k1)
            Mi = minvT(U[k], U[k1])
            mk, mk1 = 1 / rho[k], 1 / rho[k1]
            a = (Mi[0][0] * mk + Mi[0][1] * mk1, Mi[1][0] * mk + Mi[1][1] * mk1)
            f = lambda t: s * (a[0] * peval(V[0], A[0] + t * (B[0] - A[0]), A[1] + t * (B[1] - A[1]))
                               + a[1] * peval(V[1], A[0] + t * (B[0] - A[0]), A[1] + t * (B[1] - A[1])))
            ok, m, sd = cert1(bern1(f, D)); rep['subdiv'] += sd; upd('lateral', m)
            if not ok: fail(f'laterale {curve} secteur {k}')
        # (T) tranche Pi_k : sigma * n_k . V > 0 avec n_k = J u_k
        n = (-U[k][1], U[k][0])
        f = lambda w: sigma * (n[0] * peval(V[0], c[0] + (rho_in[k] + w * (rho_out[k] - rho_in[k])) * U[k][0], c[1] + (rho_in[k] + w * (rho_out[k] - rho_in[k])) * U[k][1])
                               + n[1] * peval(V[1], c[0] + (rho_in[k] + w * (rho_out[k] - rho_in[k])) * U[k][0], c[1] + (rho_in[k] + w * (rho_out[k] - rho_in[k])) * U[k][1]))
        ok, m, sd = cert1(bern1(f, D)); rep['subdiv'] += sd; upd('tranche', m)
        if not ok: fail(f'tranche {k}')
        # (S) segment : W_k(x) = sigma * nb . x strictement croissante le long du flot sur le secteur
        nb = (-(U[k][1] + U[k1][1]), U[k][0] + U[k1][0])
        X = cellmap(c, U[k], U[k1], rho_in[k], rho_out[k], rho_in[k1], rho_out[k1])
        f2 = lambda t, w: sigma * (nb[0] * peval(V[0], *X(t, w)) + nb[1] * peval(V[1], *X(t, w)))
        ok, m, sd = cert2(bern2(f2, D)); rep['subdiv'] += sd; upd('segment', m)
        if not ok: fail(f'segment {k}')
    rep['marges'] = {k: float(v) for k, v in marg.items() if v is not None}
    return rep

def run(name, V, c, x0, p, eta_lo, eta_hi, mode, sense=1.0, bits=24):
    U = rays(p)
    R = cycle_radii(V, c, U, x0, sense=sense)
    m, delta = solve_lp(V, c, U, R, eta_lo, eta_hi, mode)
    out = {'nom': name, 'p': p, 'eta': [eta_lo, eta_hi], 'mode': mode, 'delta_lp': delta}
    if m is None or delta <= 0:
        out['ok'] = False
        return out, None
    q = 2**bits
    rho_out = [1 / Fr(round(v * q), q) for v in m[:p]]
    rho_in = [1 / Fr(round(v * q), q) for v in m[p:]]
    # sens de rotation numerique
    xr = (float(c[0]) + R[0] * float(U[0][0]), float(c[1]) + R[0] * float(U[0][1]))
    sig = 1 if (-float(U[0][1]) * float(peval(V[0], *xr)) + float(U[0][0]) * float(peval(V[1], *xr))) > 0 else -1
    rep = verify(V, c, U, rho_out, rho_in, mode, sig)
    out.update(rep); out['sigma'] = sig
    out['Lefschetz'] = 1 if mode == 'attr' else -1
    cert = {'nom': name, 'centre': [str(c[0]), str(c[1])], 'rayons': [[str(a), str(b)] for a, b in U],
            'rho_ext': [str(v) for v in rho_out], 'rho_int': [str(v) for v in rho_in], 'mode': mode, 'sigma': sig,
            'R_num': R}
    return out, cert
