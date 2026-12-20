# vdp_sweep.py -- Recherche de la courbe polygonale par balayage local (sans grand programme lineaire).
# Chaque contrainte de cellule ne relie que m_k et m_{k+1} (m = 1/rayon) : on calcule, cellule par cellule
# (vectorise, donc parallele), les 16 demi-plans ; puis on propage des intervalles autour de la boucle.
# La verification exacte (vdp_amp.verify_curve) reste arete par arete et independante de ce solveur.
import math, numpy as np
import planar as PL

def cell_coeffs(Vf, U, LO, HI, curve):
    """Coefficients (p, 16, 2) : la cellule k impose co[k,i,0]*m_k + co[k,i,1]*m_{k+1} >= delta.
    Bernstein de degre 3 sur la cellule bilineaire (identique a vdp_amp.lp_curve_sparse), vectorise."""
    p = len(U); D = 3
    Ai = np.array([[float(v) for v in r] for r in PL.ainv(D)])
    Uf = np.array([(float(a), float(b)) for a, b in U]); U1 = np.roll(Uf, -1, axis=0)
    LO = np.asarray(LO); HI = np.asarray(HI); LO1 = np.roll(LO, -1); HI1 = np.roll(HI, -1)
    s = -1.0 if curve == 0 else 1.0
    nodes = np.arange(D + 1) / D
    t = nodes[:, None]; w = nodes[None, :]
    rk = LO[:, None, None] + w * (HI - LO)[:, None, None]
    rk1 = LO1[:, None, None] + w * (HI1 - LO1)[:, None, None]
    X = (1 - t) * rk * Uf[:, 0, None, None] + t * rk1 * U1[:, 0, None, None]
    Y = (1 - t) * rk * Uf[:, 1, None, None] + t * rk1 * U1[:, 1, None, None]
    def ev(P):
        out = np.zeros_like(X)
        for (i, j), c in P.items():
            out += c * X ** i * Y ** j
        return out
    B0 = np.einsum('ia,kab,jb->kij', Ai, ev(Vf[0]), Ai)
    B1 = np.einsum('ia,kab,jb->kij', Ai, ev(Vf[1]), Ai)
    det = Uf[:, 0] * U1[:, 1] - Uf[:, 1] * U1[:, 0]
    Mi = np.stack([np.stack([U1[:, 1] / det, -Uf[:, 1] / det], -1),
                   np.stack([-U1[:, 0] / det, Uf[:, 0] / det], -1)], 1)     # (p,2,2)
    co = s * np.einsum('kijc,kcd->kijd', np.stack([B0, B1], -1), Mi)
    return co.reshape(p, (D + 1) ** 2, 2)

def clip(poly, a, b, d):
    """Coupe le polygone convexe (liste de points) par a*x + b*y >= d."""
    out = []; n = len(poly)
    for i in range(n):
        P, Q = poly[i], poly[(i + 1) % n]
        fp, fq = a * P[0] + b * P[1] - d, a * Q[0] + b * Q[1] - d
        if fp >= 0: out.append(P)
        if (fp >= 0) != (fq >= 0):
            tt = fp / (fp - fq); out.append((P[0] + tt * (Q[0] - P[0]), P[1] + tt * (Q[1] - P[1])))
    return out

def _fixed(co_k, x, box, delta, col):
    """Cas degenere : une des deux variables fixee a x ; renvoie l'intervalle de l'autre (analytique)."""
    lo, hi = box
    for row in co_k:
        a, b = (row[0], row[1]) if col == 0 else (row[1], row[0])   # a : coef de la variable fixee
        r = delta - a * x
        if b > 0: lo = max(lo, r / b)
        elif b < 0: hi = min(hi, r / b)
        elif r > 0: return None
    return (lo, hi) if lo <= hi else None

def step(co_k, I, box1, delta):
    """Intervalle des m_{k+1} admissibles quand m_k parcourt I."""
    if I[1] - I[0] <= 1e-14 * abs(I[0]):
        return _fixed(co_k, 0.5 * (I[0] + I[1]), box1, delta, 0)
    poly = [(I[0], box1[0]), (I[1], box1[0]), (I[1], box1[1]), (I[0], box1[1])]
    for (a, b) in co_k:
        poly = clip(poly, a, b, delta)
        if not poly: return None
    ys = [q[1] for q in poly]; return (min(ys), max(ys))

def step_back(co_k, J, box0, delta):
    """Intervalle des m_k a partir desquels on peut atteindre J (pour m_{k+1})."""
    if J[1] - J[0] <= 1e-14 * abs(J[0]):
        return _fixed(co_k, 0.5 * (J[0] + J[1]), box0, delta, 1)
    poly = [(box0[0], J[0]), (box0[1], J[0]), (box0[1], J[1]), (box0[0], J[1])]
    for (a, b) in co_k:
        poly = clip(poly, a, b, delta)
        if not poly: return None
    xs = [q[0] for q in poly]; return (min(xs), max(xs))

def sweep(co, LO, HI, delta, start=0, iters=6):
    """Cherche m avec co[k] . (m_k, m_{k+1}) >= delta pour tout k. Renvoie (m, None) ou (None, k_echec)."""
    p = len(co); box = [(1 / HI[k], 1 / LO[k]) for k in range(p)]
    I0 = box[start]
    for _ in range(iters):
        I = I0
        for j in range(p):
            k = (start + j) % p
            I = step(co[k], I, box[(k + 1) % p], delta)
            if I is None: return None, k
        new = (max(I0[0], I[0]), min(I0[1], I[1]))
        if new[0] > new[1]: return None, start
        if abs(new[0] - I0[0]) + abs(new[1] - I0[1]) < 1e-15: break
        I0 = new
    # extraction : m_start au milieu de I0, intervalles arriere B_k, puis choix avant au milieu
    m0 = 0.5 * (I0[0] + I0[1])
    B = [None] * p; B[start] = (m0, m0); J = (m0, m0)
    for j in range(p - 1, 0, -1):
        k = (start + j) % p
        J = step_back(co[k], J, box[k], delta)
        if J is None: return None, k
        B[k] = J
    m = np.zeros(p); m[start] = m0; cur = m0
    for j in range(1, p):
        k = (start + j) % p; km = (k - 1) % p
        I = step(co[km], (cur, cur), box[k], delta)
        if I is None: return None, km
        lo_, hi_ = max(I[0], B[k][0]), min(I[1], B[k][1])
        if lo_ > hi_: return None, km
        cur = 0.5 * (lo_ + hi_); m[k] = cur
    return m, None

def margin(co, m):
    p = len(co); mm = np.stack([m, np.roll(m, -1)], -1)
    return (co * mm[:, None, :]).sum(-1).min(-1)

def loop_image(co, box, x, start=0):
    """Intervalle des valeurs de m_start atteignables apres un tour en partant de m_start = x (ou None)."""
    p = len(co); I = (x, x)
    for j in range(p):
        k = (start + j) % p
        I = step(co[k], I, box[(k + 1) % p], 0.0 if False else _DELTA[0])
        if I is None: return None, k
    return I, None

_DELTA = [0.0]

def sweep2(co, LO, HI, delta, start=0, ngrid=41):
    """Comme sweep, mais cherche explicitement x avec x dans l'image d'un tour (grille puis dichotomie)."""
    _DELTA[0] = delta
    p = len(co); box = [(1 / HI[k], 1 / LO[k]) for k in range(p)]
    a, b = box[start]; best = None; lastfail = None
    xs = np.linspace(a, b, ngrid)
    found = None
    for x in xs:
        I, kf = loop_image(co, box, x, start)
        if I is None: lastfail = kf; continue
        if I[0] <= x <= I[1]: found = x; break
        best = (x, I)
    if found is None:
        return None, lastfail if lastfail is not None else start
    m0 = found
    B = [None] * p; J = (m0, m0)
    for j in range(p - 1, 0, -1):
        k = (start + j) % p
        J = step_back(co[k], J, box[k], delta)
        if J is None: return None, k
        B[k] = J
    m = np.zeros(p); m[start] = m0; cur = m0
    for j in range(1, p):
        k = (start + j) % p; km = (k - 1) % p
        I = step(co[km], (cur, cur), box[k], delta)
        if I is None: return None, km
        lo_, hi_ = max(I[0], B[k][0]), min(I[1], B[k][1])
        if lo_ > hi_: return None, km
        cur = 0.5 * (lo_ + hi_); m[k] = cur
    return m, None
