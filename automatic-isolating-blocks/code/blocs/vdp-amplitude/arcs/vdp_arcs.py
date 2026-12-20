"""Gabarits à arcs polynomiaux pour l'amplitude du cycle de van der Pol.

Champ : x' = y, y' = -x + mu (1 - x^2) y.
Secteur k entre les rayons u_k, u_{k+1} (sens trigonométrique), u(t) = (1-t) u_k + t u_{k+1},
point x = lambda u(t), jauge g = lambda m(t), m polynôme de degré p en base de Bernstein.
Sur la courbe g = 1 (lambda = 1/m) : signe(dg/dt) = signe(G(t)) avec
    G = m^3 A0 + m^2 m' B0 + m A1 + m' B1,
A0 + w A1 = W x d, B0 + w B1 = u x W, W = V / lambda, w = lambda^2, d = u_{k+1} - u_k.
Variante « dépendant de mu » : m(t, s) affine en s, mu = mu1 + s (mu2 - mu1) ; G(t, s) bivarié.
Optimisation : LP successifs linéarisés (SLP) avec région de confiance, lignes mises à l'échelle.
"""
import numpy as np, scipy.sparse as sp
from scipy.integrate import solve_ivp
from scipy.optimize import linprog
from math import comb

SC = 1e3
QEL = 24
LP_METHOD = 'highs'


def cycle_polar(mu, n=400000):
    f = lambda t, z: [z[1], -z[0] + mu * (1 - z[0] ** 2) * z[1]]
    s = solve_ivp(f, [0, 200], [2.0, 0.0], rtol=1e-12, atol=1e-12, method='DOP853')
    z0 = s.y[:, -1]
    ev = lambda t, z: z[1]
    ev.direction = -1
    s2 = solve_ivp(f, [0, 60 + 3 * mu], z0, rtol=1e-13, atol=1e-13, method='DOP853', events=ev, dense_output=True)
    te = s2.t_events[0]
    tt = np.linspace(te[1], te[2], n)
    Z = s2.sol(tt)
    th = np.mod(np.arctan2(Z[1], Z[0]), 2 * np.pi)
    r = np.hypot(Z[0], Z[1])
    o = np.argsort(th)
    return th[o], r[o], Z[0].max(), te[2] - te[1]


def rcyc(thq, th, r):
    thp = np.concatenate([th - 2 * np.pi, th, th + 2 * np.pi])
    return np.interp(np.mod(thq, 2 * np.pi), thp, np.tile(r, 3))


def rays(K):
    a = 2 * np.pi * np.arange(K) / K
    return np.stack([np.round(np.cos(a) * 2 ** 24) / 2 ** 24, np.round(np.sin(a) * 2 ** 24) / 2 ** 24], 1)


# ---------- polynômes (vectorisés par secteur, monômes croissants) ----------
def pm(P, Q):
    R = np.zeros((P.shape[0], P.shape[1] + Q.shape[1] - 1))
    for i in range(P.shape[1]):
        R[:, i:i + Q.shape[1]] += P[:, [i]] * Q
    return R


def padd(*Ps):
    n = max(P.shape[1] for P in Ps)
    R = np.zeros((Ps[0].shape[0], n))
    for P in Ps:
        R[:, :P.shape[1]] += P
    return R


def pder(P):
    return P[:, 1:] * np.arange(1, P.shape[1])[None, :] if P.shape[1] > 1 else np.zeros((P.shape[0], 1))


def bern_mono(p):
    M = np.zeros((p + 1, p + 1))
    for j in range(p + 1):
        for k in range(j, p + 1):
            M[j, k] = comb(p, j) * comb(p - j, k - j) * (-1) ** (k - j)
    return M


def mono2bern(N):
    T = np.zeros((N + 1, N + 1))
    for i in range(N + 1):
        for j in range(i + 1):
            T[i, j] = comb(i, j) / comb(N, j)
    return T


def elev(p, q):
    E = np.zeros((q + 1, p + 1))
    for i in range(q + 1):
        for j in range(max(0, i - (q - p)), min(p, i) + 1):
            E[i, j] = comb(p, j) * comb(q - p, i - j) / comb(q, i)
    return E


def pmono(c, p):
    return c @ bern_mono(p)


def sector_polys(U, mu):
    K = len(U)
    U1 = np.roll(U, -1, axis=0)
    d = U1 - U
    ux = np.stack([U[:, 0], d[:, 0]], 1)
    uy = np.stack([U[:, 1], d[:, 1]], 1)
    dx = d[:, [0]]
    dy = d[:, [1]]
    Wx = uy
    Wy0 = -ux + mu * uy
    Wy1 = -mu * pm(pm(ux, ux), uy)

    def cross_Wd(Wxp, Wyp):
        n = max(Wxp.shape[1], Wyp.shape[1])
        a = np.zeros((K, n))
        a[:, :Wxp.shape[1]] += Wxp * dy
        a[:, :Wyp.shape[1]] -= Wyp * dx
        return a

    def cross_uW(Wxp, Wyp):
        P1 = pm(ux, Wyp)
        P2 = pm(uy, Wxp)
        n = max(P1.shape[1], P2.shape[1])
        a = np.zeros((K, n))
        a[:, :P1.shape[1]] += P1
        a[:, :P2.shape[1]] -= P2
        return a

    z = np.zeros((K, 1))
    A0 = cross_Wd(Wx, Wy0)
    A1 = cross_Wd(z, Wy1)
    B0 = cross_uW(Wx, Wy0)
    B1 = cross_uW(z, Wy1)
    D = U[:, 0] * U1[:, 1] - U[:, 1] * U1[:, 0]
    return A0, A1, B0, B1, D


def lam_of_t(U, ts, th, r, scale=1.0):
    U1 = np.roll(U, -1, axis=0)
    P = U[:, None, :] * (1 - ts)[None, :, None] + U1[:, None, :] * ts[None, :, None]
    ang = np.arctan2(P[..., 1], P[..., 0])
    return rcyc(ang, th, r) * scale / np.hypot(P[..., 0], P[..., 1])


def fit_m(U, p, lamfun):
    K = len(U)
    ts = np.linspace(0, 1, 4 * p + 5)
    mv = 1 / lamfun(ts)
    V = np.vander(ts, p + 1, increasing=True) @ bern_mono(p).T
    c = np.zeros((K, p + 1))
    c[:, 0] = mv[:, 0]
    c[:, p] = mv[:, -1]
    if p > 1:
        rhs = mv - np.outer(c[:, 0], V[:, 0]) - np.outer(c[:, p], V[:, p])
        sol, *_ = np.linalg.lstsq(V[:, 1:p], rhs.T, rcond=None)
        c[:, 1:p] = sol.T
    return c


def xmax_bern(U, p, c, q=QEL):
    U1 = np.roll(U, -1, axis=0)
    e = U[:, [0]] * (1 - np.arange(p + 1) / p) + U1[:, [0]] * (np.arange(p + 1) / p)
    E = elev(p, q)
    return ((e @ E.T) / (c @ E.T)).max()


# ---------- bivarié (t, s) ----------
def pm2(P, Q):
    R = np.zeros((P.shape[0], P.shape[1] + Q.shape[1] - 1, P.shape[2] + Q.shape[2] - 1))
    for i in range(P.shape[1]):
        for j in range(P.shape[2]):
            R[:, i:i + Q.shape[1], j:j + Q.shape[2]] += P[:, i:i + 1, j:j + 1] * Q
    return R


def padd2(*Ps):
    a = max(P.shape[1] for P in Ps)
    b = max(P.shape[2] for P in Ps)
    R = np.zeros((Ps[0].shape[0], a, b))
    for P in Ps:
        R[:, :P.shape[1], :P.shape[2]] += P
    return R


def tobern2(P, Nt, Ns):
    Q = np.zeros((P.shape[0], Nt + 1, Ns + 1))
    Q[:, :P.shape[1], :P.shape[2]] = P[:, :Nt + 1, :Ns + 1]
    return np.einsum('it,ktu,ju->kij', mono2bern(Nt), Q, mono2bern(Ns))


def lin_s(P0, P1):
    n = max(P0.shape[1], P1.shape[1])
    R = np.zeros((P0.shape[0], n, 2))
    R[:, :P0.shape[1], 0] += P0
    R[:, :P1.shape[1], 1] += P1
    R[:, :P0.shape[1], 1] -= P0
    return R


def der_t2(P):
    return P[:, 1:, :] * np.arange(1, P.shape[1])[None, :, None]


def G2_parts(U, p, mu1, mu2, cA, cB, need_lin=True):
    a = sector_polys(U, mu1)
    b = sector_polys(U, mu2)
    A0 = lin_s(a[0], b[0]); A1 = lin_s(a[1], b[1]); B0 = lin_s(a[2], b[2]); B1 = lin_s(a[3], b[3]); D = a[4]
    m = lin_s(pmono(cA, p), pmono(cB, p))
    md = der_t2(m)
    m2 = pm2(m, m)
    G0 = padd2(pm2(pm2(m2, m), A0), pm2(pm2(m2, md), B0), pm2(m, A1), pm2(md, B1))
    Nt = max(3 * p + 1, p + 3)
    Ns = 4
    G0b = tobern2(G0, Nt, Ns)
    if not need_lin:
        return G0b, None, None, D, Nt, Ns
    L1 = padd2(3 * pm2(m2, A0), 2 * pm2(pm2(m, md), B0), A1)
    L2 = padd2(pm2(m2, B0), B1)
    Bm = bern_mono(p)
    K = len(U)
    CA = np.zeros((K, Nt + 1, Ns + 1, p + 1))
    CB = np.zeros_like(CA)
    oms = np.zeros((K, 1, 2)); oms[:, 0, 0] = 1; oms[:, 0, 1] = -1
    s_ = np.zeros((K, 1, 2)); s_[:, 0, 1] = 1
    for j in range(p + 1):
        bj = np.tile(Bm[j], (K, 1))[:, :, None]
        core = padd2(pm2(bj, L1), pm2(der_t2(bj), L2))
        CA[..., j] = tobern2(pm2(core, oms), Nt, Ns)
        CB[..., j] = tobern2(pm2(core, s_), Nt, Ns)
    return G0b, CA, CB, D, Nt, Ns


def tm2(U, p, mu1, mu2, cA, cB):
    G0b, _, _, D, Nt, Ns = G2_parts(U, p, mu1, mu2, cA, cB, need_lin=False)
    return (G0b.reshape(len(U), -1).max(1) / D).max()


def slp2(U, p, mu1, mu2, cA, cB, eps, X, q=QEL, method=None):
    K = len(U)
    nper = K + K * (p - 1)
    nv = 2 * nper + 1
    idel = nv - 1

    def idx(k, j):
        if j == 0:
            return k
        if j == p:
            return (k + 1) % K
        return K + k * (p - 1) + (j - 1)

    cols = np.array([[idx(k, j) for j in range(p + 1)] for k in range(K)])
    colsB = cols + nper
    G0b, CA, CB, D, Nt, Ns = G2_parts(U, p, mu1, mu2, cA, cB)
    s = SC / D
    nrow = (Nt + 1) * (Ns + 1)
    R = np.arange(K * nrow).reshape(K, nrow)
    rows = [np.repeat(R[:, :, None], p + 1, 2).ravel()] * 2 + [R.ravel()]
    cl = [np.repeat(cols[:, None, :], nrow, 1).ravel(), np.repeat(colsB[:, None, :], nrow, 1).ravel(), np.full(R.size, idel)]
    vals = [(CA.reshape(K, nrow, p + 1) * s[:, None, None]).ravel(),
            (CB.reshape(K, nrow, p + 1) * s[:, None, None]).ravel(), np.full(R.size, SC)]
    b = [-(G0b.reshape(K, nrow) * s[:, None]).ravel()]
    nr = R.size
    U1 = np.roll(U, -1, axis=0)
    e = U[:, [0]] * (1 - np.arange(p + 1) / p) + U1[:, [0]] * (np.arange(p + 1) / p)
    E = elev(p, q)
    sel = np.where(e.max(1) > 0)[0]
    ns = len(sel)
    # plafond sur x aux deux bouts en s (1/m convexe en s => max aux bouts)
    for cc0, cc in ((cA, cols), (cB, colsB)):
        R2 = nr + np.arange(ns * (q + 1)).reshape(ns, q + 1)
        rows.append(np.repeat(R2[:, :, None], p + 1, 2).ravel())
        cl.append(np.repeat(cc[sel][:, None, :], q + 1, 1).ravel())
        vals.append(np.tile(-X * E * SC, (ns, 1, 1)).ravel())
        b.append((-SC * (e[sel] - X * cc0[sel]) @ E.T).ravel())
        nr += R2.size
    Aub = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cl))), shape=(nr, nv))
    base = np.zeros(nv - 1)
    for k in range(K):
        for j in range(p + 1):
            base[idx(k, j)] = cA[k, j]
            base[nper + idx(k, j)] = cB[k, j]
    bnds = [(-eps * v, eps * v) for v in base] + [(-10, 10)]
    obj = np.zeros(nv)
    obj[idel] = -1
    res = linprog(obj, A_ub=Aub, b_ub=np.concatenate(b), bounds=bnds, method=method or LP_METHOD,
                  options=dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10))
    if res.status != 0:
        return None, cA, cB, res.message
    x = res.x
    return x[idel], cA + x[cols], cB + x[colsB], "ok"


def rays_adaptive(mu, K, alpha=0.5):
    """Angles : une part alpha répartie selon la longueur d'arc du cycle à mu, le reste uniforme.
    Rayons arrondis au dyadique 2^-24 ; angles strictement croissants dans [0, 2pi)."""
    f = lambda t, z: [z[1], -z[0] + mu * (1 - z[0] ** 2) * z[1]]
    s = solve_ivp(f, [0, 200], [2.0, 0.0], rtol=1e-12, atol=1e-12, method='DOP853')
    ev = lambda t, z: z[1]
    ev.direction = -1
    s2 = solve_ivp(f, [0, 60 + 3 * mu], s.y[:, -1], rtol=1e-12, atol=1e-12, method='DOP853', events=ev, dense_output=True)
    te = s2.t_events[0]
    tt = np.linspace(te[1], te[2], 200001)
    Z = s2.sol(tt)
    ds = np.hypot(np.diff(Z[0]), np.diff(Z[1]))
    sc = np.concatenate([[0], np.cumsum(ds)])
    Ka = int(alpha * K)
    pts = np.interp(np.linspace(0, sc[-1], Ka, endpoint=False), sc, np.arange(len(sc)))
    i = np.round(pts).astype(int)
    a1 = np.mod(np.arctan2(Z[1, i], Z[0, i]), 2 * np.pi)
    a2 = 2 * np.pi * np.arange(K - Ka) / (K - Ka)
    a = np.unique(np.concatenate([a1, a2]))
    U = np.stack([np.round(np.cos(a) * 2 ** 24) / 2 ** 24, np.round(np.sin(a) * 2 ** 24) / 2 ** 24], 1)
    ang = np.mod(np.arctan2(U[:, 1], U[:, 0]), 2 * np.pi)
    keep = np.concatenate([[True], np.diff(ang) > 1e-6])
    U = U[keep]
    cr = U[:, 0] * np.roll(U, -1, 0)[:, 1] - U[:, 1] * np.roll(U, -1, 0)[:, 0]
    assert (cr > 0).all()
    return U


def certify_iv2(mu1, mu2, K=1000, p=3, Xt=2.02349, eta=3e-3, nsteps=20, reps=8, log=None, U=None):
    """Cherche un gabarit dépendant de mu sur [mu1, mu2] avec max x <= Xt (flottants).
    Renvoie (ok, meilleur X atteint, (cA, cB))."""
    U_ = rays(K) if U is None else U
    cs = []
    for m_ in (mu1, mu2):
        th_, r_, A_, T_ = cycle_polar(m_)
        cs.append(fit_m(U_, p, lambda ts: lam_of_t(U_, ts, th_, r_, 1 + eta)))
    cA, cB = cs
    eps = 1e-2
    ok = False
    for _ in range(10):
        dl, a2, b2, msg = slp2(U_, p, mu1, mu2, cA, cB, eps, 3.0)
        if dl is None:
            eps *= 2
            continue
        cA, cB = a2, b2
        if tm2(U_, p, mu1, mu2, cA, cB) < 0:
            ok = True
            break
    if not ok:
        return False, None, (cA, cB)
    X0 = max(xmax_bern(U_, p, cA), xmax_bern(U_, p, cB))
    Xprev = X0
    best = X0
    bestc = (cA.copy(), cB.copy())
    if X0 <= Xt:
        return True, X0, bestc
    for X in list(Xt + (X0 - Xt) * (1 - np.arange(1, nsteps + 1) / nsteps) ** 2):
        eps = max(5 * (Xprev / X - 1), 1e-4)
        okX = False
        a, b_ = cA.copy(), cB.copy()
        for _ in range(reps):
            dl, a2, b2, msg = slp2(U_, p, mu1, mu2, a, b_, eps, X)
            if dl is None:
                eps *= 2
                continue
            a, b_ = a2, b2
            if tm2(U_, p, mu1, mu2, a, b_) < 0:
                okX = True
                break
            eps = max(eps / 3, 1e-5)
        if log:
            log(f"   [{mu1},{mu2}] X={X:.6f} ok={okX}")
        if not okX:
            break
        cA, cB = a, b_
        Xprev = X
        best = X
        bestc = (cA.copy(), cB.copy())
    return best <= Xt + 1e-12, best, bestc
