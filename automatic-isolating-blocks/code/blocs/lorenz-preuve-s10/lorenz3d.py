# lorenz3d.py -- essai 3D : tube segmente autour de Gamma+ (Lorenz r=18), fonctions laterales CPA trouvees par LP.
# Maillage : p tranches planes orthogonales au champ, grille (alpha, beta) dans le repere de Floquet numerique,
# prismes entre tranches coupes en 3 tetraedres.  Inconnues : valeurs aux sommets de 4 fonctions CPA
# (u+, u- sortantes ; s+, s- entrantes).  Contraintes : signe strict de grad(g).V sur chaque tetraedre de la zone
# (coefficients de Bernstein de degre 2), signes aux sommets.  Calcul flottant (faisabilite), pas une preuve.
import numpy as np, scipy.sparse as sps
from scipy.optimize import linprog
import lorenz_orbit as lo

def Vv(X):
    x, y, z = X[..., 0], X[..., 1], X[..., 2]
    return np.stack([lo.S * (y - x), x * (lo.Rr - z) - y, x * y - lo.Bp * z], axis=-1)

def frames(p, adapt=True):
    x0, T, M, sol, err = lo.find_orbit()
    ev, evec = np.linalg.eig(M)
    iu = int(np.argmax(np.abs(ev))); is_ = int(np.argmin(np.abs(ev)))
    eu0, es0 = np.real(evec[:, iu]), np.real(evec[:, is_])
    ts = np.linspace(0, T, 20001)
    Z = sol.sol(ts); X = Z[:3].T
    sp = np.linalg.norm(Vv(X), axis=1)
    w = sp.copy()
    if adapt:  # pas ~ 1/(courbure) : densite ~ courbure * vitesse (en temps)
        acc = np.einsum('nij,nj->ni', np.array([lo.DV(x) for x in X]), Vv(X))
        kap = np.linalg.norm(np.cross(Vv(X), acc), axis=1) / sp**3
        w = sp * (kap + 0.05)
    cum = np.concatenate([[0], np.cumsum((w[1:] + w[:-1]) / 2 * np.diff(ts))])
    tk = np.interp(np.arange(p) * cum[-1] / p, cum, ts)
    O, NU, EU, ES = [], [], [], []
    for t in tk:
        z = sol.sol(t); x = z[:3]; Mt = z[3:].reshape(3, 3)
        nu = lo.V(x); nu /= np.linalg.norm(nu)
        eu = Mt @ eu0; eu -= (eu @ nu) * nu; eu /= np.linalg.norm(eu)
        es = Mt @ es0; es -= (es @ nu) * nu; es /= np.linalg.norm(es)
        O.append(x); NU.append(nu); EU.append(eu); ES.append(es)
    O, NU, EU, ES = map(np.array, (O, NU, EU, ES))
    # continuite des signes le long de l'orbite
    for k in range(1, p):
        if EU[k] @ EU[k - 1] < 0: EU[k] *= -1
        if ES[k] @ ES[k - 1] < 0: ES[k] *= -1
    return dict(O=O, NU=NU, EU=EU, ES=ES, T=T, ev=ev, close=(EU[0] @ EU[-1], ES[0] @ ES[-1]))

def mesh(fr, alphas, betas):
    p = len(fr['O']); na, nb = len(alphas), len(betas)
    A, Bt = np.meshgrid(alphas, betas, indexing='ij')
    P = fr['O'][:, None, None, :] + A[None, :, :, None] * fr['EU'][:, None, None, :] + Bt[None, :, :, None] * fr['ES'][:, None, None, :]
    vid = lambda k, i, j: (k % p) * na * nb + i * nb + j
    tets, quad = [], []
    for k in range(p):
        for i in range(na - 1):
            for j in range(nb - 1):
                for tri in (((i, j), (i + 1, j), (i + 1, j + 1)), ((i, j), (i + 1, j + 1), (i, j + 1))):
                    a, b, c = [vid(k, *t) for t in tri]
                    a2, b2, c2 = [vid(k + 1, *t) for t in tri]
                    for tet in ((a, b, c, c2), (a, b, b2, c2), (a, a2, b2, c2)):
                        tets.append(tet); quad.append((k, i, j))
    return P.reshape(-1, 3), np.array(tets), np.array(quad), (p, na, nb)

def tet_rows(P, tets):
    """Pour chaque tetraedre : gradients barycentriques (4x3) et 10 vecteurs de controle de Bernstein de V."""
    X = P[tets]                                    # (nt,4,3)
    Tm = np.transpose(X[:, 1:] - X[:, :1], (0, 2, 1))
    det = np.linalg.det(Tm)
    Gi = np.linalg.inv(Tm)                         # lignes = grad lambda_1..3
    G = np.concatenate([-Gi.sum(axis=1, keepdims=True), Gi], axis=1)   # (nt,4,3)
    Vx = Vv(X)
    ctrl = [Vx[:, v] for v in range(4)]
    for v in range(4):
        for w in range(v + 1, 4):
            ctrl.append(2 * Vv((X[:, v] + X[:, w]) / 2) - (Vx[:, v] + Vx[:, w]) / 2)
    C = np.stack(ctrl, axis=1)                     # (nt,10,3)
    coef = np.einsum('tvd,tcd->tcv', G, C)         # (nt,10,4) : coefficient de g_v dans la contrainte c
    return coef, det

def solve_face(P, tets, quad, dims, coef, which, eta=0.1):
    """which in {'u+','u-','s+','s-'}.  Renvoie (delta, valeurs aux sommets)."""
    p, na, nb = dims
    nv = p * na * nb
    idx = np.arange(nv); ii = (idx // nb) % na; jj = idx % nb
    if which[0] == 'u':
        eps = 1.0
        col = na - 2 if which[1] == '+' else 0
        zone = quad[:, 1] == col
        inner = ii == (na - 2 if which[1] == '+' else 1); outer = ii == (na - 1 if which[1] == '+' else 0)
    else:
        eps = -1.0
        row = nb - 2 if which[1] == '+' else 0
        zone = quad[:, 2] == row
        inner = jj == (nb - 2 if which[1] == '+' else 1); outer = jj == (nb - 1 if which[1] == '+' else 0)
    var = np.full(nv, -1); sel = np.nonzero(inner | outer)[0]; var[sel] = np.arange(len(sel))
    n = len(sel)
    tz = tets[zone]; cz = eps * coef[zone]         # (nz,10,4)
    assert (var[tz] >= 0).all()
    rows = np.repeat(np.arange(cz.shape[0] * 10), 4)
    cols = np.repeat(var[tz][:, None, :], 10, axis=1).ravel()
    A = sps.hstack([sps.csr_matrix((-cz.ravel(), (rows, cols)), shape=(cz.shape[0] * 10, n)), np.ones((cz.shape[0] * 10, 1))]).tocsr()
    bounds = [(-1.0, -eta) if inner[v] else (eta, 1.0) for v in sel] + [(None, 100.0)]
    cost = np.zeros(n + 1); cost[-1] = -1
    res = linprog(cost, A_ub=A, b_ub=np.zeros(A.shape[0]), bounds=bounds, method='highs')
    if res.status != 0:
        return None, None
    g = np.full(nv, -1.0); g[sel] = res.x[:n]
    return res.x[-1], g

def solve_band(P, tets, quad, dims, coef, i0, eps=1.0, eta=0.1, time_limit=300):
    """Face u+ avec une zone large : colonnes alpha d'indice >= i0 (plusieurs cellules en travers).
    Sommets de la ligne i0 : g <= -eta ; ligne na-1 : g >= eta ; entre les deux : libres dans [-1, 1]."""
    p, na, nb = dims
    nv = p * na * nb
    idx = np.arange(nv); ii = (idx // nb) % na
    zone = quad[:, 1] >= i0
    sel = np.nonzero(ii >= i0)[0]; var = np.full(nv, -1); var[sel] = np.arange(len(sel)); n = len(sel)
    tz = tets[zone]; cz = eps * coef[zone]
    rows = np.repeat(np.arange(cz.shape[0] * 10), 4)
    cols = np.repeat(var[tz][:, None, :], 10, axis=1).ravel()
    A = sps.hstack([sps.csr_matrix((-cz.ravel(), (rows, cols)), shape=(cz.shape[0] * 10, n)), np.ones((cz.shape[0] * 10, 1))]).tocsr()
    bounds = [(-1.0, -eta) if ii[v] == i0 else ((eta, 1.0) if ii[v] == na - 1 else (-1.0, 1.0)) for v in sel] + [(None, 100.0)]
    cost = np.zeros(n + 1); cost[-1] = -1
    res = linprog(cost, A_ub=A, b_ub=np.zeros(A.shape[0]), bounds=bounds, method='highs', options={'time_limit': time_limit})
    if res.x is None:
        return None, None, res.status
    g = np.full(nv, -1.0); g[sel] = res.x[:n]
    return res.x[-1], g, res.status

# ---------- elements P2 (quadratiques par tetraedre) ----------
from itertools import product
from math import factorial
_PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
_B3 = [b for b in product(range(4), repeat=4) if sum(b) == 3]            # 20 multi-indices
_L3 = np.array(_B3) / 3.0                                                # noeuds du treillis cubique
_C3 = np.array([[6 / np.prod([factorial(k) for k in b]) * np.prod(l ** np.array(b)) for b in _B3] for l in _L3])
_C3INV = np.linalg.inv(_C3)

def p2_rows(P, tets):
    """Coefficients de Bernstein (degre 3) de grad(g).V sur chaque tetraedre, lineaires en les 10 ddl P2."""
    X = P[tets]
    Tm = np.transpose(X[:, 1:] - X[:, :1], (0, 2, 1))
    Gi = np.linalg.inv(Tm)
    G = np.concatenate([-Gi.sum(axis=1, keepdims=True), Gi], axis=1)      # (nt,4,3)
    Xn = np.einsum('nv,tvd->tnd', _L3, X)                                  # (nt,20,3)
    D = np.einsum('tvd,tnd->tnv', G, Vv(Xn))                               # (nt,20,4)
    vals = np.empty((len(tets), 20, 10))
    for v in range(4):
        vals[:, :, v] = (4 * _L3[None, :, v] - 1) * D[:, :, v]
    for e, (v, w) in enumerate(_PAIRS):
        vals[:, :, 4 + e] = 4 * (_L3[None, :, w] * D[:, :, v] + _L3[None, :, v] * D[:, :, w])
    return np.einsum('bn,tnm->tbm', _C3INV, vals)                          # (nt,20,10)

def solve_band_p2(P, tets, quad, dims, i0, eps=1.0, eta=0.1, time_limit=300, method='highs-ipm'):
    p, na, nb = dims
    nv = p * na * nb
    ii_of = lambda v: (v // nb) % na
    zone = quad[:, 1] >= i0
    tz = tets[zone]
    coef = eps * p2_rows(P, tz)
    ed = np.sort(np.stack([tz[:, [a, b]] for a, b in _PAIRS], axis=1), axis=2)   # (nz,6,2)
    key = ed[:, :, 0].astype(np.int64) * nv + ed[:, :, 1]
    uk, inv = np.unique(key.ravel(), return_inverse=True)
    vs = np.unique(tz.ravel()); vmap = np.full(nv, -1); vmap[vs] = np.arange(len(vs))
    n = len(vs) + len(uk)
    dof = np.concatenate([vmap[tz], len(vs) + inv.reshape(-1, 6)], axis=1)       # (nz,10)
    nr = coef.shape[0] * 20
    A1 = sps.csr_matrix((-coef.ravel(), (np.repeat(np.arange(nr), 10), np.repeat(dof[:, None, :], 20, axis=1).ravel())), shape=(nr, n))
    lo_b = np.full(n, -1.0); hi_b = np.full(n, 1.0)
    iv = ii_of(vs); hi_b[:len(vs)][iv == i0] = -eta; lo_b[:len(vs)][iv == na - 1] = eta
    e0, e1 = uk // nv, uk % nv
    r2, c2, d2, rhs2 = [], [], [], []
    for side, sgn in ((i0, 1.0), (na - 1, -1.0)):          # coefficient de Bernstein d'arete : 2 g_m - (g_v+g_w)/2
        m = np.nonzero((ii_of(e0) == side) & (ii_of(e1) == side))[0]
        for j in m:
            r = len(rhs2)
            r2 += [r, r, r]; c2 += [len(vs) + j, vmap[e0[j]], vmap[e1[j]]]; d2 += [2 * sgn, -0.5 * sgn, -0.5 * sgn]; rhs2.append(-eta)
    A2 = sps.csr_matrix((d2, (r2, c2)), shape=(len(rhs2), n))
    A = sps.vstack([sps.hstack([A1, np.ones((nr, 1))]), sps.hstack([A2, np.zeros((len(rhs2), 1))])]).tocsr()
    b = np.concatenate([np.zeros(nr), rhs2])
    cost = np.zeros(n + 1); cost[-1] = -1
    res = linprog(cost, A_ub=A, b_ub=b, bounds=list(zip(lo_b, hi_b)) + [(None, 100.0)], method=method, options={'time_limit': time_limit})
    if res.x is None:
        return None, res.status, (nr, n)
    return res.x[-1], res.status, (nr, n)
