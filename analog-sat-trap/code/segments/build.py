
"""Float design of the chain (reference path, nodes, frames).  Nothing here is part of the proof:
it only proposes the objects that segcert.py verifies."""
import numpy as np, scipy.linalg as sla
from scipy.integrate import solve_ivp
import tetra

def Ff(t, z): return np.array(tetra.F(list(z), 0.125))
def Jf(z):
    J = tetra.JAC(list(z), 0.125); return np.array([[float(x) for x in r] for r in J])

def reference(s0, T):
    z0 = np.concatenate([np.asarray(s0, float), np.ones(16)])
    return solve_ivp(Ff, [0, T], z0, method='DOP853', rtol=1e-13, atol=1e-15, dense_output=True)

def herm_defect(sol, t0, t1):
    """float estimate of the defect of the Hermite cubic on [t0,t1] (max over 5 points, relative for weights)"""
    c0, c1 = sol.sol(t0), sol.sol(t1); d0, d1 = Ff(0, c0), Ff(0, c1); h = t1 - t0
    worst = 0.0
    for tau in (0.2, 0.4, 0.5, 0.6, 0.8):
        D = c1 - c0
        c = c0 + h*d0*tau + (3*D - 2*h*d0 - h*d1)*tau**2 + (-2*D + h*d0 + h*d1)*tau**3
        dc = (h*d0 + 2*(3*D - 2*h*d0 - h*d1)*tau + 3*(-2*D + h*d0 + h*d1)*tau**2)/h
        e = Ff(0, c) - dc
        e[4:] /= c[4:]
        worst = max(worst, np.abs(e).max())
    return worst

def nodes(sol, T, tol, hmax, hmin=1e-4, tend_exact=None):
    ts = [0.0]; h = min(hmax, 0.02)
    while ts[-1] < T:
        t0 = ts[-1]
        h = min(h, hmax)
        while herm_defect(sol, t0, min(t0 + h, T)) > tol and h > hmin:
            h *= 0.7
        t1 = min(t0 + h, T)
        if T - t1 < 0.3*h: t1 = T
        ts.append(float(t1))
        h *= 1.3
    return np.array(ts)

def lyap_whiten(A, gapabs=0.02, gaprel=0.1):
    """L^{-T} such that the norm ||L^T x|| has logarithmic norm of A close to its spectral abscissa."""
    n = A.shape[0]
    al = np.linalg.eigvals(A).real.max()
    sg = al + gapabs + gaprel*abs(al)
    Q = sla.solve_continuous_lyapunov((A - sg*np.eye(n)).T, -np.eye(n))
    Q = (Q + Q.T)/2
    L = np.linalg.cholesky(Q)
    L = L / np.exp(np.log(np.abs(np.diag(L))).sum()/n)
    return np.linalg.inv(L.T)

def frame(z, late, whiten=True):
    """Frame Mhat (20x20) in the coordinates Y = (ds, da_m/a_m) and the groups."""
    J = Jf(z); a = z[4:]
    At = np.zeros((20, 20))
    At[:4, :4] = J[:4, :4]; At[:4, 4:] = J[:4, 4:]*a[None, :]; At[4:, :4] = J[4:, :4]/a[:, None]
    B = At[:4, 4:]
    _, _, Vt = np.linalg.svd(B)
    Vn = np.zeros((20, 12)); Vn[4:, :] = Vt[4:].T
    U2, sv2, _ = np.linalg.svd(At)
    Vc = U2[:, :8]
    A8 = Vc.T @ At @ Vc
    if not late:
        X = lyap_whiten(A8) if whiten else np.eye(8)
        M = np.hstack([Vc @ X, Vn]); groups = [list(range(8)), list(range(8, 20))]
        return M, groups, At
    ev = np.sort(np.linalg.eigvals(A8).real)
    thr = 0.5*(ev[3] + ev[4])
    T, Z, sd = sla.schur(A8, output='real', sort=lambda re, im: re < thr)
    assert sd == 4
    T11, T12, T22 = T[:4, :4], T[:4, 4:], T[4:, 4:]
    Xs = sla.solve_sylvester(T11, -T22, -T12)
    Vf = Vc @ Z[:, :4]
    Va, _ = np.linalg.qr(Vc @ Z @ np.vstack([Xs, np.eye(4)]))
    Af = Vf.T @ At @ Vf
    Aa = np.linalg.lstsq(Va, At @ Va, rcond=None)[0]
    Xf = lyap_whiten(Af) if whiten else np.eye(4)
    Xa = lyap_whiten(Aa) if whiten else np.eye(4)
    M = np.hstack([Vf @ Xf, Va @ Xa, Vn]); groups = [list(range(4)), list(range(4, 8)), list(range(8, 20))]
    return M, groups, At

def frame_sh(z, mode):
    """Analytic frame.  In the coordinates (ds, ut = sqrt(2 K_m a_m) u_m) the linearisation is
    [[Jss, -Gt^T], [Gt, 0]], Gt = sqrt(2 K a) gradK: symmetric part diag(Jss, 0), the rest is skew.
    mode 'e20': one Euclidean group; 'e8': (spins + active) | neutral; 'late': fast | active | neutral with
    the slaving shear ds = sigma + Jss^{-1} Gt^T ut."""
    s = z[:4]; a = z[4:]
    J = Jf(z)
    K = np.array(tetra.F(list(z), 0.125))[4:]/a
    G = J[4:, :4]/a[:, None]
    w = np.sqrt(2*K*a)
    Gt = w[:, None]*G
    U, sv, _ = np.linalg.svd(Gt)
    Qa, Qn = U[:, :4], U[:, 4:]
    M = np.zeros((20, 20)); M[:4, :4] = np.eye(4)
    M[4:, 4:8] = Qa/w[:, None]; M[4:, 8:] = Qn/w[:, None]
    if mode == 'e20':
        return M, [list(range(20))]
    if mode == 'e8':
        return M, [list(range(8)), list(range(8, 20))]
    M[:4, 4:8] = np.linalg.solve(J[:4, :4], Gt.T @ Qa)
    return M, [list(range(4)), list(range(4, 8)), list(range(8, 20))]

def Atil(z):
    """linearisation in the coordinates Y = (ds, u_m = da_m/a_m) along an exact solution"""
    J = Jf(z); a = z[4:]
    At = np.zeros((20, 20))
    At[:4, :4] = J[:4, :4]; At[:4, 4:] = J[:4, 4:]*a[None, :]; At[4:, :4] = J[4:, :4]/a[:, None]
    return At

def reference_var(s0, T):
    """reference solution and V(t) (20 x 4) = linearised flow, in the coordinates Y, of the four spin directions"""
    z0 = np.concatenate([np.asarray(s0, float), np.ones(16)])
    V0 = np.zeros((20, 4)); V0[:4, :4] = np.eye(4)
    def rhs(t, w):
        z = w[:20]; V = w[20:].reshape(20, 4)
        return np.concatenate([Ff(t, z), (Atil(z) @ V).ravel()])
    return solve_ivp(rhs, [0, T], np.concatenate([z0, V0.ravel()]), method='DOP853', rtol=1e-12, atol=1e-15, dense_output=True)

def frame_sheet(z, V, late):
    """Frame [W_f | V | W_n] (late) or [V | W] (early): V = transported sheet, W orthonormal and orthogonal to V
    for the metric diag(1, 2 K_m a_m) on Y."""
    a = z[4:]
    K = np.array(tetra.F(list(z), 0.125))[4:]/a
    w = np.sqrt(2*K*a)
    sc = np.concatenate([np.ones(4), w])
    Vt = V*sc[:, None]
    if not late:
        Q, _ = np.linalg.qr(Vt, mode='complete')
        Wt = Q[:, 4:]
        M = np.hstack([V, Wt/sc[:, None]])
        return M, [[0], [1], [2], [3], list(range(4, 20))]
    S = np.zeros((20, 4)); S[:4, :4] = np.eye(4)
    Q, _ = np.linalg.qr(np.hstack([Vt, S]), mode='complete')
    Wn = Q[:, 8:]
    Wf = Q[:, 4:8]
    M = np.hstack([Wf/sc[:, None], V, Wn/sc[:, None]])
    return M, [list(range(4)), [4], [5], [6], [7], list(range(8, 20))]

def tilt(z, V):
    """smallest singular value of the weight part of the normalised sheet (0: sheet inside spin space)"""
    a = z[4:]; K = np.array(tetra.F(list(z), 0.125))[4:]/a
    sc = np.concatenate([np.ones(4), np.sqrt(2*K*a)])
    Q, _ = np.linalg.qr(V*sc[:, None])
    return np.linalg.svd(Q[4:, :], compute_uv=False).min()


def frame_sheet2(z, V, Wprev=None):
    """Late frame [F | V | Wn]: F = [I; X] fast invariant subspace of the linearisation at z (ordered Schur form), V = transported sheet, Wn = [0; orthonormal basis of ker(G^T diag(K a))]
    (Euclidean in u = da/a; these directions are stationary for the linearisation at z)."""
    a = z[4:]
    J = Jf(z)
    K = np.array(tetra.F(list(z), 0.125))[4:]/a
    G = J[4:, :4]/a[:, None]
    B = -2*G.T*(K*a)[None, :]            # d(s')/du
    At = Atil(z)
    ev = np.sort(np.linalg.eigvals(At).real)
    thr = (ev[3] + ev[4])/2                       # gap between the 4 fast rates and the rest
    Tc, Zc, sdim = sla.schur(At, output='complex', sort=lambda lam: lam.real < thr)
    assert sdim == 4
    Ub = np.linalg.svd(np.hstack([Zc[:, :4].real, Zc[:, :4].imag]))[0][:, :4]     # real basis of the fast invariant subspace
    X = Ub[4:] @ np.linalg.inv(Ub[:4])
    F = np.vstack([np.eye(4), X])
    U, sv, Vh = np.linalg.svd(B)          # B is 4 x 16; null space = last 12 right singular vectors
    Wn = Vh[4:].T
    if Wprev is not None:                 # align with the previous basis (cosmetic)
        Uq, _, Vq = np.linalg.svd(Wn.T @ Wprev)
        Wn = Wn @ (Uq @ Vq)
    M = np.hstack([F, V, np.vstack([np.zeros((4, 12)), Wn])])
    return M, [list(range(4)), [4], [5], [6], [7], list(range(8, 20))]


def reference_full(s0, T):
    """reference solution and the full linearised flow Phi(t) (20 x 20) in the coordinates Y"""
    z0 = np.concatenate([np.asarray(s0, float), np.ones(16)])
    def rhs(t, w):
        z = w[:20]; P = w[20:].reshape(20, 20)
        return np.concatenate([Ff(t, z), (Atil(z) @ P).ravel()])
    return solve_ivp(rhs, [0, T], np.concatenate([z0, np.eye(20).ravel()]), method='DOP853', rtol=1e-12, atol=1e-15, dense_output=True)

def gap_ratio(z):
    """ratio (5th smallest)/(4th smallest) of the real parts of the spectrum of the linearisation: small when
    four fast rates are separated from the rest"""
    ev = np.sort(np.linalg.eigvals(Atil(z)).real)
    return ev[4]/ev[3] if ev[3] < 0 else 1.0
