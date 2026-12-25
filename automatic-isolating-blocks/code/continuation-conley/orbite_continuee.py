"""Remplace lorenz_orbit.find_orbit (germe fixe pris à r = 18, qui diverge vers l'équilibre pour r ≤ 16,95) par une
continuation en r depuis 18, par pas de 0,25 au plus, avec le même Newton (section z = 17, inconnues x, y, T).
À importer APRÈS avoir mis lorenz-preuve-s10 dans sys.path et AVANT tout appel à E.build / L.frames."""
import numpy as np
import lorenz_orbit as lo

_orig = lo.find_orbit
_cache = {}


def _newton(r, x, T):
    old = lo.Rr; lo.Rr = r
    try:
        for it in range(40):
            s = lo.flow(x, T); xT = s.y[:3, -1]; M = s.y[3:, -1].reshape(3, 3)
            F = xT - x
            J = np.column_stack([(M - np.eye(3))[:, 0], (M - np.eye(3))[:, 1], lo.V(xT)])
            d = np.linalg.solve(J, -F)
            x = x.copy(); x[0] += d[0]; x[1] += d[1]; T += d[2]
            if np.linalg.norm(F) < 1e-12: break
        return x, T
    finally:
        lo.Rr = old


def find_orbit():
    r = float(lo.Rr)
    if r == 18.0: return _orig()                      # identique au certificat d'origine
    if not _cache:
        old = lo.Rr; lo.Rr = 18.0
        x18, T18 = _orig()[:2]; lo.Rr = old
        _cache[18.0] = (x18.copy(), T18)
    if r not in _cache:
        r0 = min(_cache, key=lambda q: abs(q - r))
        n = max(1, int(np.ceil(abs(r - r0) / 0.25)))
        x, T = _cache[r0]
        for i in range(1, n + 1):
            x, T = _newton(r0 + (r - r0) * i / n, x.copy(), T)
        _cache[r] = (x, T)
    x, T = _cache[r]
    x = x.copy()
    lo.Rr = r
    s = lo.flow(x, T, dense=True)
    M = s.y[3:, -1].reshape(3, 3)
    return x, T, M, s, np.linalg.norm(s.y[:3, -1] - x)


lo.find_orbit = find_orbit
