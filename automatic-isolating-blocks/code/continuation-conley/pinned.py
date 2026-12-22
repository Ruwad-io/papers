"""Pinned integer data for the moving-tube certificate.

The checkers no longer rebuild the mesh by floating-point ODE integration: install(E, rc) replaces
lorenz_exact.build by a loader of code/tube-review/pinned/tube_rc<rc>_h1_2.npz (sha256 checked, fails loudly), and
disables lorenz_orbit.find_orbit / lorenz3d.frames so that no float integration can sneak in.
dk(rc) and face(rc, name) return the pinned d_k (2^-24) and face coefficients g0|g1 (2^-34) as floats; all
numerators are < 2^53, so the floats are exact and the checkers' round(c * 2^k) recovers the same integers.
"""
import os, hashlib
import numpy as np

PIN = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tube-review', 'pinned'))
SHA = {18.0: 'aea001f41f76b6543842d8e300f7a8fa916bd18682f6c43f43ec5b00aa8a196c',
       19.0: 'a88be7c2f55dfdd49268416eb8a2b1edea91b8b6cc789f2e61aa3163fbddefb1'}
_cache = {}


def data(rc):
    rc = float(rc)
    if rc not in _cache:
        f = os.path.join(PIN, f'tube_rc{rc}_h1_2.npz')
        if rc not in SHA: raise RuntimeError(f'no recorded sha256 for rc={rc}')
        got = hashlib.sha256(open(f, 'rb').read()).hexdigest()
        if got != SHA[rc]: raise RuntimeError(f'PINNED DATA MISMATCH {f}: sha256 {got} != {SHA[rc]}')
        z = np.load(f)
        _cache[rc] = {k: z[k] for k in z.files}
        assert max(int(np.abs(v).max()) for v in _cache[rc].values()) < 2 ** 53
    return _cache[rc]


def _no_float(*a, **k):
    raise RuntimeError('floating-point orbit/frames computation disabled: pinned data must be used')


def install(E, rc):
    z = data(rc)
    P = z['P_2p30'].astype(np.float64) / 2 ** 30
    tets = z['tets'].copy(); quad = z['couches'].copy()
    dims = (100, 6, 6)
    assert len(P) == dims[0] * dims[1] * dims[2]

    def build(p=E.PSLABS):
        assert p == dims[0]
        return None, P.copy(), tets.copy(), quad.copy(), dims
    E.build = build
    E._pinned_rc = float(rc)
    import lorenz_orbit as lo, lorenz3d as L
    lo.find_orbit = _no_float
    L.frames = _no_float


def dk(rc):
    return data(rc)['d_k_2p24'].astype(np.float64) / 2 ** 24


def face(rc, name):
    z = data(rc)
    return np.concatenate([z[f'g0_{name}'], z[f'g1_{name}']]).astype(np.float64) / 2 ** 34
