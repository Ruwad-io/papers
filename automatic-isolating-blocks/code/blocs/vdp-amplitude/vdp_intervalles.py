# vdp_intervalles.py -- Borne haute certifiee de l'amplitude de van der Pol sur des intervalles de mu.
# Pour chaque intervalle [mu1, mu2] (independants : execution en parallele, un processus par intervalle) :
#  1. LP sur une courbe polygonale etoilee (p rayons) entrante pour les champs aux deux bouts ; le champ
#     etant affine en mu, la condition aux deux bouts l'entraine pour tout mu de l'intervalle ;
#  2. region de confiance : on recentre la bande sur la solution en abaissant la borne X du max de x ;
#  3. arrondi exterieur des rayons a 2^-30 et verification EXACTE (rationnels, Bernstein) de chaque arete.
# Usage : python vdp_intervalles.py mu_min mu_max largeur p XT nproc sortie.json
import sys, os, json, math, time
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import planar as PL, vdp_amp as VA

def certify_interval(args):
    mu1, mu2, p, XT = args
    t0 = time.time()
    try:
        V1, V2 = VA.vdp(mu1), VA.vdp(mu2); U = VA.rays(p, 24)
        assert VA.geometry_ok(U)
        R1 = np.array(PL.cycle_radii(V1, (Fr(0), Fr(0)), U, [2.0, 0.0]))
        R2 = np.array(PL.cycle_radii(V2, (Fr(0), Fr(0)), U, [2.0, 0.0]))
        Rm = np.maximum(R1, R2); ux = np.array([float(u[0]) for u in U])
        Amax = max((R1 * ux).max(), (R2 * ux).max())
        m, d = None, None
        for (blo, bhi) in ((1e-3, 3e-2), (3e-3, 1e-1), (1e-4, 1e-2), (1e-2, 2e-1)):
            m, d = VA.lp_curve_sparse([V1, V2], U, Rm * (1 + blo), Rm * (1 + bhi), 0)
            if m is not None and d > 1e-4: break
        if m is None or d <= 1e-4:
            return {'mu': [str(mu1), str(mu2)], 'ok': False, 'etape': 'depart', 'delta': d, 'A_num': Amax, 't': time.time() - t0}
        rho = 1 / m; X = (rho * ux).max(); hist = [[float(X), float(d)]]
        frac = 0.3; tries = 0
        while X > XT and tries < 14:
            tries += 1
            Xt = max(XT * 0.9999, X - frac * (X - Amax))
            ok_step = False
            for w in (3e-3, 1e-3, 1e-2):
                LO = np.maximum(Rm * (1 + 1e-7), rho * (1 - w))
                HI = np.minimum(rho * (1 + w), np.where(ux > 0, Xt / np.maximum(ux, 1e-300), np.inf))
                if np.any(HI <= LO): continue
                m2, d2 = VA.lp_curve_sparse([V1, V2], U, LO, HI, 0)
                if m2 is not None and d2 > 1e-4:
                    m, d = m2, d2; rho = 1 / m; X = (rho * ux).max(); hist.append([float(X), float(d)]); ok_step = True; break
            if not ok_step:
                frac /= 2
                if frac < 0.02: break
        q = 2 ** 30; rq = [Fr(math.ceil(float(rho[k]) * q), q) for k in range(p)]
        rep = VA.verify_curve([V1, V2], U, rq, 0); Xe = max(rq[k] * U[k][0] for k in range(p))
        return {'mu': [str(mu1), str(mu2)], 'ok': rep['ok'], 'X_exact': float(Xe), 'X_frac': str(Xe),
                'marge': rep['marge'], 'n_echecs': rep['n_echecs'], 'A_num': float(Amax), 'hist': hist, 'p': p,
                'rho': [str(r) for r in rq], 't': time.time() - t0}
    except Exception as e:
        return {'mu': [str(mu1), str(mu2)], 'ok': False, 'erreur': repr(e), 't': time.time() - t0}

if __name__ == '__main__':
    from multiprocessing import Pool
    a, b, h = Fr(sys.argv[1]), Fr(sys.argv[2]), Fr(sys.argv[3]); p = int(sys.argv[4]); XT = float(sys.argv[5])
    nproc = int(sys.argv[6]); out = sys.argv[7]
    jobs = []; x = a
    while x < b:
        jobs.append((x, min(x + h, b), p, XT)); x += h
    res = []
    with Pool(nproc) as pool:
        for r in pool.imap_unordered(certify_interval, jobs):
            res.append(r)
            print(r['mu'], r.get('ok'), r.get('X_exact'), r.get('A_num'), round(r['t'], 1), flush=True)
            json.dump(sorted(res, key=lambda r: Fr(r['mu'][0])), open(out, 'w'))
