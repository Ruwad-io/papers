"""Continuation numérique (flottant) de l'orbite périodique Γ+ de Lorenz (σ = 10, β = 8/3) en r, à partir de r = 18 :
période, multiplicateur instable, distance min à l'équilibre C+ et max |x|. But : situer la Hopf sous-critique
r_H = σ(σ+β+3)/(σ−β−1) et l'homocline (r ≈ 13,93), où la branche se termine. Section z = r − 1 ... non : section fixe
y = x (plan qui coupe l'orbite) n'est pas utilisée ; on garde la section z = z0 de lorenz_orbit, z0 suivi avec r."""
import sys, os, json, numpy as np
S10 = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'blocs-automatiques', 'lorenz-preuve-s10'))
sys.path.insert(0, S10)
import lorenz_orbit as lo

def newton(x, T, z0):
    for it in range(40):
        s = lo.flow(x, T); xT = s.y[:3, -1]; M = s.y[3:, -1].reshape(3, 3)
        F = xT - x
        J = np.column_stack([(M - np.eye(3))[:, 0], (M - np.eye(3))[:, 1], lo.V(xT)])
        dlt = np.linalg.solve(J, -F); x = x + np.array([dlt[0], dlt[1], 0.0]); T += dlt[2]
        if np.linalg.norm(F) < 1e-11: break
    s = lo.flow(x, T, dense=True); M = s.y[3:, -1].reshape(3, 3)
    return x, T, M, s, np.linalg.norm(s.y[:3, -1] - x)

out = []
for sens, rs in (('haut', np.arange(18.0, 24.8, 0.25)), ('bas', np.arange(18.0, 13.85, -0.25))):
    lo.Rr = 18.0; x, T, M, s, err = lo.find_orbit()
    for r in rs:
        lo.Rr = float(r); b = 8 / 3
        c = np.sqrt(b * (r - 1)); Cp = np.array([c, c, r - 1])
        x[2] = min(x[2], r - 1.0) if False else x[2]
        try:
            x, T, M, s, err = newton(x.copy(), T, x[2])
        except Exception as e:
            out.append(dict(r=float(r), echec=str(e))); break
        X = s.sol(np.linspace(0, T, 4001))[:3].T
        ev = sorted(np.abs(np.linalg.eigvals(M)))
        rec = dict(sens=sens, r=round(float(r), 3), T=float(T), err=float(err), mult_instable=float(ev[-1]),
                   dist_min_Cplus=float(np.min(np.linalg.norm(X - Cp, axis=1))), dist_min_origine=float(np.min(np.linalg.norm(X, axis=1))),
                   ampl=float(np.max(np.linalg.norm(X - Cp, axis=1))))
        out.append(rec); print(rec, flush=True)
        if err > 1e-6: break
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'branche_orbite.json'), 'w'), indent=1)
