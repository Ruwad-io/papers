"""Rotated family V_mu = V + mu(-Q,P) of K's three-cycle example: count cycles of V_mu on the ray
0 < r <= 0.004 (contains the disc |z| <= 1/360) for several mu, by direct integration of the
rotated field (no linearisation), plus psi(r) = -D(r,0)/D_mu(r,0) on a grid.  Non-rigorous
(mpmath Taylor integrator, dps 40)."""
import sys, time, json
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import mpmath as mp
from multiprocessing import Pool
import v2_rotation_numeric as V
mp.mp.dps = 40

def rhs_mu(mu):
    def f(th, Y):
        r, v = Y
        g = V.G(th); gr, gi = g.real, g.imag
        Re = V.lam + r*gr; Im = 1 + r*gi
        num = Re - mu*Im; den = Im + mu*Re
        F = r*num/den
        # variational in r (with mu) and in mu at this mu
        Fr = (num + r*(gr - mu*gi))/den - r*num*(gi + mu*gr)/den**2
        Fmu = r*(-Im*den - num*Re)/den**2
        return [F, Fr*v + Fmu]
    return f

def disp(args):
    r0, mu = args
    mp.mp.dps = 40
    r0 = mp.mpf(r0); mu = mp.mpf(mu)
    sol = mp.odefun(rhs_mu(mu), 0, [r0, mp.mpf(0)])
    r, v = sol(2*mp.pi)
    return (str(r0), str(mu), str(r - r0), str(v))

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "time":
        t0 = time.time(); print(disp(('0.0008', '0')), time.time() - t0)
    elif mode == "grid":
        rs = [mp.mpf(k)/20000 for k in range(1, 31)] + [mp.mpf('0.0015') + k*mp.mpf('0.00025') for k in range(1, 11)]
        with Pool(4) as p:
            out = p.map(disp, [(str(r), '0') for r in rs])
        json.dump(out, open(__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/v3_grid.json', 'w'), indent=1)
        for r0, mu, D, Dmu in out:
            print(mp.nstr(mp.mpf(r0), 6), " D =", mp.nstr(mp.mpf(D), 10), " D_mu =", mp.nstr(mp.mpf(Dmu), 12), " psi =", mp.nstr(-mp.mpf(D)/mp.mpf(Dmu), 10))
    elif mode == "mus":
        mus = sys.argv[2].split(',')
        rs = [mp.mpf(k)/20000 for k in range(1, 31)] + [mp.mpf('0.0015') + k*mp.mpf('0.00025') for k in range(1, 11)]
        jobs = [(str(r), m) for m in mus for r in rs]
        with Pool(4) as p:
            out = p.map(disp, jobs)
        json.dump(out, open(__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/v3_mus.json', 'w'), indent=1)
        for m in mus:
            vals = [(mp.mpf(r0), mp.mpf(D)) for r0, mu, D, _ in out if mu == str(mp.mpf(m))]
            pat = "".join('+' if D > 0 else '-' for _, D in vals)
            ch = [mp.nstr(vals[i][0], 4) + "-" + mp.nstr(vals[i+1][0], 4) for i in range(len(vals)-1) if (vals[i][1] > 0) != (vals[i+1][1] > 0)]
            print("mu =", m, " sign pattern", pat, " sign changes in", ch, " count =", len(ch))
