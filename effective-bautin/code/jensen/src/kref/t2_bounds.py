"""Rigorous (exact rational) verification of all numerical inequalities used in the
paper, for a given choice of the free constants.  Every quantity below is an upper
bound computed in exact rational arithmetic with pi <= 22/7 (all bounds are
increasing in pi) and right-endpoint Riemann sums of increasing functions.

Usage:  python3 t2_bounds.py [preset]     preset in {note, main}
  note : the constants of the notebook (R=1/250, s0=1/750), with the paper's
         improvements switched OFF where they change the method (sigma=5, no first-order
         correction) -- reproduces the notebook's margins independently.
  main : the constants of the paper's main theorem.
The focal-value norms are read from focal_norms.json (produced by t1_focal_values.py).
"""
import json, os, sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
FOC = json.load(open(os.path.join(HERE, "focal_norms.json")))
PI = Fr(22, 7)                       # upper bound for pi
ALPHA = {0: Fr(2), 1: Fr(2), 2: Fr(2, 3), 3: Fr(5, 4)}   # |alpha_i|
QN = (1, 1, 3)                       # norms of C, B, A  (z' coefficients of w^2, zw, z^2)
PN = (3, 1, 1)                       # norms of Abar, Bbar, Cbar (w' coefficients of w^2, zw, z^2)


def H_majorants(N):
    """Vector majorants Nj[l] >= ||coefficient of z^l w^(j-l) in H_j|| and the
    majorants of Q H_j (degree j+1)."""
    Hm = {2: {1: Fr(1)}}
    QHm = {}
    for j in range(2, N + 1):
        cur = Hm[j]
        q = {}
        for l in range(j + 2):          # coefficient of z^l w^(j+1-l) in Q H_j
            s = Fr(0)
            for k in range(3):
                lp = l + 1 - k          # from d/dz : z^lp w^(j-lp)
                if 0 <= lp <= j and lp in cur:
                    s += lp * QN[k] * cur[lp]
                lp = l - k              # from d/dw
                if 0 <= lp <= j and lp in cur:
                    s += (j - lp) * PN[k] * cur[lp]
            if s:
                q[l] = s
        QHm[j] = q
        if j + 1 <= N:
            Hm[j + 1] = {l: s / abs(2 * l - (j + 1)) for l, s in q.items() if 2 * l != j + 1}
    return Hm, QHm


def avg_power(c, m):
    """<(1 - c t)^(-m)> over t in [0,1], exact."""
    return ((1 - c) ** (1 - m) - 1) / ((m - 1) * c)


def run(P, verbose=True):
    R, Rp, N, s0, y0, sigma, L, M = (P[k] for k in ("R", "Rp", "N", "s0", "y0", "sigma", "L", "M"))
    Fmod = P["Fmod"]                  # upper bound for |A|+|B|+|C| on the box
    # |A| <= sqrt(5), |C| <= sqrt(1/2) on the box: check sqrt(5) + 1 + sqrt(1/2) <= Fmod
    w = Fr(7072, 10000)
    assert w * w >= Fr(1, 2) and (Fmod - 1 - w) ** 2 >= 5 and Fmod - 1 - w > 0
    # sigma bounds the parameter norm of P(theta), S(theta): 3|cos|+|sin| + (|cos 3t|+|sin 3t|)/2
    # <= sqrt(10) + sqrt(2)/2 ; check sigma - w >= sqrt(10)
    assert (sigma - w) ** 2 >= 10 and sigma - w > 0
    out = {}
    Hm, QHm = H_majorants(N)
    Mj = {j: sum(Hm[j].values()) for j in Hm}
    vmaj = {n: QHm[n + 1].get((n + 2) // 2, Fr(0)) for n in range(2, N - 1, 2)}

    # ---- lambda = 0 a-priori bound at radius R (comparison function phi)
    Phi = P["Phimax"]
    k = sigma * R / (1 - sigma * R * Phi)
    assert 1 / (1 - k * PI) <= Phi, "Phimax not consistent"
    den = 1 - sigma * R * Phi          # lower bound for |1 + S u|
    Kn = {n: avg_power(k * PI, n + 2) / den for n in range(2, N - 1, 2)}

    # ---- improved bound for W_{2i} - 1 - (2i+2)<rho1>
    def eps_first_order(m):
        if not P["first_order"]:
            return None
        tot = Fr(0)
        inner = Fr(0)
        for t in range(1, M + 1):
            th = PI * Fr(t, M)
            phi = 1 / (1 - k * th)
            X = phi - 1
            Y = sigma * R * phi
            g = phi ** 2 / (1 - Y) - 1                    # (1+X)^2/(1-Y) - 1
            inner += PI / M * g                           # >= int_0^th g
            f = phi ** m / (1 - Y) - 1 - m * X - Y + m * sigma * R * inner + sigma * R * X
            tot += f
        return tot / M

    # ---- remainder R_N at radius R2 = Rp with lambda = 0
    Phi2 = P["Phimax2"]
    k2 = sigma * Rp / (1 - sigma * Rp * Phi2)
    assert 1 / (1 - k2 * PI) <= Phi2
    Mq = sum(QHm[N].values())
    Qstar = Mq * Rp ** (N - 1) * Phi2 ** (N + 1) / (1 - sigma * Rp * Phi2)
    ratio = R / Rp
    # max_{j >= N-1} c_i(j) ratio^j
    def cmax(i):
        if i != 2:
            return {1: Fr(1), 3: Fr(4, 5)}[i] * ratio ** (N - 1)
        best = Fr(0)
        j = N - 1
        while True:
            val = Fr(j, 3) * ratio ** j
            best = max(best, val)
            if (j + 1) * ratio <= j:   # decreasing from here on
                break
            j += 1
        return best

    e = {}
    for i in (1, 2, 3):
        n0 = 2 * i
        if P["first_order"]:
            lead = (2 * i + 2) * Fr(7, 6) * R + eps_first_order(2 * i + 2)
        else:
            lead = Kn[n0] - 1
        body = Fr(0)
        for n in range(n0 + 2, N - 1, 2):
            key = f"{n},{i}"
            if key in FOC:
                B = Fr(FOC[key])
            else:
                B = {1: Fr(1), 2: Fr(n, 3), 3: Fr(4, 5)}[i] * (Fr(FOC[f"{n},v"]) if f"{n},v" in FOC else vmaj[n])
            body += B * R ** (n - n0) * Kn[n] / ALPHA[i]
        tail = Qstar * cmax(i) / (ALPHA[i] * R ** n0)
        e[i] = lead + body + tail
        out[f"e{i}"] = (lead, body, tail, e[i])

    # ---- lambda part at radius Rp, |lambda| <= L
    Al = P["Alam"]
    yl = Al * Rp
    assert 1 + PI * Al * (L + sigma * yl) / (1 - sigma * yl) < Al
    gam = (L + 2 * sigma * yl + sigma ** 2 * yl ** 2) / (1 - sigma * yl) ** 2
    assert PI * gam / 2 < 1
    V = Al / ((1 - sigma * yl) * (1 - PI * gam / 2 if P["half"] else 1 - PI * gam))
    eta = sum(Fr(j, 2) * Mj[j] * yl ** (j - 2) for j in range(3, N + 1))
    assert eta < 1 and Al * Rp < 1 / Fmod     # hypotheses of the zero lemma (h monotone, transversality)
    out["eta"] = eta
    e[0] = Al * V * (1 + eta) - 1
    out["e0"] = e[0]

    # ---- section 5: cycles meeting |z| <= s0
    lam_max = Fmod * s0
    assert lam_max <= L
    J0 = y0 * (lam_max + Fmod * y0) / (1 - Fmod * y0)
    assert s0 + PI * J0 < y0
    assert y0 < R < Rp
    p = (y0 / R) ** 2
    delta = (1 + PI * J0 / R + p) ** 3 - 1
    estar = max(e[1], e[2])
    assert estar <= 1 and delta < 1
    kappa = max(e[0] - estar, Fr(0)) * p ** 3
    Fq = (estar * delta + e[3] + kappa) / (1 - delta - kappa)
    out.update(delta=delta, p=p, kappa=kappa, Fq=Fq)
    ok = Fq < 1
    # consequences (2)
    if ok:
        base = e[3] + delta + max(e[0] - 1, Fr(0)) * p ** 3 * (1 + Fq)
        out["c_a2b"] = base / (1 - e[2]) * ALPHA[3] / ALPHA[2] * R ** 2      # |a-2b| <= c |b||b^2-d^2-e^2|
        out["c_c"] = base / (1 - e[1]) * ALPHA[3] / ALPHA[1] * R ** 4        # |c| <= c |b e (2a+b)(b^2-d^2-e^2)|
        out["c_lam"] = (1 + Fq) * p ** 3 * ALPHA[3] / 2 * R ** 6             # |lam| <= c |g3|
    # ---- hierarchy: one or two units of multiplicity (Theorem 1.3)
    for j in (1, 2):
        dj = (1 + PI * J0 / R + p) ** j - 1
        tau = p ** j / (1 - dj)
        assert dj < 1 and e[0] * tau < 1
        out[f"delta{j}"] = dj
        out[f"tau{j}"] = tau
        if j == 1:
            # A0 <= c1 * sum_{i>=1} (1+e_i) A_i
            out["h1_c"] = tau / (1 - e[0] * tau)
        else:
            mu = max(e[0] - 1, Fr(0)) * tau / (1 - e[0] * tau)
            den = 1 - e[1] - mu * e[1]
            assert den > 0
            # A1 <= h2_A2 * A2 + h2_A3 * A3
            out["h2_A2"] = (e[2] + dj + mu * (1 + e[2])) / den
            out["h2_A3"] = (e[3] + dj + mu * (1 + e[3])) / den
            # A0 <= tau/(1-e0 tau) (e1 A1 + (1+e2) A2 + (1+e3) A3)
            out["h2_lam"] = tau / (1 - e[0] * tau)
    out["ok"] = ok
    if verbose:
        for kk, vv in out.items():
            if isinstance(vv, tuple):
                print(f"  {kk}: lead={float(vv[0]):.5f} body={float(vv[1]):.3e} tail={float(vv[2]):.3e} total={float(vv[3]):.5f}")
            elif isinstance(vv, Fr):
                print(f"  {kk} = {float(vv):.6g}")
            else:
                print(f"  {kk} = {vv}")
    return out, e


PRESETS = {
    # notebook constants (R=1/250, R'=1/240, s0=1/750, y0=1.04 s0); sigma = 5, no first-order
    # correction, crude V (pi*gamma), F = 4.
    "note": dict(R=Fr(1, 250), Rp=Fr(1, 240), N=30, s0=Fr(1, 750), y0=Fr(104, 100) * Fr(1, 750),
                 sigma=Fr(5), L=Fr(1, 180), M=200, Fmod=Fr(4), Phimax=Fr(111, 100),
                 Phimax2=Fr(111, 100), Alam=Fr(111, 100), first_order=False, half=False),
    # constants of the main theorem
    "main": dict(R=Fr(1, 110), Rp=Fr(1, 105), N=36, s0=Fr(1, 360), y0=Fr(3, 1000),
                 sigma=Fr(31, 8), L=Fr(79, 20) * Fr(1, 360), M=400, Fmod=Fr(79, 20),
                 Phimax=Fr(1132, 1000), Phimax2=Fr(114, 100), Alam=Fr(123, 100),
                 first_order=True, half=True),
}

if __name__ == "__main__":
    name = sys.argv[1] if len(sys.argv) > 1 else "note"
    P = PRESETS[name]
    print("preset", name)
    out, e = run(P)
    print("RESULT", "OK" if out["ok"] else "FAIL")
    if name == "note":
        # the notebook's statement (2)
        assert out["c_a2b"] < Fr(1, 28000) and out["c_c"] < Fr(1, 6 * 10 ** 9) and out["c_lam"] < Fr(1, 10 ** 17)
        print("notebook constants 1/28000, 1/(6e9), 1e-17 certified")
    if name == "main":
        R = P["R"]
        assert out["c_a2b"] <= Fr(1, 5800) and out["c_c"] <= Fr(1, 24 * 10 ** 7) and out["c_lam"] <= Fr(1, 10 ** 15)
        print("Theorem 1.1(3): |a-2b| <= |b||b^2-d^2-e^2|/5800, |c| <= |b e (2a+b)(b^2-d^2-e^2)|/(2.4e8),"
              " |lambda| <= 1e-15 |g3|  certified")
        # Theorem 1.3, one unit:  2|lam| <= h1_c * sum_{i>=1} (1+e_i)|alpha_i| |g_i| R^{2i}
        # claim: |lam| <= (R^2/5) (|g1| + R^2 |g2| + R^4 |g3|)
        for i in (1, 2, 3):
            coeff = out["h1_c"] * (1 + e[i]) * ALPHA[i] / 2       # coefficient of |g_i| R^{2i}
            assert coeff <= Fr(1, 5), (i, coeff)
        # two units: |g1| <= (R^2/2)(|g2| + R^2 |g3|) and |lam| <= (R^4/50)(|g2| + R^2|g3|)
        c2 = out["h2_A2"] * ALPHA[2] / ALPHA[1]
        c3 = out["h2_A3"] * ALPHA[3] / ALPHA[1]
        assert c2 <= Fr(1, 2) and c3 <= Fr(1, 2), (float(c2), float(c3))
        t = out["h2_lam"]
        cl2 = t * (e[1] * out["h2_A2"] + 1 + e[2]) * ALPHA[2] / 2
        cl3 = t * (e[1] * out["h2_A3"] + 1 + e[3]) * ALPHA[3] / 2
        assert cl2 <= Fr(1, 50) and cl3 <= Fr(1, 50), (float(cl2), float(cl3))
        print("Theorem 1.3 constants (1/5 ; 1/2 ; 1/50) certified")
