"""Certification of the explicit radius rho_N (Theorem A of RESULT.md).

usage: python3 certify.py N G G0 R0 q rho TR0 [float] [radii]
  N     : F has odd coefficients a_1, a_3, ..., a_{2N+1} only (degree m = 2N+1 or 2N+2, or even
          coefficients of arbitrary degree), |a_k| <= 1 for k >= 2.
  G     : truncation grade of the majorant series (grade = alpha_1 + power of r)
  G0    : grade up to which the exact Taylor coefficients of d are used (file true_K_K.pkl, K >= G0,
          produced by trueseries.py)
  R0    : radius of the first disc;  R_i = R0 * q^(i/N) (or R0*radii[i-1]) rounded down
  rho   : claimed radius;  delta := rho/(1-rho)  (energy argument for |a_1| >= delta)
  TR0   : scaled radius T*R0 for the Cauchy tail estimate
Every inequality is checked in exact rational arithmetic (fractions.Fraction) unless 'float' is given
(float mode is used only to explore parameters).
"""
import sys, pickle, math, glob
from fractions import Fraction as Fr
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from majorant import build, solution_coeffs

PI_LO = Fr(314159265358979, 10**14)
PI_HI = Fr(314159265358980, 10**14)
assert PI_LO < math.pi < PI_HI and PI_HI - PI_LO == Fr(1, 10**14)
# (pi = 3.14159265358979323846..., so PI_LO < pi < PI_HI holds for the true pi, not only for the float)
_cache = {}


def true_series(G0):
    K = None
    for f in glob.glob(__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/out/true_*_*.pkl'):
        k = int(f.split('_')[-1].split('.')[0])
        if k >= G0 and (K is None or k < K[0]):
            K = (k, f)
    if ('T', K) not in _cache:
        _cache[('T', K)] = pickle.load(open(K[1], 'rb'))
    return K, _cache[('T', K)]


def absbound(v):
    """upper bound of |sum_p c_p pi^p| using PI_LO <= pi <= PI_HI"""
    U = Fr(0); L = Fr(0)
    for p, c in v.items():
        a, b = c * PI_LO ** p, c * PI_HI ** p
        U += max(a, b); L += min(a, b)
    return max(abs(U), abs(L))


def run(N, G, G0, R0, q, rho, TR0, FLOAT=False, radii=None, quiet=False):
    R0 = Fr(R0); q = Fr(q); rho = Fr(rho); TR0 = Fr(TR0)
    num = (lambda x: float(x)) if FLOAT else (lambda x: x)
    one = 1.0 if FLOAT else Fr(1)
    log = []

    def out(*s):
        if not quiet: print(*s)
        log.append(' '.join(str(x) for x in s))

    delta = rho / (1 - rho)          # delta/(1+delta) = rho
    Rs = [R0]
    for i in range(1, N + 1):
        x = float(R0) * float(q) ** (i / N) if radii is None else float(R0) * radii[i - 1]
        Rs.append(Fr(math.floor(x * 1e12), 10**12))
    for i in range(N):
        assert Rs[i + 1] < Rs[i]
    RN = Rs[-1]
    out(f"N={N} G={G} G0={G0}  R_0={R0}  radii R_i={[str(x) for x in Rs]}")
    out(f"rho={rho} (={float(rho):.6g})  delta=rho/(1-rho)={delta} (={float(delta):.6g})")

    # ---- 1. exact low-grade Taylor coefficients of d
    K, T = true_series(G0)
    out(f"exact coefficients from {K[1]} (all monomials of grade <= {K[0]})")
    E = [Fr(0)] * (N + 1)
    nexact = 0
    for (al, n), v in T.items():
        if al[0] + n > G0: continue
        if any(al[k - 1] > 0 for k in range(2 * N + 3, len(al) + 1, 2)): continue  # a_odd, odd>2N+1, are 0
        odd = [j for j in range(N + 1) if al[2 * j] > 0]
        if not odd:
            raise AssertionError(('nonzero coefficient on the centre set F even', al, n))
        j = max(odd)
        if n == 2 * j + 1:
            continue          # a_1^e a_{2j+1} r^{2j+1}: part of phi_j(a_1), treated exactly
        nexact += 1
        E[j] += absbound(v) * delta ** al[0] * R0 ** n
    out(f"check: no monomial of d without odd coefficient (ideal (a_1,a_3,...)) up to grade {G0}: OK")
    out(f"exact part ({nexact} monomials) of E_j:", [f"{float(x):.4e}" for x in E])

    # ---- 2. majorant coefficients, G0 < grade <= G
    key = ('S', N, G, FLOAT)
    if key not in _cache:
        _cache[key] = solution_coeffs(build(N, G, one=one), num(2 * PI_HI), one=one)
    S = _cache[key]
    Em = [0 * one] * (N + 1)
    for k, v in S.items():
        a = k[:-1]; n = k[-1]
        if a[0] + n <= G0: continue
        odd = [j for j in range(N + 1) if a[j] > 0]
        if not odd: continue
        j = max(odd)
        if n == 2 * j + 1: continue
        Em[j] += v * num(delta) ** a[0] * num(R0) ** n
    out(f"majorant part ({G0}<grade<={G}):", [f"{float(x):.4e}" for x in Em])

    # ---- 3. tail (grade > G): Cauchy estimate with the majorant ODE at the scaled point
    Tsc = TR0 / R0
    b1 = Tsc * delta

    def Gp(r):
        return b1 + sum(r ** (2 * j) for j in range(1, N + 1)) + r / (1 - r * r)

    def H(r):
        g = Gp(r)
        assert g < 2
        return r * g / (1 - g / 2)
    step = Fr(1001, 1000)
    r = TR0; I = 0 * one; target = num(2 * PI_HI)
    while I < target:
        rn = Fr(math.ceil(float(r * step) * 1e9), 10**9)
        if rn <= r: rn = r + Fr(1, 10**9)
        I += num(rn - r) / num(H(rn))
        r = rn
        if Gp(r) > Fr(19, 10):
            out("tail: majorant blows up, reduce TR0")
            return dict(ok=False, log=log)
    rstar = r
    tail = num(rstar) * num(Tsc) ** (-(G + 1)) / (1 - 1 / num(Tsc))
    out(f"tail: T={float(Tsc):.4g}; majorant solution at scaled point <= {float(rstar):.6g}; tail <= {float(tail):.3e}")

    # ---- 4. normalised eta_j
    eta = []; Ls = []
    for j in range(N + 1):
        div = (delta if j == 0 else 1) * R0 ** (2 * j + 1)
        kap = 2 * PI_LO * math.comb(2 * j + 2, j + 1) / Fr(4) ** (j + 1)
        x = (2 * j + 1) * PI_HI * delta / (1 - delta / 2)
        assert x < 1
        L = kap * (1 - x) / (1 + delta / 2) ** 2
        Ls.append(L)
        eta.append((num(E[j]) + Em[j] + tail) / num(div) / num(L))
    out("lower bounds L_j <= |phi_j(a_1)|:", [f"{float(x):.6f}" for x in Ls])
    out("eta_j >= sup |psi_j/phi_j - 1| on D(R_0):", [f"{float(x):.4e}" for x in eta])

    # ---- 5. derivation-division chain
    kp = [one] * (N + 1); et = list(eta); ok = True; ratios = []
    for i in range(N + 1):
        ratios.append(et[i] / kp[i])
        if not et[i] < kp[i]:
            ok = False; break
        if i == N: break
        nk = [0 * one] * (N + 1); ne = [0 * one] * (N + 1)
        Ri, Rn = num(Rs[i]), num(Rs[i + 1])
        x = Rn / Ri
        for j in range(i + 1, N + 1):
            # f = q_j - kappa_j/kappa_i is holomorphic on D(R_i), |f| <= th, f(0) = 0 (all errors vanish at r=0);
            # on D(R_{i+1}): |f| <= th*x (Schwarz) and |r f'| <= th*x/(1-x) (Cauchy)
            th = (et[j] + kp[j] / kp[i] * et[i]) / (kp[i] - et[i])
            nk[j] = 2 * (j - i) * kp[j] / kp[i]
            ne[j] = th * (2 * (j - i) * x + x / (1 - x))
        kp, et = nk, ne
    out("chain eta^(i)_i / kappa^(i)_i (must be < 1):", [f"{float(x):.4e}" for x in ratios], "OK" if ok else "FAIL")

    # ---- 6. confinement of periodic orbits meeting D_rho
    g = delta + RN / (1 - RN)
    V = PI_HI * g / (1 - g / 2)
    assert V < 1
    expV = 1 / (1 - V)          # e^V <= 1/(1-V)
    conf = rho * expV < RN
    out(f"confinement: rho*e^V <= {float(rho * expV):.6g} < R_N = {float(RN):.6g}: {conf}")
    res = bool(ok and conf)
    out("RESULT:", "CERTIFIED" if res else "NOT CERTIFIED", f"rho_{N} = {rho}",
        "(float exploration)" if FLOAT else "(exact rational arithmetic)")
    return dict(ok=res, chain=[float(x) for x in ratios], conf=float(rho * expV / RN), log=log)


if __name__ == '__main__':
    a = sys.argv[1:]
    FLOAT = len(a) > 7 and a[7] == 'float'
    radii = [float(x) for x in a[8].split(',')] if len(a) > 8 and a[8] else None
    r = run(int(a[0]), int(a[1]), int(a[2]), a[3], a[4], a[5], a[6], FLOAT=FLOAT, radii=radii)
    sys.exit(0 if r['ok'] else 1)
