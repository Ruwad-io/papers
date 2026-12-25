"""Exact-rational verification of the numerical constants in Theorem B (general N):
      rho_N^gen = 4^(-N) / (2^16 N^2 sqrt(N+1)).
Every inequality used in the proof (RESULT.md, section 5) is checked for N = 1..400 with
fractions.Fraction, PI_LO <= pi <= PI_HI, and rigorous upper bounds for exp (Taylor + remainder).
(For N > 400 the same inequalities hold a fortiori: every quantity checked is monotone in N, see RESULT.md.)"""
from fractions import Fraction as Fr
from math import comb, isqrt
PI_LO = Fr(314159265358979, 10**14); PI_HI = Fr(314159265358980, 10**14)

def exp_up(x, n=30):
    """upper bound of e^x for 0 <= x <= 1"""
    assert 0 <= x <= 1
    s = Fr(0); t = Fr(1)
    for k in range(n + 1):
        s += t; t = t * x / (k + 1)
    return s + 3 * t           # remainder <= e * x^(n+1)/(n+1)! <= 3 t
def sqrt_up(x):  # rational upper bound of sqrt(x), integer x
    return Fr(isqrt(x * 10**20) + 1, 10**10)
def sqrt_lo(x):  # rational lower bound of sqrt(x)
    return Fr(isqrt(x * 10**20), 10**10)

ok = True
for N in range(1, 401):
    u_hi = 1 / (10 * PI_LO * N); u_lo = 1 / (10 * PI_HI * N)       # u = 1/(10 pi N)
    # g_N = 2u + u/(1-u) (bound of |G| in the bootstrap region),  gamma_N = pi g/(1-g/2)
    g = 2 * u_hi + u_hi / (1 - u_hi)
    gamma = PI_HI * g / (1 - g / 2)
    c1 = gamma <= Fr(3187, 10000) / N                     # gamma <= 0.3187/N
    c2 = exp_up(Fr(3187, 10000)) <= Fr(7, 5)               # e^gamma <= 1.4 : R' e^gamma <= u with R' = u/1.4
    # s_0 = 4 (1+e^gamma) e^(2N gamma) * 1.4 / (u^2 L_min),  L_min >= 0.98 pi / sqrt(N+1)
    E1 = exp_up(Fr(3187, 10000)); E2 = exp_up(Fr(6374, 10000))
    s0 = 4 * (1 + E1) * E2 * Fr(7, 5) / (u_lo ** 2) / (Fr(98, 100) * PI_LO) * sqrt_up(N + 1)
    # the floating bound 8066 N^2 sqrt(N+1) used in the text:
    c3 = s0 <= 8066 * N * N * sqrt_up(N + 1)
    RN = Fr(1, 4 ** N) / (8 * s0)                          # R_N = 4^-N / (8 s_0)
    rho = Fr(1, 4 ** N * 2 ** 16 * N * N) / sqrt_lo(N + 1)  # >= rho_N^gen (sqrt rounded down): conservative
    delta = rho / (1 - rho)
    # conditions on delta: delta <= u ; (2N+1) pi delta/(1-delta/2) <= 1/100 ; (1+delta/2)^2 <= 1/0.99*... :
    c4 = delta <= u_lo
    x = (2 * N + 1) * PI_HI * delta / (1 - delta / 2)
    c5 = (1 - x) / (1 + delta / 2) ** 2 >= Fr(98, 100)
    # L_j >= 0.98 |kappa_j| and |kappa_j| = 2 pi C(2j+2,j+1)/4^(j+1) >= pi/sqrt(j+1): check for j <= N
    c6 = all((2 * comb(2 * j + 2, j + 1)) ** 2 * (j + 1) >= 4 ** (2 * j + 2)
             for j in range(N + 1))                        # (2 C(2j+2,j+1)/4^(j+1))^2 (j+1) >= 1
    # confinement: rho e^V < R_N, V = pi g''/(1-g''/2), g'' = delta + R_N/(1-R_N)
    g2 = delta + RN / (1 - RN)
    V = PI_HI * g2 / (1 - g2 / 2)
    c7 = V < 1 and rho * exp_up(V) < RN
    # R_0 = 2^-N/(8 s0) <= R' = u/1.4
    c8 = Fr(1, 2 ** N) / (8 * s0) <= u_lo * Fr(5, 7)
    allc = all([c1, c2, c3, c4, c5, c6, c7, c8])
    ok = ok and allc
    if N <= 6 or not allc or N % 100 == 0:
        print(f"N={N}: gamma<=0.3187/N {c1}, e^0.3187<=1.4 {c2}, s0<=8066N^2sqrt(N+1) {c3} (s0={float(s0):.4g}), "
              f"delta<=u {c4}, L_j>=0.98|kappa_j| {c5}, |kappa_j|>=pi/sqrt(j+1) {c6}, confinement {c7}, R_0<=R' {c8}; "
              f"rho_N^gen = {float(rho):.4e}")
print("ALL CHECKS PASSED for N=1..400" if ok else "SOME CHECK FAILED")
