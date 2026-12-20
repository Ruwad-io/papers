"""Numerical evaluation of the non-asymptotic width bounds of note.tex (impact-asym).
All quantities are upper bounds on J = max number of costly decisions on a path;
width <= J+3, PC degree <= J+4.  Exact rational/float arithmetic as indicated."""
import math, sys
from functools import lru_cache

from functools import lru_cache
@lru_cache(maxsize=None)
def beta(D):
    """beta(D) = max_{0<q<=1} q - 1.5(D-1)q^2 - (D-1)^3 q^3 ; |L(S)| <= m/beta(D) if all degrees <= D.
    Closed form: the maximiser solves 1 - 3(D-1)q - 3(D-1)^3 q^2 = 0."""
    if D <= 1: return 1.0
    d = float(D-1); a = 1.5*d; b = d**3
    q = (-2*a + math.sqrt(4*a*a + 12*b))/(6*b)
    q = min(q, 1.0)
    return q - a*q*q - b*q**3

def kleinberg_tc2(k):
    return 6*math.comb(k, k//3)

def theta(p):
    # theta_p = min_rho (1+..+rho^{p-1}) rho^{-(p-1)/3}
    lo, hi = 1e-9, 1.0
    f = lambda r: sum(r**i for i in range(p))*r**(-(p-1)/3)
    for _ in range(300):
        m1 = lo+(hi-lo)/3; m2 = hi-(hi-lo)/3
        if f(m1) < f(m2): hi = m2
        else: lo = m1
    return f((lo+hi)/2)

def m_upper(p, k):
    """Upper bound on m_p(k) valid for all k (log2 returned as float to avoid overflow)."""
    if p == 2:
        return math.log2(kleinberg_tc2(k))
    return math.log2(3) + k*math.log2(theta(p))

def thmB_J(nP, m):
    """Theorem B: J <= min_h 1 + floor(nP/(h+1)) + sum_D min(B(D),2M)/(D(D+1)), M=(2h-1)nP,
    B(D) = m/beta(D) (also <= nP*D/3).  nP, m floats (may be huge -> use logs?)"""
    best = float('inf'); besth = None
    # search h over a geometric grid
    hs = sorted(set(int(1.04**i) for i in range(0, 1200) if 1.04**i < 1e12))
    for h in hs:
        if h < 1: continue
        M = (2*h-1)*nP
        S = 0.0
        D = 1
        while True:
            B = min(m/beta(D), nP*D/3.0)
            if B >= 2*M:
                S += 2*M/D   # tail: sum_{D'>=D} 2M/(D'(D'+1)) = 2M/D
                break
            S += B/(D*(D+1))
            D += 1 if D < 2000 else max(1, D//200)  # coarse steps only for huge D (handled below)
            if D > 2000:
                # continue with step-doubling using monotonicity: B increasing, 1/(D(D+1)) decreasing
                # upper bound the block [D, 2D) by B(2D)*(1/D - 1/(2D))
                while True:
                    B2 = min(m/beta(2*D), nP*2*D/3.0)
                    if B2 >= 2*M:
                        S += 2*M/D
                        break
                    S += B2*(1.0/D - 1.0/(2*D))
                    D *= 2
                break
        J = 1 + nP/(h+1) + S
        if J < best: best, besth = J, h
    return best, besth

if __name__ == '__main__':
    for D in [1,2,3,5,10,100,10**4]:
        b = beta(D)
        print(f"beta({D}) = {b:.5f};  1/beta = {1/b:.3f};  (D-1)^1.5/beta... ratio 1/(beta*(D-1)^1.5) = {(1/(b*(D-1)**1.5)) if D>1 else float('nan'):.4f}")

# ---------------------------------------------------------------- high regime + endgame
def high_regime(nP, D, h):
    """costly children in the high regime: rule (b) <= floor(nP/(h+1))+1, rule (c) <= floor((2h-1)nP/ceil(D/2))"""
    return 1 + nP//(h+1) + ((2*h-1)*nP)//((D+1)//2)

def fourier_end_p2(V, D):
    """p=2 endgame: S subset of F_2^k minus 0, all degrees <= D-1, |S|=s.  min_H |S cap H| <= [s(V-2s)+2(D-1)V]/(2(V-s));
    also <= s.  s <= V/2 + D - 1.  Return max over s of the min (exact integer scan over s is too long; use calculus+check)."""
    best = 0.0
    smax = V//2 + D - 1
    # the function g(s) = [s(V-2s)+2(D-1)V]/(2(V-s)) ; maximise min(s, g(s)) over 1<=s<=smax
    # scan on a grid fine enough (g is smooth; we take max over grid and add a safety margin of the local Lipschitz bound)
    import numpy as np
    s = np.linspace(1, smax, 200001)
    g = (s*(V-2*s) + 2*(D-1)*V)/(2*(V-s))
    val = np.minimum(s, g)
    i = int(np.argmax(val))
    # Lipschitz safety: |dg/ds| <= (V)/(V-smax) * 2 on the range; grid step
    step = (smax-1)/200000
    return float(val[i]) + 2*step*V/(V-smax) + 1

def thm_half(nP, N, p):
    """all p: endgame cost <= s <= s_end(D) with s_end = floor((N+3)/2)+D-1 (p odd) or N/2 + D - 1 (p=2)"""
    best = (float('inf'), None)
    for D in sorted(set(int(1.05**i) for i in range(0, 600))):
        if D < 2 or D > nP: continue
        h = max(1, int(round(math.sqrt(D)/2)))
        for hh in {h-1, h, h+1}:
            if hh < 1: continue
            send = (N+3)//2 + D - 1
            J = high_regime(nP, D, hh) + send
            if J < best[0]: best = (J, (D, hh))
    return best

def thm_fourier_p2(k):
    V = 2**k; nP = V-1
    best = (float('inf'), None)
    for D in sorted(set(int(1.05**i) for i in range(0, 700))):
        if D < 2 or D > nP: continue
        h0 = max(1, int(round(math.sqrt(D)/2)))
        for hh in {h0-1, h0, h0+1}:
            if hh < 1: continue
            J = high_regime(nP, D, hh) + fourier_end_p2(V, D)
            if J < best[0]: best = (J, (D, hh))
    return best

# ---------------------------------------------------------------- p = 3 endgame (Meshulam-type recursion)
def Gamma(s, c):
    """max |a0 + a1 w + a2 w^2| over 0<=a_i<=c, sum a_i = s (w = exp(2 pi i/3)); requires s <= 3c"""
    if s <= c: return s
    if s <= 2*c: return math.sqrt(3*c*c - 3*c*s + s*s)
    return 3*c - s

R3_EXACT = {0: 1, 1: 2, 2: 4, 3: 9, 4: 20, 5: 45, 6: 112}   # cap numbers r_3(d), d<=6 (known exactly)

def s_hat_p3(kmax, delta):
    """upper bounds shat[d] >= max |S|, S subset F_3^d with every point on <= delta lines of L(S).
    Recursion (Lemma P3 of note.tex): s^2/N <= Gamma(s, shat[d-1]) (1 - s/N) + 2 delta + 1 (N = 3^d),
    s <= 3 shat[d-1].  Base shat[0] = 1.  For delta = 0 also the exact r_3(d), d <= 6.
    Exact integer check: we test every integer s in [0, hi] when hi <= 2*10^6, else a grid plus
    an exact check of all integers between the last good grid point and the next grid point."""
    import numpy as np
    sh = [1]
    for d in range(1, kmax+1):
        N = 3**d; c = sh[-1]
        hi = min(N, 3*c)
        def okv(s):
            s = s.astype(np.float64)
            G = np.where(s <= c, s, np.where(s <= 2*c, np.sqrt(np.maximum(3.0*c*c - 3.0*c*s + s*s, 0)), 3.0*c - s))
            return s*s/N <= G*(1 - s/N) + 2*delta + 1 + 1e-9
        top = 0
        CH = 4*10**6
        for a in range(0, hi+1, CH):          # every integer s in [0, hi] is tested
            s = np.arange(a, min(hi, a+CH-1)+1)
            okm = okv(s)
            if okm.any(): top = max(top, int(s[okm].max()))
        if delta == 0 and d in R3_EXACT: top = min(top, R3_EXACT[d])
        sh.append(top)
    return sh

def thm_p3(k):
    N = 3**k
    best = (float('inf'), None)
    for D in sorted(set(int(1.12**i) for i in range(0, 300))):
        if D < 1 or D > N: continue
        send = s_hat_p3(k, D-1)[k]
        h0 = max(1, int(round(math.sqrt(D)/2)))
        for hh in range(max(1,h0-2), h0+3):
            J = high_regime(N, D, hh) + send if D >= 2 else send
            if J < best[0]: best = (J, (D, hh, send))
    return best

def thm_p3_fast(k, Ds=None):
    N = 3**k
    best = (float('inf'), None)
    if Ds is None:
        Ds = sorted(set(int(1.25**i) for i in range(0, 120) if 2 <= int(1.25**i) <= N))
    for D in Ds:
        send = s_hat_p3(k, D-1)[k]
        h0 = max(1, int(round(math.sqrt(D)/2)))
        cand = [(high_regime(N, D, hh) + send, hh) for hh in range(max(1,h0-2), h0+3)]
        for J, hh in cand:
            if J < best[0]: best = (J, (D, hh, send))
    return best

def thm_fourier_p2_analytic(k):
    """Theorem F (p=2) with the closed-form endgame bound
       end(D) = (3-2 sqrt2) V/2 + 2(D-1)V/(V-2D+2)   (valid for 2(D-1) < V)."""
    V = 2**k; n = V-1
    c = (3-2*math.sqrt(2))/2
    best = (float('inf'), None)
    for D in sorted(set(int(1.03**i) for i in range(0, 1200))):
        if D < 2 or 2*(D-1) >= V: continue
        end = math.floor(c*V + 2*(D-1)*V/(V-2*D+2))
        h0 = max(1, int(round(math.sqrt(D)/2)))
        for hh in range(max(1,h0-3), h0+4):
            J = high_regime(n, D, hh) + end
            if J < best[0]: best = (J, (D, hh))
    return best
