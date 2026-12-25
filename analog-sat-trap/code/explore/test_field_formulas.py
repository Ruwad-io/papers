#!/usr/bin/env python3
"""EXACT (sympy). Re-derives from the original system ds/dt = -grad sum a K^2, da/dt = a K, in the time
x = e^{t/8} with b = a/x, the per-equation contributions used by the validated integrator:
   s_i' (from e) = h_i - B s_i + f_{e,i},   x h_i' = -B s_i + g_{e,i},   x B' = beta_e,
for both signs sigma of the equation, and the polynomial majorants used in the late-phase lemma
(remainders ftilde, rho, g, beta, with every monomial bounded by |s|<=u, |h|<=eta, 0<B<=Bm)."""
import itertools, sympy as sp
si, sj, sk, hi, hj, hk, B, x = sp.symbols('s_i s_j s_k h_i h_j h_k B x')
u, eta, Bm = sp.symbols('u eta Bm', positive=True)
def formulas(sig):
    Pi = (1+sj**2)*(1+sk**2)
    f = (Pi-1)*(hi-si*B) - 2*sig*sj*(1+sk**2)*hk - 2*sig*sk*(1+sj**2)*hj + 4*sig*sj*sk*B \
        + 2*si*sj*(1+sk**2)*hj + 2*si*sk*(1+sj**2)*hk - 4*sig*si*sj*sk*hi
    g = -sig*(sj*hk+sk*hj) + sig*B*sj*sk + si*(sj*hj+sk*hk) - sig*si*sj*sk*hi
    beta = -si*hi-sj*hj-sk*hk + sig*(sj*sk*hi+si*sj*hk+si*sk*hj) - sig*si*sj*sk*B
    return f, g, beta
ok = True
for sig in (1, -1):
    rows = [c for c in itertools.product([1,-1],repeat=3) if c[0]*c[1]*c[2]==sig]
    S = (si, sj, sk); Hs = (hi, hj, hk)
    tot_s = 0; tot_h = 0; tot_B = 0
    for c in rows:
        K = sp.Rational(1,8)*sp.prod([1-c[l]*S[l] for l in range(3)])
        bc = B + sum(c[l]*Hs[l] for l in range(3))
        # ds_i/dt contribution = -a_c d(K^2)/ds_i ; s_i' = (8/x) ds_i/dt with a_c = x b_c
        tot_s += 8*bc*(-sp.diff(K**2, si))
        # b_c' = b_c (8K-1)/x  ->  x h_i' = <b_c (8K-1) c_i>,  x B' = <b_c (8K-1)>
        tot_h += sp.Rational(1,4)*c[0]*bc*(8*K-1)
        tot_B += sp.Rational(1,4)*bc*(8*K-1)
    f, g, beta = formulas(sig)
    r1 = sp.expand(tot_s - (hi - B*si + f)); r2 = sp.expand(tot_h - (-B*si + g)); r3 = sp.expand(tot_B - beta)
    print(f"sigma={sig}: residuals {r1}, {r2}, {r3}")
    ok &= (r1 == 0 and r2 == 0 and r3 == 0)
    ft = sp.expand(f + 2*sig*(sj*hk+sk*hj)); rho = sp.expand(f - g + sig*(sj*hk+sk*hj))
    def majorant(p):
        p = sp.Poly(sp.expand(p), si, sj, sk, hi, hj, hk, B)
        m = 0
        for mon, co in p.terms():
            ds = sum(mon[:3]); dh = sum(mon[3:6]); dB = mon[6]
            m += abs(co)*u**ds*eta**dh*Bm**dB
        return sp.expand(m)
    for name, p in (("ftilde", ft), ("rho", rho), ("g", g), ("beta", beta)):
        print(f"  majorant of |{name}| (sigma={sig}): {sp.factor(majorant(p))}")
print("ALL FORMULAS VERIFIED" if ok else "MISMATCH")
