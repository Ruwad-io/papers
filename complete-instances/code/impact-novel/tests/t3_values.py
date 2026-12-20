"""t3: numerical values used in note.tex (not part of any proof).
Gamma_m = min_{0<g<1} (1+g+...+g^{m-1}) / g^{(m-1)/3}  (Lovasz--Sauermann Thm 1.2/1.3: the
tri-coloured capacity of Z_m for prime powers m).  sigma(Z_m) = log_m Gamma_m.
Also: log_v(v-1), and the lower bound log_7 4 for the Fano Moore powers."""
import math
from scipy.optimize import minimize_scalar

def Gamma(m):
    f = lambda g: sum(g**i for i in range(m)) / g**((m-1)/3)
    r = minimize_scalar(f, bounds=(1e-9, 1-1e-12), method='bounded', options={'xatol':1e-14})
    return r.fun, r.x

print("m   Gamma_m      sigma=log_m Gamma_m   prime power?")
for m in [2,3,4,5,7,8,9,11,13,16,25,27,49,125]:
    G, g = Gamma(m)
    print(f"{m:<4d}{G:.6f}   {math.log(G)/math.log(m):.6f}")
b = math.log2(3) - 2/3
print("b = log2 3 - 2/3 =", b)
G9 = Gamma(9)[0]; G3 = Gamma(3)[0]
print("Z_9^k  vs (Z_3^2)^k, same N=9^k: exponent log_9 Gamma_9 =", math.log(G9)/math.log(9),
      " ; cap-set exponent sigma_3 in [log_3 2.2202=", math.log(2.2202)/math.log(3), ", log_3 Gamma_3 =", math.log(G3)/math.log(3), "]")
G4 = Gamma(4)[0]
print("Z_4^k exponent log_4 Gamma_4 =", math.log(G4)/math.log(4), " vs F_2^{2k}: b =", b)
# condition |G[2]|^2 >= |G| for Z_4: |2G|=2 = 4^{1/2}
print("Z_4: |2G^k| = 2^k = N^{1/2} <= N^{sigma}, sigma =", math.log(G4)/math.log(4))
# strong-(CL) remark: Z_5 x Z_7
G5, G7, G2 = Gamma(5)[0], Gamma(7)[0], Gamma(2)[0]
s35 = math.log(G5*G7)/math.log(35)
print("log_35(Gamma_5 Gamma_7) =", s35, " sigma_7 =", math.log(G7)/math.log(7), " (strong CL for Z_35 would need sigma >= sigma_7)")
s10 = math.log(G2*G5)/math.log(10)
print("log_10(Gamma_2 Gamma_5) =", s10, " sigma_5 =", math.log(G5)/math.log(5))
print("slice-rank upper bounds for Z_10 capacity: 2*Gamma_5 =", 2*G5, " 5*Gamma_2 =", 5*G2, " needed < 10^sigma_5 =", 10**(math.log(G5)/math.log(5)))
for v in [3,7,9,13,15]:
    print(f"v={v}: log_v(v-1) = {math.log(v-1)/math.log(v):.4f}")
print("Fano Moore powers: cap of size 4 in Fano => Theta_M(Fano) >= 4, exponent >= log_7 4 =", math.log(4)/math.log(7))
print("trivial STS (v=3): AG(n,3), exponent = cap-set exponent, >= log_3 2 =", math.log(2)/math.log(3))
