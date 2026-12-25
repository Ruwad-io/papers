"""Numerical (high precision, non-rigorous) check of Lemma 11.8 of the OpenAI manuscript on the
quadratic three-cycle example of article K (Sec. 'A numerical example').

Field (K's normal form): zdot = (lam+i) z + A z^2 + b z zbar + C zbar^2.
Rotated field (Lemma 11.8): V + mu(-Q,P)  <=>  zdot = (1+i mu) f(z).
Polar coordinates, theta as independent variable:
   dr/dtheta = r (Re - mu Im) / (Im + mu Re)  where  Re = lam + r ReG, Im = 1 + r ImG,
   G(theta) = A e^{i th} + b e^{-i th} + C e^{-3 i th}.
We compute, independently:
  (a) D(r0,0) = r(2pi) - r0 ;
  (b) D_mu(r0,0) from the variational equation in theta;
  (c) D_mu(r0,0) from the closed formula (11.8):  -w(T)/V_y(z(T)),
      w(T) = int_0^T exp(int_s^T div) |V|^2 ds  (time integrals converted to theta);
  (d) psi(r) = -D/D_mu (first order in mu; |mu| ~ 1e-24 so the error is O(mu^2) ~ 1e-48 relative),
      its critical points and critical values -> number of cycles of the rotated field V_mu
      in the disc |z| <= 1/360 for every mu.
Integrator: classical explicit Taylor-free scheme = mpmath.odefun (Taylor series, adaptive degree)."""
import mpmath as mp, sys, time
mp.mp.dps = 50

# ---- parameters of K's example (recomputed here exactly as in K, independent code) ----
b = mp.mpf(1)/2; e = mp.mpf(2)/5; d = mp.mpf(3)/10 - mp.mpf(1)/100
rho = [mp.mpf('0.0004')**2, mp.mpf('0.0008')**2, mp.mpf('0.0012')**2]
qq = b*b - d*d - e*e
a = 2*b
for _ in range(60):
    g3 = b*b*e*(2*a + b)*qq
    a = 2*b + (-mp.mpf(15)/8*g3*sum(rho))/(b*e*(2*a + b))
g3 = b*b*e*(2*a + b)*qq
s2 = rho[0]*rho[1] + rho[0]*rho[2] + rho[1]*rho[2]
c = (mp.mpf(5)/8*g3*s2)/b
lam = mp.mpf(5)/8*g3*rho[0]*rho[1]*rho[2]
A = mp.mpc(a, c); B = mp.mpf(b); C = mp.mpc(d, e)
print("a =", mp.nstr(a, 15), "c =", mp.nstr(c, 6), "d =", d, "e =", e, "lambda =", mp.nstr(lam, 6), "g3 =", mp.nstr(g3, 6))

def G(th):
    return A*mp.expj(th) + B*mp.expj(-th) + C*mp.expj(-3*th)

def rhs(th, Y):
    # Y = [r, v (= dr/dmu), I (= int div dt), J (= int exp(-I)|V|^2 dt), t]
    r, v, I, J, t = Y
    g = G(th); gr, gi = g.real, g.imag
    Re = lam + r*gr; Im = 1 + r*gi
    F = r*Re/Im
    # dF/dr and dF/dmu at mu = 0
    Fr = (Re + r*gr)/Im - r*Re*gi/Im**2
    # with mu: num = Re - mu Im, den = Im + mu Re ; d/dmu (r num/den) at 0 = r(-Im*Im - Re*Re)/Im^2
    Fmu = -r*(Im*Im + Re*Re)/Im**2
    # Cartesian quantities: zdot = z (Re + i Im)  => |V|^2 = r^2 (Re^2+Im^2)
    # div V = 2 Re(f_z) where f = (lam+i)z + A z^2 + B z zbar + C zbar^2 ; f_z = lam+i+2Az+B zbar ; div = 2 Re(f_z) + ... careful:
    z = r*mp.expj(th)
    fz = (lam + 1j) + 2*A*z + B*mp.conj(z)
    fzb = B*z + 2*C*mp.conj(z)
    div = 2*fz.real          # div(P,Q) = 2 Re(d f/dz) for f = P + iQ (the zbar-derivative does not enter)
    V2 = r*r*(Re*Re + Im*Im)
    dt = 1/Im                 # dt/dtheta = 1/thetadot, thetadot = Im
    return [F, Fr*v + Fmu, div*dt, mp.exp(-I)*V2*dt, dt]

def run(r0):
    sol = mp.odefun(rhs, 0, [mp.mpf(r0), mp.mpf(0), mp.mpf(0), mp.mpf(0), mp.mpf(0)])
    r, v, I, J, t = sol(2*mp.pi)
    D = r - r0
    wT = mp.exp(I)*J
    x = r
    Vy = x*(1 + x*(A + B + C).imag)    # V_y at the real point (x,0): Im f(x) with f(x)=(lam+i)x+(A+B+C)x^2
    return D, v, -wT/Vy, t

if __name__ == "__main__":
    t0 = time.time()
    D, v, vf, T = run(mp.mpf('0.0004'))
    print("test r0=4e-4: D =", mp.nstr(D, 8), " D_mu(var) =", mp.nstr(v, 20), " D_mu(11.8) =", mp.nstr(vf, 20), " T =", mp.nstr(T, 12), " time", round(time.time()-t0, 1), "s")
