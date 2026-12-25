"""Certificate A. D3 = -det[phi^(i+j)] > 0 for 0<x<=7, 0<Q<=1 (P=2-Q).
A_k = x^(k-2) phi^(k)(x) up to a common positive factor, by the trapezoidal rule on a hyperbola."""
import sys, time
from multiprocessing import Pool
from flint import acb, arb, ctx, fmpq
ctx.prec = 64
MU, AL, D, H, N = 4, fmpq(2,5), fmpq(3,10), fmpq(1,20), 76
al = arb(AL); PI = arb.pi()
NODES = []
for j in range(N+1):
    t = arb(H*j)
    s = MU*acb(1-al.sin()*t.cosh(), al.cos()*t.sinh())
    ds = MU*acb(-al.sin()*t.sinh(), al.cos()*t.cosh())
    w = s.exp()*ds*arb(H)/PI/(2 if j == 0 else 1)
    NODES.append((s, [w*s**k for k in range(5)], s.sqrt(), 1/s))
def errors(H=H, N=N, C=250):
    """trapezoidal error + truncation, |integrand| <= 2*250*81*|s|^(k-3) max(1,|s|^(1/2)) e^{Re s}|s'|"""
    C = arb(2*C*81); q = 1/((2*PI*arb(D)/arb(H)).exp()-1)
    out = []
    for k in range(5):
        def tot(a, t0):         # upper sum of integral_{t0}^infinity of the bound; decreasing step sums
            S = arb(0); n = 400; dt = fmpq(1, 50)
            for i in range(n):
                lo = arb(t0+i*dt); hi = arb(t0+(i+1)*dt)
                smax = MU*(1+hi.cosh()); smin = arb(fmpq(142,100))
                pw = smax**(k-3) if k >= 3 else smin**(k-3)
                S += arb(dt)*pw*smax.sqrt()*MU*hi.cosh()*(MU*(1-a.sin()*lo.cosh())).exp()
            return S + arb(2)**-60   # beyond t0+8, cosh>1490 : exponent < -590
        M = 2*tot(al-arb(D), fmpq(0))          # sup over the strip: smallest decay angle, a>=1/10
        e = 2*C*M*q/(2*PI) + 2*C*tot(al, H*N)*arb(H)/arb(H)/(2*PI)*2
        out.append(e.upper())
    return out
ERR = errors()
L2P = (2*PI).log()/2
def J(c, s, si):
    """log Gamma(z)-(z-1/2)log z+z-log(2 pi)/2 at z=s/c, for a number c>=0 (0 at c=0)."""
    w = c*si
    if abs(w).upper() <= arb(1)/6:      # remainder <= |B_8|/(56|z|^7) sec^8(arg/2), sec^2 <= 3.28
        v = w*w; e = (abs(w)**7*116/1680).upper()
        return w*(fmpq(1,12)+v*(-fmpq(1,360)+v*fmpq(1,1260)))+acb(arb(0,e),arb(0,e))
    z = s/c
    return z.lgamma()-(z-fmpq(1,2))*z.log()+z-L2P
def lg0(q, s):
    """log Gamma(1+z)+z-z log z at z=q s, q>0"""
    z = q*s
    return (1+z).lgamma()+z-z*z.log()
def up(z): return float(abs(z).upper())
DATA = [(up(s), up(si), [up(w) for w in ws]) for s, ws, rt, si in NODES]
from math import log, exp
def slope2(u):
    """bound for |psi'(1+z)-1/z|, |z|=u, |arg z|<=pi/2+0.4"""
    r = 1.5/u**3+.5/u**2
    return min(r, 1/u+2.9) if u < 1 else r
def primitive(Z):
    """bound for the integral over (0,Z) of |psi(1+z)-log z|"""
    if Z <= 1: return Z*(1-log(Z))+2.6*Z+1.05*Z*Z
    return 4.65+.42*(1-1/Z)+.5*log(Z)
J1, J2 = .42, 0.42      # |d/dc J(s/c)| <= J1/|s|,  |d2/dc2 J(s/c)| <= J2/|s|^2
def dJ(c, s):            # d/dc J(s/c)
    z = s/c
    return -z/c*(z.digamma()-z.log()+1/(2*z))
def coeffs(chart, a0, a1, b0, b1):
    """first order Taylor model on the box: centre, two linear coefficients, remainder"""
    ac, bc = (a0+a1)/2, (b0+b1)/2; ha, hb = (a1-a0)/2, (b1-b0)/2
    wa, wb = float(ha)*1.0000001, float(hb)*1.0000001
    a, b = arb(ac), arb(bc); u0,u1,v0,v1 = [float(t) for t in (a0,a1,b0,b1)]
    first = chart != 1 and b0 == 0
    if chart == 0:
        d = 2-a*b; x, cP, c1, q = a, a/d, a, b
        Pa, Pb, xa, xb, qa, qb = 2/d**2, a*a/d**2, arb(1), arb(0), arb(0), arb(1)
        m = 1/(2-u1*v1); dP = 2*m*m*wa+u1*u1*m*m*wb; ddP = 4*v1*m**3*wa*wa+8*u1*m**3*wa*wb+2*u1**3*m**3*wb*wb
        dx, ddx = wa, 0.; dq, ddq = wb, 0.; ql, qh = v0, v1
    elif chart == 1:
        d = 2-a; x = a*b; cP, c1, q = x/d, x, None
        Pa, Pb, xa, xb = 2*b/d**2, a/d, b, a
        m = 1/(2-u1); dP = 2*v1*m*m*wa+u1*m*wb; ddP = 4*v1*m**3*wa*wa+4*m*m*wa*wb
        dx, ddx = v1*wa+u1*wb, 2*wa*wb
    else:
        d = 2-b; x, cP, c1, q = a, a/d, a, b/a
        Pa, Pb, xa, xb, qa, qb = 1/d, a/d**2, arb(1), arb(0), -b/a**2, 1/a
        m = 1/(2-v1); dP = m*wa+u1*m*m*wb; ddP = 2*m*m*wa*wb+2*u1*m**3*wb*wb
        dx, ddx = wa, 0.; dq, ddq = v1/u0**2*wa+wb/u0, 2*v1/u0**3*wa*wa+2/u0**2*wa*wb; ql, qh = v0/u1, v1/u0
    C, Al, Be, Rh = [arb(0)]*5, [arb(0)]*5, [arb(0)]*5, [0.]*5
    ra = .5*(J1*(ddP+2*ddx)+2.2*ddx); rb = .5*(J2*(dP*dP+2*dx*dx)+2.4*dx*dx)
    if chart == 1: rb += .5*J2*wb*wb
    for (s, ws, rt, si), (rs, ri, rw) in zip(NODES, DATA):
        jP, j1, sx = dJ(cP, s), dJ(c1, s), -2/(s+x)
        L = J(cP, s, si)-2*J(c1, s, si)
        la = jP*Pa+(sx-2*j1)*xa; lb = jP*Pb+(sx-2*j1)*xb
        r = ra*ri+rb*ri*ri
        if q is None: g = (L+J(b, s, si)).exp(); lb += dJ(b, s)
        else:
            z = q*s; g = (L+lg0(q, s)).exp()/rt
            if first: r += primitive(qh*rs*1.000001)
            else:
                e = s*((1+z).digamma()-z.log()); la += e*qa; lb += e*qb
                u = ql*rs*.999999
                sl = .42/u**2+.5/u if u >= 1 else min(.42/u**2+.5/u, 2.6+2.1*u-log(u))
                r += .5*(rs*rs*slope2(u)*dq*dq+rs*sl*ddq)
        r *= 1.00001
        g = g/(s*(s+x)**2); ga = g*la*ha; gb = g*lb*hb
        l = (up(la)*wa+up(lb)*wb)*1.00001
        e = up(g)*(r*exp(l+r)+.5*l*l*exp(l) if l+r < 50 else 1e30)*1.00001
        for k in range(5):
            C[k] += (g*ws[k]).imag; Al[k] += (ga*ws[k]).imag; Be[k] += (gb*ws[k]).imag; Rh[k] += e*rw[k]
    return C, Al, Be, [Rh[k]*1.0001+float(ERR[k])*1.0001 for k in range(5)]
def F(a):
    return a[0]*(a[3]*a[3]+a[2]*a[4])+a[1]*(a[1]*a[4]+2*a[2]*a[3])+a[2]**3
def D3(a0,a1,a2,a3,a4):
    return a0*(a3*a3-a2*a4)+a1*(a1*a4-2*a2*a3)+a2**3
def lower(T):
    C, Al, Be, Rh = T
    a0,a1,a2,a3,a4 = C
    g = [a3*a3-a2*a4, 2*a1*a4-2*a2*a3, 3*a2*a2-a0*a4-2*a1*a3, 2*a0*a3-2*a1*a2, a1*a1-a0*a2]
    lin = abs(sum(g[k]*Al[k] for k in range(5)))+abs(sum(g[k]*Be[k] for k in range(5)))+sum(abs(g[k])*Rh[k] for k in range(5))
    c = [arb(abs(v).upper()) for v in C]; d = [arb((abs(Al[k])+abs(Be[k])+Rh[k]).upper()) for k in range(5)]
    b0,b1,b2,b3,b4 = c
    G = [b3*b3+b2*b4, 2*b1*b4+2*b2*b3, 3*b2*b2+b0*b4+2*b1*b3, 2*b0*b3+2*b1*b2, b1*b1+b0*b2]
    hi = F([c[k]+d[k] for k in range(5)])-F(c)-sum(G[k]*d[k] for k in range(5))
    return D3(*C)-lin-hi
def job(box):
    chart, a0, a1, b0, b1 = box
    st = [(a0,a1,b0,b1)]; n = 0; worst = None
    while st:
        a0,a1,b0,b1 = st.pop()
        n += 1
        if lower(coeffs(chart, a0, a1, b0, b1)) > 0: continue
        if a1-a0 < fmpq(1,40000): raise SystemExit(('FAIL',box,a0,b0))
        if (a1-a0) >= (b1-b0): m=(a0+a1)/2; st += [(a0,m,b0,b1),(m,a1,b0,b1)]
        else: m=(b0+b1)/2; st += [(a0,a1,b0,m),(a0,a1,m,b1)]
    return box, n
if __name__ == '__main__':
    print('quadrature errors', [e.str(3) for e in ERR])
    if len(sys.argv) > 1 and sys.argv[1] == 'test':
        for ch,a,b in [(0,(1,10),(1,10)),(0,(1,2),(1,2)),(1,(1,2),(1,2)),(2,(2,1),(1,2)),(2,(3,1),(1,10)),(0,(0,1),(0,1)),(1,(0,1),(0,1)),(2,(3,1),(19,20))]:
            a=fmpq(*a);b=fmpq(*b)
            for w in (fmpq(1,10**5), fmpq(1,1000), fmpq(1,200), fmpq(1,80)):
                t=time.time(); T=coeffs(ch,max(a-w,fmpq(0)),a+w,max(b-w,fmpq(0)),b+w); print(ch,a,b,w,D3(*T[0]).str(3),lower(T).str(3),['%.1e'%r for r in T[3]],round(time.time()-t,3),flush=True)
        sys.exit()
    k = 32; boxes = []
    for ch,(u,v) in ((0,(0,1)),(1,(0,1)),(2,(1,7))):
        ka = k*(v-u)
        boxes += [(ch, u+fmpq(i,k), u+fmpq(i+1,k), fmpq(j,k), fmpq(j+1,k)) for i in range(ka) for j in range(k)]
    t = time.time(); tot = {0:0,1:0,2:0}
    with Pool(4) as pool:
        for box, n in pool.imap_unordered(job, boxes): tot[box[0]] += n
    print('D3>0 certified; boxes evaluated per chart', tot, 'seconds', round(time.time()-t))
