"""Certificate B.  S(x) = inverse Laplace transform of s^2 (s+1/P)^2 phi^(s) is >0 for x>=X, 0<Q<1, P=2-Q.
S^(s) = Gamma(Ps)Gamma(Qs+1) s^2 (s+1/P)^2/Gamma(s+2)^2 e^{C s}, C=-P log P-Q log Q (positive constant dropped).
S = main (nearest poles) + remainder (wedge with vertex -c); every bound for the remainder scales at least like e^{-c(x-X)}."""
import sys
from flint import acb, arb, ctx, fmpq
ctx.prec = 64
X = int(sys.argv[3]) if len(sys.argv) > 3 else 3
PI = arb.pi(); U = acb((2*PI/3).cos(), (2*PI/3).sin())
H, RM = fmpq(1, 48), 40
def ball(a, b): return arb(arb((a+b)/2).mid(), (arb((b-a)/2)+arb(2)**-60).upper())
def C(Q, Q0):          # near Q=0 the function -Q log Q is monotone
    P = 2-Q
    if Q.contains(0): m = arb(Q0); m = -m*m.log(); e = arb((m/2).mid(), (m/2).upper())
    else: e = -Q*Q.log()
    return -P*P.log()+e
def gam(z):                  # shifted so that the argument has positive real part
    return (z+5).gamma()/(z*(z+1)*(z+2)*(z+3)*(z+4))
def lga(z, sign):            # upper (sign=1) or lower (sign=-1) bound of log|Gamma(z)|, Im z>0
    if z.real > 0: v = z.lgamma().real
    else:                    # reflection, sinh(pi y)<=|sin(pi z)|<=cosh(pi y)
        y = PI*z.imag
        v = PI.log()-(1-z).lgamma().real-(arb(y.lower()).sinh() if sign > 0 else arb(y.upper()).cosh()).log()
    return arb(v.upper() if sign > 0 else v.lower())
def Sabs(Q, Q1, s):          # upper bound of |S^(s)|
    P = 2-Q
    if s.imag > 1 and (Q*s).imag+arb(0) > 0:
        zq = Q*s+1
        lq = lga(zq, 1) if zq.imag > arb(1)/2 or zq.real > 0 else abs(gam(zq)).log()
        return (lga(P*s, 1)+lq-2*lga(s+2, -1)+(C(Q, Q1)*s).real).exp()*abs(s*(s+1/P))**2
    return abs(Shat(Q, Q1, s))
def Shat(Q, Q1, s):
    P = 2-Q
    return gam(P*s)*gam(Q*s+1)*(s*(s+1/P)*(s+2).rgamma())**2*(C(Q, Q1)*s).exp()
def psi(z):
    if z.real < -3: return (1-z).digamma()-PI*z.cos_pi()/z.sin_pi()
    return (z+5).digamma()-1/z-1/(z+1)-1/(z+2)-1/(z+3)-1/(z+4)
def dSabs(Q, s):             # upper bound of |d/dw sqrt(P/Q) S^|, P=1+w, Q=1-w
    P = 2-Q
    v = abs((1/P+1/Q)/2+s*(Q.log()-P.log())+s*(psi(P*s)-psi(Q*s+1))-2/(P*P*(s+1/P)))
    return (P/Q).sqrt()*Sabs(Q, None, s)*v
def remainder(f, c):
    """(1/pi) int_0^RM |f(-c+rU)| e^{X Re s} dr ; the part r>RM is < 1e-15 (see the text)"""
    t = arb(0)
    for i in range(RM*48):
        s = -c+ball(H*i, H*(i+1))*U
        t += arb((f(s)*(X*s.real).exp()).upper())
    return t*arb(H)/PI+arb(10)**-15
def region1(q0, q1):
    Q = ball(q0, q1); P = 2-Q; pm = 2-(q0+q1)/2; c = fmpq(12,5)/pm if q1 <= fmpq(1,2) else fmpq(8,5)
    s = -2/P
    main = 2/P**5*(1-2*Q/P).gamma()*(2-2/P).rgamma()**2*((X+C(Q, q1))*s).exp()
    return main, remainder(lambda s: Sabs(Q, q1, s), arb(c))
def region2(q0, q1):
    Q = ball(q0, q1); P = 2-Q; qm = (q0+q1)/2; pm = 2-qm
    c = (max(1/qm, 2/pm)+min(3/pm, 2/qm))/2
    # S^ = g/((s+2/P)(s+1/Q)), g = Gamma(Ps+3)Gamma(Qs+2) s (s+1/P)/(P^2 Q Gamma(s+2)^2) e^{Cs}
    # main = divided difference of G=g e^{Xs} = G'(xi), xi between the two poles
    xi = (-2/P).union(-1/Q)
    G = lambda s: (P*s+3).gamma()*(Q*s+2).gamma()*s*(s+1/P)*(s+2).rgamma()**2/(P**3*Q)*((X-P*P.log()-Q*Q.log())*s).exp()
    if abs(float(1/qm-2/pm)) > .25:
        return (G(-2/P)-G(-1/Q))/(1/Q-2/P), remainder(lambda s: Sabs(Q, None, s), arb(c))
    n = 12; lo = xi.lower(); hi = xi.upper(); m = None
    for i in range(n):
        t = arb(((lo+(hi-lo)*(2*i+1)/(2*n))).mid(), ((hi-lo)/(2*n)).upper()+arb(2)**-50)
        d = G(t)*(P*(P*t+3).digamma()+Q*(Q*t+2).digamma()+1/t+1/(t+1/P)-2*(t+2).digamma()+X-P*P.log()-Q*Q.log())
        v = d.lower(); m = v if m is None or v < m else m
    return arb(m), remainder(lambda s: Sabs(Q, None, s), arb(c))
def region3(q0, q1):
    Q = ball(q0, q1); P = 2-Q; s = -1/Q
    main = 2*(2-P/Q).gamma()/(P**3*Q**3)*(2-1/Q).rgamma()**2*(P/Q).sqrt()*((X+C(Q, None))*s).exp()   # S/w
    # S^/w is replaced by a mean value over w' in [0,w]: cover [q0,1] by balls and take the largest bound
    return main, None
def run(name, f, a, b, n):
    worst = 0; count = 0; st = [(a+(b-a)*i/n, a+(b-a)*(i+1)/n, 0) for i in range(n)]
    while st:
        q0, q1, dep = st.pop(); m, r = f(q0, q1); count += 1
        if m > r: worst = max(worst, float((r/m).upper())); continue
        if dep == 4: raise SystemExit('FAIL %s %s %s' % (name, q0, q1))
        st += [(q0, (q0+q1)/2, dep+1), ((q0+q1)/2, q1, dep+1)]
    print(name, ': S>0 for x>=', X, '; boxes', count, '; largest remainder/main', round(worst, 3), flush=True)
if __name__ == '__main__':
    F = fmpq
    w = sys.argv[1]
    if w == '1': run('Q in [0,14/25]', region1, F(0), F(14,25), int(sys.argv[2]))
    if w == '2': run('Q in [14/25,17/20]', region2, F(14,25), F(17,20), int(sys.argv[2]))
    if w == '3':
        n = int(sys.argv[2]); a = F(17,20); c = arb(F(3,2)); M = None; mn = None
        for i in range(n):
            q0, q1 = a+(1-a)*i/n, a+(1-a)*(i+1)/n
            Q = ball(q0, q1); r = remainder(lambda s: dSabs(Q, s), c); m = region3(q0, q1)[0].lower()
            M = r.upper() if M is None or r.upper() > M else M; mn = m if mn is None or m < mn else mn
        print('Q in [17/20,1): main/w >=', mn.str(4), ' remainder/w <=', M.str(4), bool(mn > M))
