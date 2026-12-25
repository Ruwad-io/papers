"""Numerical sanity checks (not part of the proof):
 (i) D_0(r) ~ sum v_k r^{2k} for small r ; (ii) D_0 = O(c^2) when b1=0, c->0 (region I) ;
 (iii) D_lambda(0) = 2 sinh(pi lambda)/pi."""
import mpmath as mp, flint
from alg import *
mp.mp.dps=40
names=['al1','al2','b1','b2','c','d1','d2']
ctx=mkctx(names); g=ctx.gens(); Z=ctx.from_dict({})
al1,al2,b1,b2,c,d1,d2=g
v,Hs,_=focal_ctx(ctx,(c*al1,c*al2),(b1,b2),(c,Z),(d1,d2),8,keepH=True)
def ev(p,pt):
    s=mp.mpf(0)
    for m,co in zip(p.monoms(),p.coeffs()):
        t=mp.mpf(int(co.p))/int(co.q)
        for i,e in enumerate(m): t*=pt[i]**int(e)
        s+=t
    return s
def hfun(pt,x,jmax=16):
    s=mp.mpf(0)
    for j,H in Hs.items():
        if j>jmax: continue
        for (l,mm),(hr,hi) in H.items():
            s+= (mp.mpc(ev(hr,pt),ev(hi,pt))*(1j)**l*(-1j)**mm).real*x**j
    return s
def D(pt,lam,r):
    al1,al2,b1,b2,c,d1,d2=pt
    A=c*mp.mpc(al1,al2); B=mp.mpc(b1,b2); C=c; Dd=mp.mpc(d1,d2)
    def f(th,u):
        e2=mp.expj(2*th); PS=A*e2+B+C/e2+Dd/e2**2
        return u*(lam+PS.real*u*u)/(1+PS.imag*u*u)
    xp=mp.odefun(f,0,r)(mp.pi/2)
    xm=mp.odefun(lambda th,u:-f(-th,u),0,r)(mp.pi/2)
    return (hfun(pt,xp)-hfun(pt,xm))/(mp.pi*r*r)
pt=[mp.mpf(x) for x in ('0.3','-0.4','0.2','0.5','0.7','-0.6','0.3')]
r=mp.mpf('0.05')
print('(i) D0 =',mp.nstr(D(pt,0,r),15),' sum v_k r^2k =',mp.nstr(sum(ev(v[k],pt)*r**(2*k) for k in range(1,8)),15))
for cc in ('0.01','0.005'):
    q=list(pt); q[2]=mp.mpf(0); q[4]=mp.mpf(cc)
    print('(ii) b1=0 c=',cc,' D0(r=0.1)=',mp.nstr(D(q,0,mp.mpf('0.1')),12))
lam=mp.mpf('0.001'); print('(iii)',mp.nstr(D(pt,lam,mp.mpf('1e-6')),12), mp.nstr(2*mp.sinh(mp.pi*lam)/mp.pi,12))
