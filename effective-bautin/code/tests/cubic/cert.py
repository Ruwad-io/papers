"""Rigorous certification (arb interval arithmetic + exact rationals) of all numerical
inequalities of RESULT.md, for regions I (n=3) and II (n=5).
Every inequality is checked with assert on arb intervals (True only if certain)."""
import json, sys
from fractions import Fraction as Fr
from flint import arb, ctx as fctx
fctx.prec=200
def A(x):
    if isinstance(x,Fr): return arb(x.numerator)/arb(x.denominator)
    return arb(x)
PI=arb.pi()
# ---------------- constants -----------------
R=Fr(2,25); Rp=R*Fr(23,20); m=20; s0=Fr(1,40)
Phi=Fr(4)                       # pointwise |P|,|S| <= |A|+|B|+|C|+|D| <= 4
sig=Fr(4651,1000)               # >= 1+sqrt5+sqrt2 (norm of P(theta), S(theta))
assert A(sig) > 1+arb(5).sqrt()+arb(2).sqrt()
NSTEP=300
out=[]
def say(*a):
    s=' '.join(str(x) for x in a); print(s); out.append(s)
def up(x): return x.mid()+x.rad()
say('R =',R,' Rp =',Rp,' m =',m,' s0 =',s0,' sigma =',sig,' Phi =',Phi)
# ---- a priori (a): Y*(rho) with (1-k pi)^(-1/2) <= Y*, k = sig rho^2/(1-sig rho^2 Y*^2)
def kfun(rho,Ys): return A(sig*rho**2)/(1-A(sig*rho**2*Ys**2))
YsR=Fr(1078,1000); YsRp=Fr(1110,1000)
for rho,Ys in ((R,YsR),(Rp,YsRp)):
    k=kfun(rho,Ys); assert 1-k*PI>0
    assert (1-k*PI).rsqrt() <= A(Ys), (rho,Ys)
    say('Y*(%s) = %s certified; k*pi = %s'%(rho,Ys,(k*PI).str(5)))
kR=kfun(R,YsR)
h=PI/2/NSTEP
grid=[h*(j+1) for j in range(NSTEP)]
X=[(1-2*kR*t).rsqrt()-1 for t in grid]          # increasing in theta
YY=[A(sig*R*R)*(1+x)**2 for x in X]
def avg_up(vals):  # upper bound of (2/pi) int_0^{pi/2} f  (f increasing; right Riemann sum)
    return sum(vals,arb(0))*h*2/PI
g=[(1+x)**3/(1-y)-1 for x,y in zip(X,YY)]
inner=[]; s=arb(0)
for v in g: s+=v*h; inner.append(s)
def eps(mm):
    vals=[(1+x)**mm/(1-y)-1-mm*x-y+mm*A(sig*R*R)*I+A(sig*R*R)*((1+x)**2-1) for x,y,I in zip(X,YY,inner)]
    return avg_up(vals)
def Kk(k):
    return avg_up([(1+x)**(2*k+2) for x in X])/(1-A(sig*R*R*YsR**2))
# ---- exact algebraic data
def loadT(reg):
    d=json.load(open('region%d_norms_K20.json'%reg)); T={}
    for k,v in d.items():
        T[int(k)]=[Fr(v[x]) for x in ('T1','T2','T3')] if reg==1 else [Fr(x) for x in v['T']]
    return T
# ---- lambda direction
L=Phi*s0**2
Al=Fr(109,100); y=Al*Rp
lhs=1+PI/2*A(Al)*(A(L)+A(sig*y*y))/(1-A(sig*y*y))
assert lhs<=A(Al); say('A_lambda =',Al,' certified; y = A_l Rp =',y, ' y*sqrt(Phi) =',float(y*2))
assert y*y*Phi<1
def lam_part(reg):
    d=json.load(open('hnorms_reg%d.json'%reg)); M={int(k):Fr(v) for k,v in d['M'].items()}
    gam=(A(L)+3*A(sig*y*y)+A(L*sig*y*y)+A(sig*sig*y**4))/(1-A(sig*y*y))**2
    assert PI*gam/4<1
    V=A(Al)/((1-A(sig*y*y))*(1-PI*gam/4))
    eta=sum((A(Fr(j,2)*M[j]*y**(j-2)) for j in range(4,2*m+1,2)),arb(0))
    assert eta<1
    e0=A(Al)*V*(1+eta)-1
    return e0,eta,M,d
# ---- localisation
def omega(yy): return (A(L)+A(Phi*yy*yy))/(1-A(Phi*yy*yy))
y1=Fr(255,10000)
assert A(Phi*y1*y1)<1 and A(s0)*(PI*omega(y1)).exp()<=A(y1)
y0=A(s0)*(PI/2*omega(y1)).exp()
p=(y0/A(R))**2
say('localisation: y1 =',y1,' y0 <=',up(y0),' p = (y0/R)^2 <=',up(p))
assert y0<A(R)
# ---------------- per region -----------------
def region(reg):
    T=loadT(reg); n=3 if reg==1 else 5
    alpha=[Fr(2),Fr(2),Fr(3,4)] if reg==1 else [Fr(2),Fr(2),Fr(1,4),Fr(1),Fr(1,3)]
    for i in range(n):  # check alpha_i and triangularity
        assert abs(T[i+1][i])==alpha[i]
        for k in range(1,i+1): assert T[k][i]==0
    e0,eta,M,d=lam_part(reg)
    MQ=Fr(d['MQ'][str(2*m)])
    Qs=A(MQ*Rp**(2*m)*YsRp**(2*m+2))/(1-A(sig*Rp*Rp*YsRp**2))
    def ci(i,k):
        if reg==1: return A([Fr(1),Fr(1),Fr(3,4)][i])
        cQ=A(Fr(9,4))*A(Fr(13,9))**(arb(k)/2)
        return [arb(1),arb(1),A(Fr(1,4))+A(Fr(35,9))*cQ,A(Fr(3,2)),A(Fr(3,2))*cQ][i]
    KK={k:Kk(k) for k in range(1,m)}
    e=[]
    for i in range(n):
        ii=i+1
        eW=A((2*ii+2)*Fr(3,4)*R*R+R*R)+eps(2*ii+2)
        sm=sum((A(T[k][i]*R**(2*(k-ii)))*KK[k] for k in range(ii+1,m)),arb(0))/A(alpha[i])
        # remainder: sum_{k>=m} c_i(k) Q* (R/Rp)^{2k} ; tail beyond KMAX bounded geometrically
        KMAX=400; q2=A((R/Rp)**2)
        rem=sum((ci(i,k)*Qs*q2**k for k in range(m,KMAX)),arb(0))
        ratio=q2*A(Fr(13,9)).sqrt()   # c_i(k+1)/c_i(k) <= sqrt(13/9)
        assert ratio<1
        rem+=ci(i,KMAX)*Qs*q2**KMAX/(1-ratio)
        rem=rem/(A(alpha[i])*A(R)**(2*ii))
        ei=eW+sm+rem; e.append(ei)
        say('  region %d  e_%d <= %.6f   (W-part %.5f, sum %.3e, remainder %.3e)'%(reg,ii,float(up(ei)),float(up(eW)),float(up(sm)),float(up(rem))))
    estar=max(up(x) for x in e[:n-1])   # an upper bound for max(e_1..e_{n-1})
    estar=arb(estar)
    assert estar<1
    delta=(1+p)**n-1
    kap=(e0-estar)*p**n
    kap=kap if kap>0 else arb(0)
    F=(estar*delta+e[n-1]+kap)/(1-delta-kap)
    say('  region %d: e0 <= %.4f, eta <= %.4f, e* <= %.5f, delta_%d <= %.5f, kappa <= %.2e'%(reg,float(up(e0)),float(up(eta)),float(up(estar)),n,float(up(delta)),float(up(kap))))
    assert 1-delta-kap>0
    say('  region %d: F = %s  < 1 : %s'%(reg,F.str(6),F<1))
    assert F<1
    return F
F1=region(1); F2=region(2)
say('ALL INEQUALITIES CERTIFIED')
open('cert_output.txt','w').write('\n'.join(out)+'\n')
