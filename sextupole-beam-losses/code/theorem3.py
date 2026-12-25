# Theorem 3: lower bound of the loss |x|>a with the sextupole, compared with the loss of the linear map (bounded by an exact series).
# usage: NO_COLLIMATOR=1 python3 theorem3.py c1 sigma Y a T p n1 n2 ... [-v]   (c1, Y in units of I; T, p: contact lemma, contact.cpp)
# K={I1<c1, I2<Y}, x=I1/c1, y=I2/c1. f_k=sum_j y^j phi_{k,j}(x) satisfies (c1 L)f=lam_k f up to a residual, f_k(1,y)=1.
# W_j=Re sum b_k e^{lam_k s2 j/c1}(f_k+s2 chi_k), j=number of remaining turns.
# All errors are bounded relatively to H(x)e^{lam_0 s2 j/c1}, H(x)=I0(sqrt(2 lam_0 x))/I0(sqrt(2 lam_0)), by comparing Bernstein coefficients.
from common import *
import common,os
from flint import acb
from math import perm
ctx.prec=560
Yv=arb(sys.argv[3]);a=arb(sys.argv[4]);T=int(sys.argv[5]);pc=arb(sys.argv[6]);NN=[int(float(x)) for x in sys.argv[7:] if x!='-v'];VB='-v' in sys.argv
en=lambda k,d:type(d)(os.environ.get(k,d));KK=en('KK',64);DEG=en('DEG',210);NB=en('NB',500);LS=en('LS',1.15);J=en('J',4);IT=en('IT',3)
INV=fingerprint('inv.txt');assert M['INV'][0]==INV,'maj.txt does not come from this inv.txt'
gr_=open('grad.txt').read().split();assert gr_[5]==INV,'grad.txt does not come from this inv.txt';gr_=[arb(x) for x in gr_[:5]] # gradient_bound.cpp: |grad I_i|^2<=kap_i (I_i+eps) on the enlarged K
ep=gr_[2]/c;K1=gr_[0]*c;common.KS=2*max(gr_[0],gr_[1],key=F)*c # (|grad I1|+|grad I2|)^2<=KS (x+y+2ep)
xm=1+(12*sg*arb('1.01')*(gr_[0]*(c*arb('1.01')+gr_[2])).sqrt()+de[0])/c # one jump (|xi|<=12) from K keeps x<=xm, y<=ym
ym=(Yv+12*sg*arb('1.01')*(gr_[1]*(Yv*arb('1.01')+gr_[2])).sqrt()+de[1])/c;xm=up(xm);ym=up(ym);assert xm<arb('1.01') and ym*c<Yv*arb('1.01')
assert gr_[3]>=c*xm and gr_[4]>=c*ym and c*(xm+ym)<=arb(M['SPH'][0])
assert ym*c<=arb(M['PETIT'][0]);e0=up(arb(M['PETIT'][1])/c) # I1>=-e0*c as soon as I2<=PETIT
def contact(fn='contact.txt'):
    """contact lemma: reads the output of contact.cpp; all packets present, no failure, failure probability <=pc, same parameters, one-jump shell contained in the shell of the lemma"""
    L=open(fn).read().split('\n');P=[dict(x.split('=') for x in l.split()[1:]) for l in L if l.startswith('PARAM')];Q=[l for l in L if l.startswith('packet')]
    num=sorted(int(l.split()[1].split('/')[0]) for l in Q);nb=int(Q[0].split()[1].split('/')[1].rstrip(':'));assert num==list(range(nb)) and len(P)==nb and all('/%d:'%nb in l for l in Q),'missing packets'
    assert all(p==P[0] for p in P);p=P[0];g=lambda k:arb(p[k])
    for l in Q: assert ' FAILURES 0 ' in l and l.split('p <= ')[1].split()[1]=='OK' and arb(l.split('p <= ')[1].split()[0])*arb('1.001')<=pc,'contact lemma refused: '+l
    assert p['inv']==INV,'contact.txt does not come from this inv.txt'
    assert p['nu1']=='0.31' and p['nu2']=='0.32' and g('sigma').overlaps(sg) and g('a').overlaps(a) and g('R').overlaps(arb('0.0669')) and abs(R-g('R'))<arb('1e-15') and int(p['T'])==T,'different parameters'
    ca=g('c1')*a*a;assert abs(ca-c)<arb('1e-15') and abs(g('Y')*a*a-Yv)<arb('1e-15'),'different levels'
    assert c*xm<=ca*(1+g('d')) and ym*c<=g('Y')*a*a*(1+g('d')) and c>=ca*(1-arb('1e-12')),'shell too thick'
    return max(float(l.split('p <= ')[1].split()[0]) for l in Q)
smax=xm+ym+2*ep
P1=[pol('POLY1')(arb_poly([0,1/R]))]
for _ in range(4): P1.append(P1[-1].derivative())
g1m=(K1*(xm+ep)).sqrt();h2_,h3_,h4_=[P1[k](R) for k in(2,3,4)];A1=al((('A11',1),));Bb=al((('B1',1),))
# operator c1*L in reduced variables: (coefficient, powers of x,y, derivatives in x,y); tiny terms go to PET
OP=[];PET={}
for nm,(da,db),w in(('a11',(2,0),H),('a12',(1,1),arb(1)),('a22',(0,2),H),('b1',(1,0),H),('b2',(0,1),H)):
    for (i,j),v in AB[nm].items():
        q=v*w*c**(i+j-(da+db)+1);m=abs(q)*xm**i*ym**j
        if m<arb(en('SEUIL','1e-7')): PET[(da,db)]=PET.get((da,db),arb(0))+up(m)
        else: OP.append((q,i,j,da,db))
def apply_L(f):
    """c1 L f; f: list (in j) of lists (in i)"""
    n=len(f)+8;r=[[acb(0)]*(DEG+12) for _ in range(n)]
    for q,i,j,da,db in OP:
        for m in range(db,len(f)):
            w=q*perm(m,db);t=r[m-db+j];g=f[m]
            for l in range(da,len(g)): t[l-da+i]+=w*perm(l,da)*g[l]
    while len(r)>1 and all(z==0 for z in r[-1]): r.pop()
    return r
def dv(p,k=1):
    for _ in range(k): p=[p[i]*i for i in range(1,len(p))]
    return p
def val(p,x):
    s=acb(0)
    for z in reversed(p): s=s*x+z
    return s
mid=lambda z:acb(z.real.mid(),z.imag.mid())
def solve_phi(Rj,lam,g,g1,p0=0):
    """phi: (2x d^2+2d-lam)phi=Rj, phi(1)=0"""
    p=[acb(0)]
    for m in range(DEG): p.append((Rj[m]+lam*p[m] if m<len(Rj) else lam*p[m])/(2*(m+1)**2))
    s=sum(p,acb(0))/g1;return [mid(u-s*v) for u,v in zip(p,g)]
def functions_for(lam):
    t=[acb(1)]
    for m in range(1,DEG+1): t.append(t[-1]*lam/2/(m*m))
    s=sum(t,acb(0));g=[mid(x/s) for x in t];g1=sum(g,acb(0));f=[g]
    for it in range(IT+1):
        r=apply_L(f)
        for j,p in enumerate(f):
            for i,z in enumerate(p): r[j][i]-=lam*z
        if it==IT: return f,r
        nx=None
        for j in range(min(J,len(r)-1),-1,-1):
            RR=[-z for z in r[j][:DEG+1]]
            if nx is not None: RR=[u-2*(j+1)**2*v for u,v in zip(RR,nx)]
            nx=solve_phi(RR,lam,g,g1)
            while len(f)<=j: f.append([acb(0)]*(DEG+1))
            f[j]=[mid(u+v) for u,v in zip(f[j],nx)]
class Bern:
    """Bernstein coefficients of degree n on [x0,x1]"""
    def __init__(s,x0,x1,d,n):
        s.d=d;s.n=n;L=x1-x0;S=arb_mat([[arb(comb(i,k))*x0**(i-k) if i>=k else arb(0) for i in range(d)] for k in range(d)]);W=[]
        for i in range(n+1):
            r=[arb(1)]
            for k in range(1,d): r.append(r[-1]*(i-k+1)/(n-k+1)*L if i>=k else arb(0))
            W.append(r)
        s.M=arb_mat(W)*S
    def coef(s,ps): return s.M*arb_mat([[p[i] if i<len(p) else arb(0) for p in ps] for i in range(s.d)])
def ratios(ps):
    """sup of the ratios |coef|/h for complex polynomials"""
    C=_B.coef([[z.real for z in p] for p in ps]+[[z.imag for z in p] for p in ps]);n=len(ps);o=[]
    for k in range(n):
        q=arb(0)
        for i in range(NB+1):
            v=up((abs(C[i,k])+abs(C[i,k+n]))/_h[i]);q=v if v>q else q
        o.append(q)
    return o,C
X1=lambda p:[(p[i-1] if i else acb(0))+(ep*p[i] if i<len(p) else acb(0)) for i in range(len(p)+1)] # (x+ep)p
def derived(p):
    """the eight polynomials in x whose ratios to H enter error_I"""
    d=[dv(p,m) for m in range(5)];return d+[X1(d[3]),X1(d[4]),X1(X1(d[4]))]
def dab_(rat,a_,b_,j0=0): return sum((perm(j,b_)*ym**(j-b_)*rat[j][a_] for j in range(max(b_,j0),len(rat))),arb(0))
def error_I(rat,m=0):
    """error per turn (relative to H) due to delta, to the residuals of the correctors, to D^4 and to D^2 chi, and corrector chi; rat[j][q]: ratio of the q-th polynomial of derived(coefficient of y^j).
    Increasing in rat and linear in f: it can be applied to each f_k, or directly to the combination W."""
    dab=lambda a_,b_:dab_(rat,a_,b_)
    # derivatives in x only: gradient of I1 only; derivatives involving y (b>=1): general formula assemble
    W3,W41,W42=[dab(q,0) for q in(5,6,7)];U=[dab(q,0)/c**q for q in range(5)];d=de[0];W3,W41,W42=W3*K1/c**3,W41*K1/c**4,W42*K1**2/c**4
    Dchi=(W41+U[3]*h2_)*A1[0]+2*U[3]*g1m*A1[1]+U[2]*A1[2]+(W3+U[2]*h2_)*Bb[0]+2*U[2]*g1m*Bb[1]+U[1]*Bb[2];chi=U[2]*A1[0]+U[1]*Bb[0]
    D4=W42+6*W3*h2_+U[2]*(3*h2_**2+4*g1m*h3_)+U[1]*h4_;dA=arb(M['DA11'][0]);dB=arb(M['DB1'][0])
    V=[arb(0)]+[max((dab(k,m_-k) for k in range(m_)),key=F)/c**m_ for m_ in range(1,5)];e1,eo,ch2=assemble(V,[arb(0),dab(0,1)/c],arb(0),m,1,W=(V[3]*smax,V[4]*smax,V[4]*smax**2))
    return [d*U[1],s2*(U[2]*dA+U[1]*dB),s2*s2*D4,2*s2*s2*Dchi,e1+eo],chi,ch2,U
def une(lam):
    """all that is needed about f_k: error per turn, corrector, ratios, coefficients"""
    f,r=functions_for(lam);n=len(f);ps=[]
    for p in f: ps+=derived(p)
    ps+=r
    o,C=ratios(ps);rat=[o[8*j:8*j+8] for j in range(n)];res=sum((ym**j*q for j,q in enumerate(o[8*n:])),arb(0));dab=lambda a_,b_,j0=0:dab_(rat,a_,b_,j0)
    for (da,db),q in PET.items(): res+=q*dab(da,db)
    m=abs(lam)/c;t,chi,ch2,U=error_I(rat);tm=error_I(rat,m)[0];d=de[0]
    # errors bounded function by function: residual of the equation, terms in delta^2 and delta sigma^2, terms in lam^2 sigma^4 and lam sigma^2 delta
    t2=[s2*res/c,d*d*U[2]+s2*(m*d*U[1]+d*(U[3]*A1[0]+U[2]*Bb[0])),s2*s2*m*(m*U[0]/2+chi)*(m*s2).exp()+arb(10)**-26*sum((sg**k*U[k]*(1+i1)**k*(1+i2+i3+i4) for k in range(5)),arb(0))*(1+m*s2),abs(tm[4]-t[4])]
    N=len(ps);fl=[[complex(float((C[i,8*j]/_h[i]).mid()),float((C[i,8*j+N]/_h[i]).mid())) for i in range(NB+1)] for j in range(n)]
    S=lambda x:up(x).str(50)
    yb=sum((ym**j*abs(sum(f[j],acb(0))) for j in range(1,n)),arb(0))+abs(val(f[0],arb(1))-1) # f(1,y)-1: rounding only
    bd=[val(p,xm) for p in f];st=lambda z:(z.real.mid().str(80,radius=False),z.imag.mid().str(80,radius=False))
    return dict(e=S(sum(t+t2,arb(0))),e2=S(sum(t2,arb(0))),chi=S(s2*(chi+ch2)),res=S(res),rat0=S(dab(0,0)),zeta=S(dab(0,0,1)),r2=S(dab(2,0)),r1=S(rat[0][1]),yb=S(yb),rat=[[S(q) for q in z] for z in rat],det=[F(q) for q in t+t2],fl=fl,bord=[st(z) for z in bd],br=S(sum((ym**j*(z.real.rad()+z.imag.rad()) for j,z in enumerate(bd)),arb('1e-70'))),
        f=[[(z.real.str(150,radius=False),z.imag.str(150,radius=False)) for z in p] for p in f])
def disc(t):
    """P(planar Brownian motion from 0 leaves the unit disc before t) = 1-2 sum e^{-j^2 t/2}/(j J1(j)), j zeros of J0"""
    s=arb(1)
    for k in range(1,400):
        j=zero(k);q=2*(-j*j*t/2).exp()/(j*j.bessel_j(arb(1)));s-=q
        if k>3 and abs(q)<arb('1e-40'): return s+arb(0,1e-38)
def zero(k):
    from scipy.special import jn_zeros
    j=arb(float(jn_zeros(0,k)[-1]))
    for _ in range(12): j=(j+j.bessel_j(arb(0))/j.bessel_j(arb(1))).mid()
    r=arb('1e-60');assert (j-r).bessel_j(arb(0))*(j+r).bessel_j(arb(0))<0;return arb(j,r)
def h2D(l0,f0,ze,n1,loc,res0):
    """upper bound of E[H(x)e^{..}; exit through I2>=Y], by f=f_0(x,y)B(y), B(Y)=1, f_0>=(1-ze)H.
    c1 L(f_0 B)=B c1 L f_0+f_0 (alpha22 B''+beta2 B')+(alpha12 d_x f_0+2 alpha22 d_y f_0)B' ; only an upper bound matters."""
    t=float(s2*n1/c);J0=len(f0);M_=J0-1;w=lambda p:[(p[i-1] if i else arb(0))+(ep*p[i] if i<len(p) else arb(0)) for i in range(len(p)+1)]
    def tens(P):
        """tensor Bernstein coefficients (degree M_ in y) of sum y^j P_j(x)"""
        C=_B.coef(P);return [[sum((arb(comb(q,j))/comb(M_,j)*ym**j*C[i,j] for j in range(len(P)) if j<=q),arb(0)) for q in range(M_+1)] for i in range(NB+1)]
    T0=tens(f0);TX=tens([dv(p) for p in f0]);TY=tens([[j*z for z in f0[j]] for j in range(1,J0)]);assert all(z>0 for r in T0 for z in r) and all(z>=0 for r in TX for z in r),'signs of f_0'
    sup_=lambda A:max((up(x/y) for r,q in zip(A,T0) for x,y in zip(r,q)),key=F)
    fx,fy=sup_(TX),max(sup_(TY),arb(0),key=F);fm=max(sup_([[-z for z in r] for r in TY]),arb(0),key=F);fxw=sup_(tens([w(dv(p)) for p in f0]))
    C=_B.coef([q for p in f0 for a_ in range(5) for q in(dv(p,a_),w(dv(p,a_)),w(w(dv(p,a_))))]);rt=[max((up(abs(C[i,k])/_h[i]) for i in range(NB+1)),key=F) for k in range(15*J0)]
    DF=lambda a_,b_,v:sum((perm(j,b_)*ym**(j-b_)*rt[15*j+3*a_+v] for j in range(b_,J0)),arb(0))
    # terms: (coefficient, remaining powers of y, type); a negative coefficient only costs the region x<0 (|x|<=e0, i odd), since d_x f_0, B', B''>=0
    best=None
    for fa in(.65,.75,.85,.95,1.05):
        l2=arb(round(fa*float(ym)/(t*t)/2,3));b=[arb(1)]
        for m in range(1,161): b.append(b[-1]*l2/2/(m*m))
        BY=Bern(arb(0),ym,163,300);q=[b]
        for _ in range(4): q.append(dv(q[-1]))
        C=BY.coef([s for p in q for s in(p,w(p),w(w(p)))]+[[arb(0)]*160+[l2*b[160]]]);rb=lambda m:max((up(abs(C[i,m])/C[i,0]) for i in range(301)),key=F);BS=[[rb(3*a_+v) for v in range(3)] for a_ in range(5)];assert all(C[i,3*k]>=0 for i in range(301) for k in(1,2))
        g=rb(15)+res0/(1-ze)
        for k,qq in PET.items():
            if k[1]: g+=qq*(BS[k[1]][0]+(fx*BS[1][0] if k==(1,1) else 0)+(2*max(fy,fm,key=F)*BS[1][0] if k==(0,2) else 0))
        for qq,i,j,da,db in OP:
            if db==0: continue
            m=qq*xm**i*ym**max(j-1,0) if qq>0 else (-qq*e0**i if i%2 else arb(0))*ym**max(j-1,0);jj=min(j,1)
            if (da,db)!=(1,1) and (i,j,da,db) not in((0,1,0,2),(0,0,0,1)): g+=m*BS[db][jj]
            if (da,db)==(1,1): g+=(qq*xm**(i-1)*ym**max(j-1,0)*fxw if qq>0 and i else m*fx)*BS[1][jj]
            if (da,db)==(0,2):
                u_,v_=(fy,fm) if qq>0 else (fm,fy)
                g+=2*abs(qq)*ym**max(j-1,0)*(xm**i*u_+(e0**i*v_ if i%2 else arb(0)))*BS[1][jj]
        DP=lambda A,B0,v1,v2:sum((comb(B0,b_)*DF(A,b_,v1)*BS[B0-b_][v2] for b_ in range(B0+1)),arb(0))
        U=[max((DP(k,m-k,0,0) for k in range(m+1)),key=F)/c**m for m in range(5)]
        W=(max((DP(k,3-k,1,0)+DP(k,3-k,0,1) for k in range(4)),key=F)/c**3,max((DP(k,4-k,1,0)+DP(k,4-k,0,1) for k in range(5)),key=F)/c**4,max((DP(k,4-k,2,0)+2*DP(k,4-k,1,1)+DP(k,4-k,0,2) for k in range(5)),key=F)/c**4)
        hh=(loc+BS[1][0]*(ym-Yv/c)).exp();e1,eo,chi=assemble(U,[DP(1,0,0,0)/c,DP(0,1,0,0)/c],arb(0),(l0+l2)/c,hh,W=W);x2=(s2*chi+ze)
        BYv=sum((v*(Yv/c)**i for i,v in enumerate(b)),arb(0));q2=((l0+l2)*s2/c).exp()+(e1+eo)/(1-x2)+hh*s2*g/c/(1-x2);v=up(f0[0][0]/BYv*(q2.log()*n1).exp()/(1-x2))
        if en('DBG',0): print('MY',fa,'%.2e'%F(v),'exponents: rest %.3f, errors %.3f'%(F(g*s2/c*n1),F((e1+eo)*n1)),'fy %.3g fm %.3g fx %.0f fxw %.3g ze %.2g'%(F(fy),F(fm),F(fx),F(fxw),F(ze)))
        if best is None or v<best[0]: best=(v,fa,F(g*s2/c*n1),F((e1+eo)*n1))
    return best
def run(n):
    global _B,_h,_dat,_comb
    n1=n-T;tau=s2*n1/c;t=float(tau);ls=(1/t)**2/2*LS;dl=2*np.pi/(1.2*t)
    # Laplace contour: KU regular steps on the vertical, then geometric steps (ratio QG) leaning to the left; Re lam_k<=lam_0
    KU=en('KU',12);im=[dl*min(k,KU)*(en('QG',1.2)**max(k-KU,0)) for k in range(KK+1)];lams=[acb(arb(str(round(ls-en('PENTE',.35)*max(y-im[min(KU,KK)],0.),3))),arb(str(round(y,3)))) for y in im];l0=lams[0].real;lf=np.array([complex(float(l.real),float(l.imag)) for l in lams])
    _B=Bern(-e0,xm,DEG+14,NB);Hr=[arb(1)]
    for m in range(1,DEG+1): Hr.append(Hr[-1]*l0/2/(m*m))
    s=sum(Hr,arb(0));Hr=[(x/s).mid() for x in Hr];hm=_B.coef([Hr]);_h=[arb(hm[i,0].lower()) for i in range(NB+1)];assert all(x>0 for x in _h)
    with Pool(4) as p: Z=p.map(une_k,[(str(l.real.mid().str(40,radius=False)),str(l.imag.mid().str(40,radius=False))) for l in lams],chunksize=1)
    lams=[acb(arb(l.real.mid().str(40,radius=False)),arb(l.imag.mid().str(40,radius=False))) for l in lams];l0=lams[0].real
    A_=lambda k,q:arb(Z[k][q]);R_=range(KK+1)
    # local factor of H on one jump: |d ln H|<=int |grad I1|H'/H, sqrt(s)<=(s+s0)/(2 sqrt s0) with s=x+ep
    C=_B.coef([dv(Hr),[(q if q is not None else arb(0)) for q in [ep*dv(Hr)[0]]+[dv(Hr)[i-1]+ep*dv(Hr)[i] if i<DEG else dv(Hr)[i-1] for i in range(1,DEG+1)]]]);g0,g1_=[max((up(abs(C[i,m])/_h[i]) for i in range(NB+1)),key=F) for m in(0,1)]
    s0=arb('.1');loc=(g1_+s0*g0)/(2*s0.sqrt())*12*sg*arb('1.02')*(gr_[0]/c).sqrt()+g0*de[0]/c;hh=loc.exp()
    # f_0 (real) is an approximate supermartingale and f_0>=(1-zeta)H
    f0=Z[0]['f'];C=_B.coef([[arb(x[0]) for x in p] for p in f0]);m=len(f0)-1;ze=arb(0)
    for q in range(m+1):
        for i in range(NB+1):
            u=up(1-sum((arb(comb(q,j))/comb(m,j)*ym**j*C[i,j] for j in range(m+1)),arb(0))/hm[i,0]);ze=u if u>ze else ze
    ze=ze+A_(0,'chi');assert ze<H
    qH=(l0*s2/c).exp()+A_(0,'e')*hh/(1-ze);MH=up(arb(Z[0]['f'][0][0][0])*(qH.log()*n1).exp()/(1-ze)) # >= E[H e^{l0 s2 j/c}] at every stopping time
    best=h2D(l0,[[arb(x[0]) for x in p] for p in f0],ze,n1,loc,A_(0,'res'));MY=best[0]
    if VB: print('MH %.3e (zeta %.3f, q^n %.3f) MY/MH %.3f'%(F(MH),F(ze),F((A_(0,'e')*hh/(1-ze)*n1).exp()),F(MY/MH)),best[1:]);print('   lam, cumulated: delta, corrector residuals, D4, chi, y part | residual of L, div, mu2, y part in lam');[print('   %5.0f%+6.0fi'%(lf[k].real,lf[k].imag),' '.join('%.1e'%(x*n1) for x in Z[k]['det']),'total %.1e zeta %.1e'%(F(A_(k,'e')*n1),F(A_(k,'zeta')))) for k in(0,1,2,4,8,12,16,24,32,48,64) if k<=KK]
    # linear program (floating point): only proposes b
    tg=np.concatenate([[0],t*np.geomspace(1e-6,1e-2,250),t*np.linspace(0,1,900)**1.5]);tg.sort();col=lambda P,k:[P.real] if k==0 else [P.real,-P.imag]
    A=[];bb=[];ny=max(len(z['fl']) for z in Z)-1;yf=float(ym)
    # values at x=xm: Bernstein coefficients in y (degree ny)
    BD=[[sum((arb(comb(q_,j))/comb(ny,j)*ym**j*acb(arb(w[0]),arb(w[1])) for j,w in enumerate(z['bord'])),acb(0)) for z in Z] for q_ in range(ny+1)]
    for g in [[1.]*(KK+1)]+[[complex(float(w.real),float(w.imag)) for w in g] for g in BD]: A.append(np.array(sum([col(np.exp((l-lf[0])*tg)*g[k],k) for k,l in enumerate(lf)],[])).T);bb.append(np.exp(-ls*tg))
    # Bernstein in y, degree ny: coef_q=sum_j C(q,j)/C(ny,j) ym^j phi_j
    for q in range(ny+1):
        A.append(np.array(sum([col(sum(comb(q,j)/comb(ny,j)*yf**j*np.array(p) for j,p in enumerate(z['fl'])),k) for k,z in enumerate(Z)],[])).T);bb.append(np.zeros(NB+1))
    ob=np.array(sum([col(np.array([complex(float(arb(z['f'][0][0][0])),float(arb(z['f'][0][0][1])))*np.exp((l-lf[0])*t)]),k) for k,(z,l) in enumerate(zip(Z,lf))],[])).T[0]
    m0=float(MH)*np.exp(-ls*t);pe=np.array(sum([[F(A_(k,'e')*hh*min(1.,3/(t*(ls-lf[k].real)+3))*n1+2*A_(k,'chi')+A_(k,'yb')+A_(k,'rat0')*MY/MH*en('PR',.05))*en('PEN',.25)]*(1 if k==0 else 2) for k in R_],[]))
    # one more variable kap>=|W/H| (y=0 and y=ym) at a few times, with cost MY/MH
    KA=[]
    for u in t*np.linspace(0,1,en('NK',14))**2:
        for q in(0,ny): KA.append(np.array(sum([col(sum(comb(q,j)/comb(ny,j)*yf**j*np.array(p) for j,p in enumerate(z['fl']))[::max(1,NB//60)]*np.exp((lf[k]-lf[0])*u),k) for k,z in enumerate(Z)],[])).T)
    KA=np.vstack(KA);un=np.ones((len(KA),1));A=np.vstack(A);A=np.block([[A,-A,np.zeros((len(A),1))],[KA,-KA,-un],[-KA,KA,-un]]);bb=np.r_[np.concatenate(bb),np.zeros(2*len(KA))]
    q=linprog(np.r_[-ob/m0+pe,ob/m0+pe,float(MY/MH)],A_ub=A,b_ub=bb,bounds=[(0,2)]*(2*len(ob))+[(0,None)],method='highs',options=dict(primal_feasibility_tolerance=1e-9,dual_feasibility_tolerance=1e-9));assert q.status==0,q.message
    m_=len(ob);x=q.x[:m_]-q.x[m_:2*m_];b=[acb(float(x[0]))]+[acb(float(x[2*k-1]),float(x[2*k])) for k in range(1,KK+1)];ab=[abs(z) for z in b]
    # verification of the proposed b, in ball arithmetic
    cf=lambda k,j,i:acb(arb(Z[k]['f'][j][i][0]),arb(Z[k]['f'][j][i][1]));P=[[sum((b[k]*cf(k,j,i) for k in R_ if j<len(Z[k]['f'])),acb(0)).real for i in range(DEG+1)] for j in range(ny+1)];C=_B.coef(P);eps0=arb(0)
    for i in range(NB+1):
        for q in range(ny+1):
            v=up(sum((arb(comb(q,j))/comb(ny,j)*ym**j*C[i,j] for j in range(ny+1)),arb(0))/_h[i]);eps0=v if v>eps0 else eps0
    nt=en('NT',3000);grid=[tau*j*j/(nt*nt) for j in range(nt+1)];gs=[[acb(1)]*(KK+1)]+BD
    s1=[abs(lams[k])**2*max((abs(g[k]) for g in gs),key=F) for k in R_];cur=sum((ab[k]*(A_(k,'r2')*(xm-1)**2/8*(g0*(xm-1)).exp()+A_(k,'yb')+A_(k,'br')) for k in R_),arb(0))
    _dat=(b,lams,gs,grid,l0,s1)
    with Pool(4) as p: vs=[arb(x) for x in p.map(_bord,range(0,nt,50),chunksize=2)]
    v=max(vs,key=F)+cur;xT=sum((ab[k]*A_(k,'chi') for k in R_),arb(0))*2;assert all(k<=KU or lams[k].real<l0 for k in R_) # the first KU have exactly the real part l0
    # number of turns weighted by the decay of e^{(lam_k-lam_0)tau}: at most 1+n1/(tau (lam_0-Re lam_k))
    tr=[arb(n1) if not l0-l.real>1/tau else 1+n1/(tau*(l0-l.real)) for l in lams];e2=sum((ab[k]*A_(k,'e2')*tr[k] for k in R_),arb(0))
    # errors linear in the function: the combination W_tau itself is bounded at times u_i, and between two times by linear interpolation
    # (the second derivative in tau of W_tau e^{-l0 tau} is sum b_k (lam_k-l0)^2 e^{(lam_k-l0)tau}f_k)
    nu=en('NU',400);us=[tau*i*i/(nu*nu) for i in range(nu+1)];nj=ny+1
    _comb=(us,[[[cf(k,j,i) if j<len(Z[k]['f']) else acb(0) for i in range(DEG+1)] for k in R_] for j in range(nj)],b,lams)
    with Pool(4) as p: RC={(j,m):(up_,[arb(x) for x in w]) for j,m,up_,w in p.map(_combi,[(j,m) for j in range(nj) for m in range(8)],chunksize=1)}
    rk=[[[arb(x) for x in z] for z in w['rat']] for w in Z];ei=[];CG=arb(0);nt_=[]
    for i in range(nu):
        dt=us[i+1]-us[i];w=[up(ab[k]*((lams[k].real-l0)*(lams[k].real-l0)+lams[k].imag*lams[k].imag)*((lams[k].real-l0)*us[i]).exp()*dt*dt/8) for k in R_]
        rt=[[max(RC[j,m][1][i],RC[j,m][1][i+1],key=F)+sum((w[k]*rk[k][j][m] for k in R_ if j<len(rk[k])),arb(0)) for m in range(8)] for j in range(nj)];ei.append(up(sum(error_I(rt)[0],arb(0))));nt_.append(n1*dt/tau+1) # at most this number of turns in the interval
        q=sum((ym**j*rt[j][0] for j in range(nj)),arb(0));CG=up(q) if q>CG else CG
    assert all(x.is_finite() for x in ei+[CG,v,e2,xT,eps0]) and CG>0,'non-finite value' # a comparison with nan returns False
    eI=sum((x*y for x,y in zip(ei,nt_)),arb(0))*hh
    CG+=xT/2;eT=eI+e2*hh
    if VB: print('cumulated errors: combination %.2e, function by function %.2e (everything function by function: %.2e) ; sup W/H %.3f (sum %.2f)'%(F(eI),F(e2*hh),F(sum((ab[k]*A_(k,'e') for k in R_),arb(0))*hh*n1),F(CG),F(sum((ab[k]*A_(k,'rat0') for k in R_),arb(0)))))
    if en('DUMP',''): # for the separate check check_combination.py
        import pickle;pickle.dump(dict(n=n,tau=F(tau),b=[(z.real.str(40,radius=False),z.imag.str(40,radius=False)) for z in b],lam=[(l.real.str(40,radius=False),l.imag.str(40,radius=False)) for l in lams],f=[z['f'] for z in Z],us=[F(u) for u in us],ei=[F(x) for x in ei],e2=[(F(ab[k]*A_(k,'e2')),F(lams[k].real-l0)) for k in R_],hr=[x.str(40,radius=False) for x in Hr],CG=F(CG)),open(en('DUMP',''),'wb'))
    vl=sum((b[k]*(lams[k]*tau).exp()*cf(k,0,0) for k in R_),acb(0)).real
    low=vl-(eps0+eT+xT+v)*MH-CG*MY-arb(n)*arb('4e-30');low=low*(1-pc);lin=disc(s2*n/(a*a));id1=disc(tau)
    print('n=%.1e  sextupole: LOSS >= %.4e | linear: LOSS <= %.4e | RATIO >= %.4f'%(n,float(low.lower()),F(lin),float((low/lin).lower())),flush=True)
    print('   disc I1<c1 (linear diffusion) %.3e, linear program %.3e ; relative losses: t=0 %.1e, cumulated %.1e, corr %.1e, edge %.1e, exit by I2 %.1e ; sum|b| %.2f, MH/val %.1f ; %.0fs'%(F(id1),F(vl),*[F(q*MH/vl) for q in(eps0,eT,xT,v)],F(CG*MY/vl),F(CG),F(MH/vl),time.time()-t0),flush=True)
def _combi(jm):
    """ratios to H of the m-th polynomial of derived(coefficient of y^j of W_tau) e^{-l0 tau}, at the times us"""
    j,m=jm;us,G,b,lams=_comb;K=len(b);D=[derived(p)[m] for p in G[j]];d=max(len(p) for p in D)
    P=arb_mat([[x for k in range(K) for x in((D[k][i].real,-D[k][i].imag) if i<len(D[k]) else (arb(0),arb(0)))] for i in range(d)])
    rows=[[] for _ in range(2*K)]
    for t in us:
        for k in range(K): z=b[k]*((lams[k]-lams[0])*t).exp();rows[2*k].append(z.real);rows[2*k+1].append(z.imag)
    Q=P*arb_mat(rows);Q=arb_mat([[Q[i,q] for q in range(len(us))] if i<d else [arb(0)]*len(us) for i in range(_B.d)]);C=_B.M*Q;o=[]
    for q in range(len(us)):
        v=arb(0)
        for i in range(NB+1):
            x=up(abs(C[i,q])/_h[i]);v=x if x>v else v
        o.append(v.str(50))
    return j,m,0,o
def une_k(l): return une(acb(arb(l[0]),arb(l[1])))
def _bord(i0):
    b,lams,gs,grid,l0,s1=_dat;m=arb(0);pr=None
    for i in range(i0,i0+51):
        t=grid[i];w=(-l0*t).exp();E=[bk*((l-l0)*t).exp() for bk,l in zip(b,lams)]
        q=[(sum((e*u for e,u in zip(E,g)),acb(0)).real-w) for g in gs] # (W-1)e^{-l0 t} at x=1 and x=xm
        if i>i0:
            dt=grid[i]-grid[i-1];f=(l0*dt).exp();e=dt*dt/8*sum((x*y for x,y in zip(pa,s1)),arb(0))*f # linear interpolation in time, |W''|<=sum |b_k||lam_k|^2 |g_k| e^{Re lam_k t}, Re(lam_k-l0)<=0
            for x in q+pr:
                z=up(max(x,arb(0),key=F)*f+e);m=z if z>m else m
        pr=q;pa=[abs(e) for e in E]
    return up(m).str(60)
if __name__=='__main__':
    if not en('NO_CONTACT',0): print('contact lemma: p <= %.3e (threshold %s), 0 failure'%(contact(),sys.argv[6]))
    print('c1/a^2=%.4f Y/a^2=%.3f sigma=%s xm-1 %.1e e0 %.1e, %d terms'%(float(c/a/a),float(Yv/a/a),sys.argv[2],float(xm-1),float(e0),len(OP)),{k:'%.1e'%F(v) for k,v in PET.items()})
    for n in NN: run(n)
