# Common part of the certificates in dimension 4: reads maj.txt (bounds proved by verify_invariants) and cor.txt (a_ij,b_i)
import sys,time,numpy as np
from math import comb
from multiprocessing import get_context
Pool=get_context('fork').Pool # the workers use the global variables of the main program
from scipy.optimize import linprog
from flint import arb,arb_mat,arb_poly,ctx
ctx.prec=160;t0=time.time()
def up(x):
    x=arb(x.upper());assert x.is_finite(),'non-finite value';return x
F=lambda x:float(x.upper())
M={l.split()[0]:l.split()[1:] for l in open('maj.txt')}
def fingerprint(fn):
    h=14695981039346656037
    for o in open(fn,'rb').read(): h=(h^o)*1099511628211&0xffffffffffffffff
    return '%016x'%h
assert M['COR'][0]==fingerprint('cor.txt'),'maj.txt does not come from this cor.txt'
c=arb(sys.argv[1]);sg=arb(sys.argv[2]);s2=sg*sg;R=arb(M['R'][0]);H=arb(1)/2
assert c<=arb(M['CMAX'][0]) or __import__('os').environ.get('NO_COLLIMATOR'),'c too large for the collimator'
AB={k:{} for k in('a11','a12','a22','b1','b2')}
for l in open('cor.txt'):
    t=l.split()
    if t[0] in AB and arb(t[5])!=0: AB[t[0]][(int(t[1]),int(t[2]))]=arb(t[5])
DR=[arb(0),arb(0)] # drift added to L, exactly the one of the file of functions
def load(fn):
    m=[]
    for l in open(fn):
        if l[0]=='D': DR[:]=[arb(x) for x in l.split()[1:]]
        elif l[0]=='M': m.append((arb(l.split()[1]).mid(),{}))
        else:
            i,j,v=l.split();v=arb(v).mid()
            if v!=0: m[-1][1][(int(i),int(j))]=v
    return m
de=[arb(M['DEL1'][0]),arb(M['DEL2'][0])];eta=[arb(M['ETA1'][0])/c,arb(M['ETA2'][0])/c]
pol=lambda k:arb_poly([arb(x) for x in M[k]])
D=[pol('POLY1')(arb_poly([0,1/R]))+pol('POLY2')(arb_poly([0,1/R]))] # bound of |I1|+|I2|
for _ in range(4): D.append(D[-1].derivative())
i1,i2,i3,i4=[D[k](R) for k in(1,2,3,4)]
W3=(('A11',1),('A12',2),('A22',1))
QD=max(i+j for d in AB.values() for i,j in d)*int(M['N'][0]) # maximal degree of the products I1^a I2^b; verify_invariants puts in degree 400 what exceeds it, all norms are counted
def al(names): # value, first and second derivatives of the correctors, weighted sum; tail of g: degree<=QD (products I1^a I2^b); |D^k m|<=d..(d-k+1)|m|/R^k for m homogeneous of degree d on the ball (Banach)
    p=arb_poly([0]);q=arb(0)
    for n,w in names:
        v=[arb(x) for x in M['P'+n]];p+=arb_poly(v[:-1])*w;q+=v[-1]*w
        assert abs(float(M['Z'+n][0]))<1e-25
    p=p(arb_poly([0,1/R]));return p(R)+q,p.derivative()(R)+q*QD/R,p.derivative().derivative()(R)+q*QD**2/R**2
A=al(W3);B=al((('B1',1),('B2',1)))
gr=D[1](R);shell=(12*sg*gr+de[0]+de[1])/c;top=1+shell
assert c*top<=arb(M['SPH'][0]),'sphere too low'
def der(P,k):
    Q={}
    for (i,j),v in P.items():
        if (i,j)[k]: Q[(i-(k==0),j-(k==1))]=v*(i,j)[k]
    return Q
def bern(P,x0,y0,L,n):
    """Bernstein coefficients of degree n of P on {x>=x0,y>=y0,(x-x0)+(y-y0)<=L}"""
    d=max([i+j for i,j in P],default=0)+1
    C=[[P.get((i,j),arb(0)) for j in range(d)] for i in range(d)]
    S=lambda z:arb_mat([[arb(comb(i,k))*z**(i-k) if i>=k else arb(0) for i in range(d)] for k in range(d)])
    T=S(x0)*arb_mat(C)*S(y0).transpose()
    ff=[arb(1)]
    for k in range(1,d): ff.append(ff[-1]*(n-k+1))
    T=arb_mat([[T[k,l]*L**(k+l)/ff[k+l] if k+l<d else arb(0) for l in range(d)] for k in range(d)])
    fa=[]
    for i in range(n+1):
        r=[arb(1)]
        for k in range(1,d): r.append(r[-1]*(i-k+1))
        fa.append(r)
    fa=arb_mat(fa);return fa*T*fa.transpose()
def sup(P,n,lo=False,x0=None,y0=None,L=None):
    if not P: return arb(0)
    x0=-eta[0]-shell if x0 is None else x0;y0=-eta[1]-shell if y0 is None else y0;L=top-x0-y0 if L is None else L
    b=bern(P,x0,y0,L,n);m=arb(-1e30) if lo else arb(0)
    for i in range(n+1):
        for j in range(n+1-i):
            v=b[i,j] if lo else abs(b[i,j]);v=up(v)
            if v>m: m=v
    return m
def line(P,absv):
    # max of P (or |P|) on the extended segment x+y=1 (x,y >= -eta-shell), 1D Bernstein
    if not P: return arb(0)
    n=300;h0=eta[0]+shell;h1=eta[1]+shell;x=arb_poly([-h0,1+h0+h1]);y=1-x;q=arb_poly([0]);d=max(i+j for i,j in P)+1
    px=[arb_poly([1])];py=[arb_poly([1])]
    for _ in range(d): px.append(px[-1]*x);py.append(py[-1]*y)
    for (i,j),v in P.items(): q+=px[i]*py[j]*v
    co=q.coeffs();m=arb(0) if absv else arb(-1e30)
    for i in range(n+1):
        t=arb(0);w=arb(1)
        for k,a in enumerate(co): t+=a*w;w=w*(i-k)/(n-k)
        t=up(abs(t) if absv else t);m=t if t>m else m
    return m
def comb_(cs,Ps):
    Q={}
    for a,P in zip(cs,Ps):
        for ij,v in P.items(): Q[ij]=Q.get(ij,arb(0))+a*v
    return Q
def ode(mu,f):
    """polynomial (L f+mu f)*c in reduced variables"""
    r={k:v*mu for k,v in f.items()};fx=der(f,0);fy=der(f,1)
    for nm,g,w,o in(('a11',der(fx,0),H,1),('a12',der(fx,1),arb(1),1),('a22',der(fy,1),H,1),('b1',fx,H,0),('b2',fy,H,0)):
        for (i,j),a in AB[nm].items():
            a=a*w*c**(i+j-o)
            for (p,q),v in g.items(): r[(i+p,j+q)]=r.get((i+p,j+q),arb(0))+a*v
    for k,g in((0,fx),(1,fy)):
        for ij,v in g.items(): r[ij]=r.get(ij,arb(0))+DR[k]*v
    return r
# |grad I1|+|grad I2| <= i1(r) <= (i1(R)/R) r (majorant series of degree>=2) and G>=(STAR/2) r^2: where s=G/c, (sum)^2 <= KS*s
KS=(i1/R)**2*c/(arb(M['STAR'][0])/2)
def weighted(l3,l4,n=130):
    """sup of s d3f, s d4f, s^2 d4f (all derivatives of order 3, 4), in the variable I"""
    m=lambda p,k:{q:v for q,v in comb_([arb(comb(k,j)) for j in range(k+1)],[{(a+j,b+k-j):v for (a,b),v in p.items()} for j in range(k+1)]).items()}
    f=lambda L,k,o:up(max((sup(m(p,k),n) for p in L if p),key=F,default=arb(0)))/c**o
    return f(l3,1,3),f(l4,1,4),f(l4,2,4)
def assemble(U,G,oder,mu,hh=1,W=None):
    """error per turn; U[m] bounds the derivatives of order m of f in I, G the first two, oder the residual of L f+mu f; hh: local factor"""
    if W is None: W=(U[3],U[4],U[4]);k2=i1**2;k4=i1**4
    else: k2=KS;k4=KS**2
    d2=lambda k,p:({3:W[0],4:W[1]}[k+2]*k2+U[k+1]*i2)*p[0]+2*U[k+1]*i1*p[1]+U[k]*p[2]
    Dchi=d2(2,A)+d2(1,B);chi=U[2]*A[0]+U[1]*B[0];D4=W[2]*k4+6*W[0]*k2*i2+U[2]*(3*i2**2+4*i1*i3)+U[1]*i4
    dA=sum((arb(M['D'+n][0])*w for n,w in W3),arb(0));dB=arb(M['DB1'][0])+arb(M['DB2'][0]);dd=de[0]+de[1];m=abs(mu)
    e1=(de[0]*G[0]+de[1]*G[1])*hh;e2=dd*dd*U[2]*hh
    eo=hh*(s2*(m*e1+dd*(U[3]*A[0]+U[2]*B[0]))+s2*(U[2]*dA+U[1]*dB)+s2*oder+s2*s2*D4+2*s2*s2*Dchi)+s2*s2*m*(m*U[0]/2+chi)*(m*s2).exp()+hh*arb(10)**-26*sum((sg**k*U[k]*(1+i1)**k*(1+i2+i3+i4) for k in range(5)),arb(0))*(1+m*s2)
    return e1,eo+e2,chi
