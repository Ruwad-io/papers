# Separate check (mpmath, 40 digits), no bounds: residuals of I, A, B at random points, for theorems 1 and 2,
# and E[W(F z+sigma xi)]-exp(-mu sigma^2)W(z) by Gauss-Hermite quadrature (3 points per direction, exact up to degree 5).
# usage: python3 check_invariants.py res points | sigma points file   (file: output fam.txt of make_functions with E1=E2=0; its first function is used)
import sys,random,itertools
from mpmath import mp,mpf,mpc,cos,sin,pi,exp,sqrt
mp.dps=40;random.seed(7);c=mpf('0.00763');T={}
for fn in('inv.txt','cor.txt'):
    for l in open(fn):
        n,a,b,d,e,r,i=l.split();T.setdefault(n,[]).append((int(a),int(b),int(d),int(e),mpc(r,i)))
mu=None;f={}
for l in (open(sys.argv[3]) if sys.argv[1]!='res' else []):
    if l[0]=='D': continue
    if l[0]=='M':
        if mu is not None: break
        mu=mpf(l.split()[1])
    else: i,j,v=l.split();f[int(i),int(j)]=mpf(v)
deg=max((i+j for i,j in f),default=0)
def pw(z,n):
    r=[mpc(1)]
    for _ in range(n): r.append(r[-1]*z)
    return r
def geo(z):  # values, complex gradients and Laplacians of I1,I2 (direct formulas)
    P=[pw(w,30) for w in(z[0],z[0].conjugate(),z[1],z[1].conjugate())];o=[]
    for n in('I1','I2'):
        v=mpf(0);g=[mpc(0),mpc(0)];L=mpf(0)
        for a,b,d,e,k in T[n]:
            m=1 if a==b and d==e else 2;A,B,D,E=P[0][a],P[1][b],P[2][d],P[3][e];v+=m*(k*A*B*D*E).real
            # d/dz of k z^a zb^b.. + conjugate
            for (kk,aa,bb,dd,ee) in ((k,a,b,d,e),)+(((k.conjugate(),b,a,e,d),) if m==2 else ()):
                if aa: g[0]+=kk*aa*P[0][aa-1]*P[1][bb]*P[2][dd]*P[3][ee]
                if dd: g[1]+=kk*dd*P[0][aa]*P[1][bb]*P[2][dd-1]*P[3][ee]
                if aa and bb: L+=4*(kk*aa*bb*P[0][aa-1]*P[1][bb-1]*P[2][dd]*P[3][ee]).real
                if dd and ee: L+=4*(kk*dd*ee*P[0][aa]*P[1][bb]*P[2][dd-1]*P[3][ee-1]).real
        o.append((v,g,L))
    return o
def val(n,z):
    P=[pw(w,30) for w in(z[0],z[0].conjugate(),z[1],z[1].conjugate())]
    return sum((1 if a==b and d==e else 2)*(k*P[0][a]*P[1][b]*P[2][d]*P[3][e]).real for a,b,d,e,k in T[n])
bar=lambda n,x,y:sum(k.real*x**a*y**b for a,b,_,_,k in T[n])
r1,r2=[mpc(cos(2*pi*mpf(t)),sin(2*pi*mpf(t))) for t in('0.28','0.31')]
def Fm(z):
    x,y=z[0].real,z[1].real;return (z[0]-mpc(0,1)*(x*x-y*y))*r1,(z[1]+mpc(0,1)*2*x*y)*r2
def g5(z):
    (v1,g1,L1),(v2,g2,L2)=geo(z);dot=lambda g,h:4*sum((a*b.conjugate()).real for a,b in zip(g,h))
    return v1,v2,[(dot(g1,g1)-bar('a11',v1,v2))/2,(dot(g1,g2)-bar('a12',v1,v2))/2,(dot(g2,g2)-bar('a22',v1,v2))/2,(L1-bar('b1',v1,v2))/2,(L2-bar('b2',v1,v2))/2]
def fd(x,y,i,j):
    s=mpf(0);X=[mpf(1)];Y=[mpf(1)]
    for _ in range(deg): X.append(X[-1]*x);Y.append(Y[-1]*y)
    for (p,q),v in f.items():
        if p>=i and q>=j:
            m=1
            for t in range(i): m*=p-t
            for t in range(j): m*=q-t
            s+=v*m*X[p-i]*Y[q-j]
    return s/c**(i+j)
def W(z,s2):
    v1,v2,g=g5(z);x,y=v1/c,v2/c;al=[val(n,z)-h for n,h in zip(('A11','A12','A22','B1','B2'),g)]
    return fd(x,y,0,0)+s2*(fd(x,y,2,0)*al[0]+2*fd(x,y,1,1)*al[1]+fd(x,y,0,2)*al[2]+fd(x,y,1,0)*al[3]+fd(x,y,0,1)*al[4])
def pt():
    while 1:
        u=[random.uniform(-.0928,.0928) for _ in range(4)]
        if .06**2<sum(t*t for t in u)<.0928**2: return mpc(u[0],-u[1]),mpc(u[2],-u[3])
if sys.argv[1]=='res':
    m=[mpf(0)]*7
    for _ in range(int(sys.argv[2])):
        z=pt();w=Fm(z);a=g5(z);b=g5(w);t=[b[0]-a[0],b[1]-a[1]]+[val(n,w)-val(n,z)+h for n,h in zip(('A11','A12','A22','B1','B2'),a[2])];m=[max(x,abs(y)) for x,y in zip(m,t)]
    print('max |I1oF-I1|, |I2oF-I2|, residuals A11 A12 A22 B1 B2:',[mp.nstr(x,3) for x in m])
else:
    s=mpf(sys.argv[1]);h=sqrt(mpf(3))
    for _ in range(int(sys.argv[2])):
        z=pt();w=Fm(z);e=mpf(0)
        for k in itertools.product((0,1,-1),repeat=4):
            p=mpf(1)
            for q in k: p*=mpf(2)/3 if q==0 else mpf(1)/6
            e+=p*W((w[0]+s*h*mpc(k[0],-k[1]),w[1]+s*h*mpc(k[2],-k[3])),s*s)
        print('sigma',sys.argv[1],'gap per turn',mp.nstr(e-exp(-mu/c*s*s)*W(z,s*s),4),' s2*mu =',mp.nstr(mu/c*s*s,3),flush=True)
