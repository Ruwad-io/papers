# Separate check of theorem3.py (80-bit floating point, no bounds): E[W(Fz+sigma xi)]-e^{lam sigma^2/c1}W(z) at random points of K,
# W=f(I)+sigma^2(sum d_ij f alpha_ij+sum d_i f beta_i), direct formulas. Only the polynomials f are taken from theorem3.py.
# usage: NO_COLLIMATOR=1 python3 check_one_turn.py, in the data directory (FALSE=0.001 falsifies lam)
import sys,itertools,numpy as np
sys.argv=['x','0.00194805','5e-7','0.001792125','0.045','250','0.002']
import theorem3 as E
from flint import arb,acb
LD=np.longdouble;CL=np.clongdouble;c=LD('0.00194805')
D={}
for fn in('inv.txt','cor.txt'):
    for l in open(fn):
        n,a,b,d,e,r,i=l.split();D.setdefault(n,[]).append((int(a),int(b),int(d),int(e),LD(r),LD(i)))
P={}
for n,v in D.items():
    e=np.array([x[:4] for x in v]);k=np.array([x[4]+1j*x[5] for x in v],dtype=CL)
    if n[0]!='a' and n[0]!='b': k=k*np.where((e[:,0]==e[:,1])&(e[:,2]==e[:,3]),1,2)
    m=np.abs(k)*LD(.067)**e.sum(1);q=m>1e-24;P[n]=(e[q],k[q])
def ev(n,z,der=()):
    """sum k z1^a zb1^b z2^d zb2^e, differentiated along the indices der (0:z1,1:zb1,2:z2,3:zb2), complex value"""
    e,k=P[n];e=e.copy();k=k.copy()
    for u in der: k=k*e[:,u];e[:,u]=np.maximum(e[:,u]-1,0)
    w=[z[0],z[0].conj(),z[1],z[1].conj()];o=np.zeros(z.shape[1],dtype=CL);T=[np.stack([x**0]+[x]*0) for x in w]
    pw=[]
    for x in w:
        t=[np.ones_like(x)]
        for _ in range(46): t.append(t[-1]*x)
        pw.append(np.array(t))
    for s in range(0,len(k),4000): q=slice(s,s+4000);o+=k[q]@(pw[0][e[q,0]]*pw[1][e[q,1]]*pw[2][e[q,2]]*pw[3][e[q,3]])
    return o
def bar(n,x,y): return sum(r*x**a*y**b for a,b,_,_,r,_ in D[n])
def tout(z):
    I=[ev(n,z).real for n in('I1','I2')]
    # F=Re S: dF/dx=Re(S_z+S_zb), dF/dp=Re(-i(S_z-S_zb)) (z=x-ip) ; Laplacian=4 Re S_{z zb}
    g=[]
    for n in('I1','I2'):
        r=[]
        for u in(0,2): a,b=ev(n,z,(u,)),ev(n,z,(u+1,));r+=[(a+b).real,(-1j*(a-b)).real]
        g.append(r)
    L=[4*(ev(n,z,(0,1))+ev(n,z,(2,3))).real for n in('I1','I2')];dot=lambda a,b:sum(x*y for x,y in zip(a,b))
    G=[(dot(g[0],g[0])-bar('a11',*I))/2,(dot(g[0],g[1])-bar('a12',*I))/2,(dot(g[1],g[1])-bar('a22',*I))/2,(L[0]-bar('b1',*I))/2,(L[1]-bar('b2',*I))/2]
    return I,[ev(n,z).real-h for n,h in zip(('A11','A12','A22','B1','B2'),G)]
def fd(f,x,y,i,j):
    s=0
    for m,p in enumerate(f):
        if m<j: continue
        q=p
        for _ in range(i): q=q[1:]*np.arange(1,len(q))
        v=np.zeros_like(x,dtype=CL)
        for t in q[::-1]: v=v*x+t
        s=s+v*y**(m-j)*np.prod(np.arange(m-j+1,m+1,dtype=float))
    return s/c**(i+j)
def W(f,T,s2):
    (a,b),al=T;x,y=a/c,b/c;return fd(f,x,y,0,0)+s2*(fd(f,x,y,2,0)*al[0]+2*fd(f,x,y,1,1)*al[1]+fd(f,x,y,0,2)*al[2]+fd(f,x,y,1,0)*al[3]+fd(f,x,y,0,1)*al[4])
tour=lambda t:np.exp(2j*LD('3.14159265358979323846264338327950288')*t);r1,r2=tour(LD('0.31')),tour(LD('0.32'))
def Fm(z): x,y=z[0].real,z[1].real;return np.array([(z[0]-1j*(x*x-y*y))*r1,(z[1]+2j*x*y)*r2])
rng=np.random.default_rng(5);pts=[]
while len(pts)<4:
    u=rng.uniform(-.045,.045,4).astype(LD);z=np.array([[u[0]-1j*u[1]],[u[2]-1j*u[3]]],dtype=CL);I=[ev(n,z).real[0] for n in('I1','I2')]
    if .3*c<I[0]<.95*c and I[1]<.0017: pts.append(z)
K3=np.array(list(itertools.product((0,1,-1),repeat=4)));pr=np.prod(np.where(K3==0,LD(2)/3,LD(1)/6),axis=1)
tau=.0513;l0=1/tau**2/2*1.15;fs=[]
for k in(0,3,12): lam=acb(arb(str(round(l0,3))),arb(str(round(2*np.pi/1.2/tau*k,3))));f,_=E.functions_for(lam);fs.append((k,LD(float(lam.real))+1j*LD(float(lam.imag)),[np.array([LD(t.real.str(25,radius=False))+1j*LD(t.imag.str(25,radius=False)) for t in p],dtype=CL) for p in f]))
import os
falsify=LD(os.environ.get('FALSE','0'))
for s in('1e-3','3e-4','1e-4','3e-5','1e-5'):
    s_=LD(s);s2=s_*s_;out=[]
    for z in pts:
        w=Fm(z);zz=w+s_*np.sqrt(LD(3))*np.array([K3[:,0]-1j*K3[:,1],K3[:,2]-1j*K3[:,3]]);T1=tout(zz);T0=tout(z)
        for k,l,f in fs: out.append((k,abs((pr*W(f,T1,s2)).sum()-np.exp(l*(1+falsify)*s2/c)*W(f,T0,s2)[0])/fd(fs[0][2],T0[0][0]/c,T0[0][1]/c,0,0).real[0]))
    print('sigma',s,' gap relative to H, max over 4 points:',' '.join('k=%d %.2e'%(k,max(float(v) for q,v in out if q==k)) for k,_,_ in fs),'  (|lam| s2/c =',' '.join('%.1e)'%float(abs(l)*s2/c) for _,l,_ in fs),flush=True)
