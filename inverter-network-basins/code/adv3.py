"""Adversary: is the spread still nonincreasing with limiter and free voltages (Model K)? leader psi_i=0, others in [-D,0]:
minimise P_i-P_i* + (0) ; and laggard symmetric. Reports worst normalised deficit m_i(P_i*-P_i) (rad/s) by coordinate search."""
import sys,numpy as np,nov as V,params as P
from multiprocessing import Pool
def setup(nm,IM):
    global Z,x,E,Im,P0,m,S,N
    g,gb,S,x,E,Y=V.mk(nm);Z=np.linalg.inv(Y)[np.ix_(gb,gb)];N=len(gb);Im=IM*S
    I=np.linalg.solve(np.diag(1j*x)+Z,E);P0=(E*np.conj(I)).real;m=P.DROOP*P.W0/S
def pw(psi):
    I,l,ok=V.cur(Z,x,E*np.exp(1j*psi),Im,np.ones(N));return ((Z@I)*np.conj(I)).real,l,ok
def worst(a):
    i,D,sg,seed=a;rng=np.random.default_rng(seed);best=-9;arg=None
    for start in range(2):
        psi=-sg*D*(np.zeros(N) if start==0 else rng.integers(0,2,N));psi[i]=0
        f=lambda p:sg*m[i]*(P0[i]-pw(p)[0][i])
        cur=f(psi)
        for _ in range(2):
            ch=False
            for j in rng.permutation(N):
                if j==i: continue
                for v in(0,-.5*D*sg,-D*sg):
                    q=psi.copy();q[j]=v;w=f(q)
                    if w>cur+1e-9: cur=w;psi=q;ch=True
            if not ch: break
        if cur>best: best=cur;arg=psi
    return best,arg,i,sg
if __name__=='__main__':
    nm=sys.argv[1]
    for IM in(1.2,99):
        setup(nm,IM)
        with Pool(4,initializer=setup,initargs=(nm,IM)) as p:
            for D in map(np.radians,(5,10,20,30,45,60)):
                J=[(int(i),D,s,0) for i in (range(N) if N<15 else np.random.default_rng(1).choice(N,8,False)) for s in(1,-1)]
                R=np.array(p.map(worst,J));print(nm,'Imax',IM,'D',round(np.degrees(D)),'worst outward rate (rad/s, <=0 means spread nonincreasing)',R.max().round(4),'violating',(R>1e-6).sum(),'/',len(R),flush=True)
