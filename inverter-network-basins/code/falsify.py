"""Try to contradict the theorem: random lossy directed networks, tau at the bound, start with spread just below r."""
import numpy as np
from scipy.integrate import solve_ivp
rng=np.random.default_rng(1)
def trial(n,over=1.0,frac=0.999):
    c=rng.lognormal(0,1.5,(n,n))*(rng.random((n,n))<rng.uniform(.3,1)); np.fill_diagonal(c,0)
    for i in range(n): c[i,(i+1)%n]=max(c[i,(i+1)%n],.2)          # strongly connected
    th=rng.uniform(-1,1,n)*rng.uniform(0,.6); phi=rng.uniform(-1,1,(n,n))*rng.uniform(0,.5)
    a=th[:,None]-th[None]+phi; al=abs(a[c>0]).max(); r=np.pi-2*al
    m=rng.lognormal(0,1,n); beta=rng.choice([0,.3,.7,.95,rng.random()],n); s=np.sqrt(1-beta)
    d=m*c.sum(1); tau=over/((1+s)**2*d); k=s*s+s
    w=m[:,None]*c; sa=np.sin(a)
    F=lambda p: -(w*(np.sin(a+p[:,None]-p[None])-sa)).sum(1)
    def rhs(t,x):
        p,v=x[:n],x[n:]; f=F(p); return np.r_[(1-beta)*v+beta*f,(f-v)/tau]
    y=rng.choice([0,1],2*n)*1. if rng.random()<.6 else rng.random(2*n)
    y=(y-y.min())/max(np.ptp(y),1e-9)*r*frac; p=y[:n]; v=(y[n:]-p)/(k*tau)
    sol=solve_ivp(rhs,(0,400/np.median(d)),np.r_[p,v],rtol=1e-9,atol=1e-11,method='LSODA')
    P=sol.y[:n];Z=P+(k*tau)[:,None]*sol.y[n:]; X=np.vstack([P,Z]); D=np.ptp(X,axis=0)
    return D[0]/r,np.diff(D).max(),D[-1],D.max()/r
for over in(1.0,1.5,4,20):
    R=np.array([trial(rng.integers(2,9),over) for _ in range(400)])
    print('tau/bound',over,'max increase',R[:,1].max(),'not converged(D_end>1e-2):',(R[:,2]>1e-2).sum(),'worst Dend',R[:,2].max(),'max D/r',R[:,3].max())
