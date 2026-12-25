"""Model K, constant-admittance loads, circular limiter = variable series reactance, NO held voltages.
Corridor trip; start from fault displacement with powers in [-c,c]*Imax E for t_c; does it converge?"""
import sys,numpy as np
from grid import prep;from kron import build;import params as P
from scipy.integrate import solve_ivp
from multiprocessing import Pool
def mk(nm):
    g=prep(nm);n=g['n'];gb,S,x,E,Sg=build(g,P.X,P.LOAD);Sd=g['Sd'].copy();rest=np.setdiff1d(np.where(g['hasg'])[0],gb);Sd[rest]-=g['Sg'][rest]
    return g,gb,S,x,E,g['Y'].toarray()+np.diag(np.conj(Sd)/abs(g['V'])**2)
def cur(Z,x,E,Im,lam):
    ok=False
    for it in range(400):
        I=np.linalg.solve(np.diag(1j*x/lam)+Z,E);l2=np.minimum(1,Im*x/np.maximum(abs(E-Z@I),1e-12))
        if abs(l2-lam).max()<1e-9: ok=True;break
        lam=np.sqrt(lam*l2) if it>20 else l2
    return I,lam,ok
def run(a):
    nm,l,IM,tc,seed,sym=a;g,gb,S,x,E,Y=mk(nm);f,t=g['f'],g['t'];same=((f==f[l])&(t==t[l]))|((f==t[l])&(t==f[l]))
    Yp=Y.copy();import free;bc=free.BC(nm)
    for q in np.where(same)[0]:
        y=g['y'][q];tp=abs(g['tap'][q])**2;Yp[f[q],f[q]]-=(y+bc[q])/tp;Yp[t[q],t[q]]-=y+bc[q];Yp[f[q],t[q]]-=g['Yft'][q];Yp[t[q],f[q]]-=g['Ytf'][q]
    import scipy.sparse as sp
    if sp.csgraph.connected_components(sp.csr_matrix(abs(Yp)>1e-9))[0]>1: return None
    try: Z=np.linalg.inv(Yp)[np.ix_(gb,gb)];Z0=np.linalg.inv(Y)[np.ix_(gb,gb)]
    except Exception: return None
    if abs(Z).max()>1e4: return None
    ng=len(gb);Im=IM*S;m=P.DROOP*P.W0/S;I0=np.linalg.solve(np.diag(1j*x)+Z0,E);P0=(E*np.conj(I0)).real
    rng=np.random.default_rng(seed);cap=IM*S*abs(E);hi=m*(P0+cap if sym else P0);lo=m*(P0-cap)
    h=np.where(rng.random(ng)<.5,hi,lo);e=1-np.exp(-tc/P.TAU);p=h*(tc-P.TAU*e);u=h*e;st=dict(l=np.ones(ng),bad=0)
    def rhs(t,y):
        I,st['l'],ok=cur(Z,x,E*np.exp(1j*y[:ng]),Im,st['l']);st['bad']+=not ok
        V=Z@I;pw=(V*np.conj(I)).real
        return np.r_[y[ng:],(m*(P0-pw)-y[ng:])/P.TAU]
    s=solve_ivp(rhs,(0,20),np.r_[p,u],method='LSODA',rtol=1e-6,atol=1e-8,max_step=.05)
    X=np.vstack([s.y[:ng],s.y[:ng]+2*P.TAU*s.y[ng:]]);v=s.y[ng:,-1]
    I,lam,_=cur(Z,x,E*np.exp(1j*s.y[:ng,-1]),Im,np.ones(ng))
    return np.degrees(np.ptp(X[:,0])),np.degrees(np.ptp(X[:,-1])),np.ptp(v),lam.min(),st['bad'],abs(Z@I).min()
if __name__=='__main__':
    nm=sys.argv[1];g=mk(nm)[0];L=len(g['f']);rng=np.random.default_rng(0)
    with Pool(4) as p:
        for IM,tc,sym in((1.2,.1,1),(1.2,.1,0),(1.2,.2,0)):
            R=[q for q in p.map(run,[(nm,int(rng.integers(L)),IM,tc,k,sym) for k in range(40)]) if q];A=np.array(R)
            c=(A[:,2]<1e-2)&(A[:,3]>.999);print(nm,'Imax',IM,'tc',tc,'sym',sym,'runs',len(A),'back to normal',c.sum(),'sync but limited',((A[:,2]<1e-2)&~c).sum(),'not sync',(A[:,2]>=1e-2).sum(),'start spread max',A[:,0].max().round(),'worst lam',A[:,3].min().round(2),'fixedpoint fails',(A[:,4]>0).sum(),'minV',A[:,5].min().round(2),flush=True)
