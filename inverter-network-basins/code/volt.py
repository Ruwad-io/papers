import sys,numpy as np,scipy.sparse as sp,scipy.sparse.linalg as sl
from grid import prep; from kron import build; import params as P
def model(nm):
    g=prep(nm);n=g['n'];gb,S,x,E,Sg=build(g,P.X,P.LOAD);ng=len(gb);Sd=g['Sd'].copy();rest=np.setdiff1d(np.where(g['hasg'])[0],gb);Sd[rest]-=g['Sg'][rest]
    yl=np.conj(Sd)/abs(g['V'])**2;yc=1/(1j*x);lu=sl.splu((g['Y']+sp.diags(yl)+sp.csr_matrix((yc,(gb,gb)),(n,n))).tocsc())
    B=np.zeros((n,ng),complex);B[gb,range(ng)]=-yc;Yr=np.diag(yc)-B.T@lu.solve(B)
    W=E[:,None]*np.conj(Yr*E[None]);return W,S,E
def check(W,S,E,R,tau,droop,nq,fix=None):
    ng=len(S);a=np.arctan2(W.real,-W.imag);c=abs(W);gi=np.diag(W).real;b=np.diag(W).imag;np.fill_diagonal(c,0);np.fill_diagonal(a,0)   # Q_ii=E^2(-B)=Im W_ii
    A=abs(a);m=droop*P.W0/S;w=m[:,None]*c;nu=nq/S/abs(E)   # E(pu) drop per pu Q on own rating
    Pst=gi+(c*np.sin(a)).sum(1);q=1/(2*tau);rho=0.;e1=0.
    for _ in range(200):
        D=R*(1+e1)*(1+1e-6); 
        pos=2*A+D<np.pi; sl_=np.where(pos,2*np.cos(A+D/2)*np.sin(D/2)/D,0)
        end=A+D; avg=(np.cos(A)-np.cos(end))/D; Cb=np.where((A<np.pi/2)&((end<=np.pi/2)|(np.sin(end)>=avg)),avg,1.)
        eps=rho*R; 
        den=1+nu*(b*(2-eps)-(2+eps)*c.sum(1)); 
        if (den<=0).any() or eps>.5: return None
        rho2=(nu*(c*Cb).sum(1)*(1+e1)/den).max()*(1+1e-6)
        if fix is not None:
            if rho2>fix or fix*R>.5: return None
            rho2=fix
        H=abs(Pst+gi)+(c*abs(np.sin(a))).sum(1)+eps*(abs(gi)+(c*abs(np.sin(a))).sum(1))
        bad=(w*np.where(pos,0,np.maximum(0,-np.cos(np.minimum(A+D,np.pi))))).sum(1)*(1+eps)**2*(1+e1)
        dist=2*(m*H*rho2+bad); e12=dist.max()/q*(1+1e-6)
        if abs(rho2-rho)+abs(e12-e1)<1e-12: break
        rho,e1=rho2,e12
        if e1>1: return None
    ws=2*w*(1-eps)**2*sl_; dg=q-2*(1+eps)**2*w.sum(1)
    if (dg<0).any(): return None
    np.fill_diagonal(ws,dg)
    marg=min(((1+2*e1)*np.minimum(ws[i][None],ws[i+1:]).sum(1)-2*q*e1-dist[i]-dist[i+1:]).min() for i in range(ng-1))
    return marg,rho,e1
def best(W,S,E,tau,droop,nq):
    lo=0.;hi=3.1;
    f=lambda R:(lambda z:z is not None and z[0]>0)(check(W,S,E,R,tau,droop,nq))
    if not f(1e-3): return 0
    for _ in range(12):
        q=(lo+hi)/2
        if f(q): lo=q
        else: hi=q
    return lo
def bestrho(W,S,E,R,tau,droop,nq):
    "largest rho for a given R (float proposal)"
    z=check(W,S,E,R,tau,droop,nq)
    if z is None or not z[0]>0: return None
    lo=z[1];hi=.5/R;g=lambda q:(lambda z:z is not None and z[0]>0)(check(W,S,E,R,tau,droop,nq,q))
    for _ in range(14):
        q=(lo+hi)/2
        if g(q): lo=q
        else: hi=q
    return lo
if __name__=='__main__':
    for nm in sys.argv[1:]:
        W,S,E=model(nm)
        print(f"{nm:16s} n={len(S)} R(deg):",{(nq):round(float(np.degrees(best(W,S,E,.008,.01,nq))),1) for nq in(0,1e-4,1e-3,.005,.01,.02,.05)},flush=True)
