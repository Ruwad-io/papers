import sys, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
from grid import prep
def build(g,X=0.15,load=0.8):
    """append GFM internal node behind X (own base) at each gen bus; rating from Pmax or P/load"""
    g['Pmax']=np.where(np.isfinite(g['Pmax'])&(g['Pmax']<1e3),g['Pmax'],0)
    gb=np.where(g['hasg']&((g['Pmax']>1e-6)|(g['Sg'].real>1e-6)))[0]; Sg=g['Sg'][gb]
    S=np.maximum(np.maximum(g['Pmax'][gb],abs(Sg)/load),0.0); x=X/S
    V=g['V'][gb]; I=np.conj(Sg/V); E=V+1j*x*I
    return gb,S,x,E,Sg
if __name__=='__main__':
  for nm in sys.argv[1:]:
    g=prep(nm);n=g['n'];gb,S,x,E,Sg=build(g);ng=len(gb)
    rest=np.where(g['hasg'])[0]; rest=np.setdiff1d(rest,gb) # gens w/o rating => as load
    Sd=g['Sd'].copy(); Sd[rest]-=g['Sg'][rest]
    yl=np.conj(Sd)/abs(g['V'])**2
    yc=1/(1j*x)
    Ybb=(g['Y']+sp.diags(yl)+sp.csr_matrix((yc,(gb,gb)),(n,n))).tocsc()
    lu=sl.splu(Ybb); B=np.zeros((n,ng),complex);B[gb,range(ng)]=-yc
    Z=lu.solve(B); Yr=np.diag(yc)-(B.T@Z)
    W=E[:,None]*np.conj(Yr*E[None,:]); a=np.degrees(np.arctan2(W.real,-W.imag)); c=abs(W); np.fill_diagonal(a,0);np.fill_diagonal(c,0)
    err=abs((E*np.conj(Yr@E)).real-Sg.real).max()
    bad=(abs(a)>=90); 
    print(f"{nm:16s} ng={ng} err={err:.1e} amax={abs(a).max():.1f} bad pairs={bad.sum()}/{ng*(ng-1)} worst bad weight share={((c*bad).sum(1)/c.sum(1)).max():.2e} phi pct50={np.median(abs(a[~np.eye(ng,dtype=bool)])):.1f}")
