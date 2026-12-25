import sys,numpy as np,scipy.sparse as sp,scipy.sparse.linalg as sl
from grid import prep; from kron import build; import params as P
for nm in sys.argv[1:]:
    g=prep(nm);n=g['n'];gb,S,x,E,Sg=build(g,P.X,P.LOAD);ng=len(gb);Sd=g['Sd'].copy();rest=np.setdiff1d(np.where(g['hasg'])[0],gb);Sd[rest]-=g['Sg'][rest]
    yl=np.conj(Sd)/abs(g['V'])**2;yc=1/(1j*x);lu=sl.splu((g['Y']+sp.diags(yl)+sp.csr_matrix((yc,(gb,gb)),(n,n))).tocsc())
    B=np.zeros((n,ng),complex);B[gb,range(ng)]=-yc;Yr=np.diag(yc)-B.T@lu.solve(B)
    W=E[:,None]*np.conj(Yr*E[None]);a=np.arctan2(W.real,-W.imag);c=abs(W);np.fill_diagonal(c,0);np.fill_diagonal(a,0);m=P.DROOP*P.W0/S;w=m[:,None]*c
    # good pairs: |a|<=amax ; R=spread radius
    for R in np.radians([10,30,60,90]):
        A=abs(a);good=A<(np.pi-R)/2-.02
        s=np.where(good,2*np.cos(A+R/2)*np.sin(R/2)/R,0);ws=w*s
        q=1/(2*P.TAU)/2-w.sum(1)   # slack q/k - sum w
        np.fill_diagonal(ws,np.maximum(q,0))
        kap=min(np.minimum(ws[i][None],ws[i+1:]).sum(1).min() for i in range(ng-1))
        bad=(w*(~good)).sum(1).max()*np.where(R>0,1,1)
        # worst |s| on bad pairs
        print(f"{nm:16s} n={ng} R={np.degrees(R):3.0f} 2kappa={2*kap:.3e}  bad weight={bad:.3e}  slack min={q.min():.1f} rowsum max={w.sum(1).max():.1f} need 6*2*bad*|s|<2kappa ratio={12*bad/max(2*kap,1e-300):.2e}",flush=True)
