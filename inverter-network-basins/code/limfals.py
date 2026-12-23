"""Simulate Model S with a circular current limiter from corners of the certified ball, base equilibrium."""
import sys,numpy as np,nminus1 as M,params as P
from scipy.integrate import solve_ivp
rng=np.random.default_rng(4)
import json
for nm in sys.argv[1:]:
    M.setup(nm);N,nb,ng=M.N,M.nb,M.ng;i,j,Y=M.i0,M.j0,M.Y0;mag,th=M.mag,M.th
    d=json.load(open(f'res/{nm}.json'));x=np.array([float.fromhex(g[3]) for g in d['gfm']]);k=np.array([g[0] for g in d['gfm']]);S=P.DROOP*P.W0/M.mm
    n=len(i)-2*ng;il,jl=i[:n],j[:n];c=mag[il]*mag[jl]*abs(Y[:n]);ph=np.angle(np.conj(Y[:n]))+np.pi/2
    E,V=mag[nb:],mag[k];ds=th[nb:]-th[k]
    for IM in(1.2,1.5):
        def pinv(de):
            p=E*V*np.sin(de)/x;I=np.sqrt(np.maximum(E*E+V*V-2*E*V*np.cos(de),1e-30))/x;return p*np.minimum(1,IM*S/I)
        def flow(t):
            p=np.bincount(il,c*np.sin(t[il]-t[jl]+ph),N);q=pinv(t[nb:]-t[k]);p[nb:]+=q;p-=np.bincount(k,q,N);return p
        P0=flow(th);K=IM*S*E*V;Ps=abs(E*V*np.sin(ds)/x);p2=Ps**2;B=p2*E*V;u=(B-np.sqrt(B*B+K*K*(K*K-p2*(E*E+V*V))))/(K*K)
        rl=np.arccos(np.clip(u,-1,1))-abs(ds);r=min(np.pi-2*abs(th[il]-th[jl]+ph).max(),np.pi-2*abs(ds).max(),rl.min())
        D=np.maximum(M.D[:nb],20.)     # load slopes, capped for speed
        def rhs(t,y):
            f=P0-flow(y[:N]);u=y[N:];return np.r_[f[:nb]/D,u,(M.mm*f[nb:]-u)/P.TAU]
        for sc in(.98,1.6):
            w=[];e=[];lim=0
            for _ in range(5):
                psi=rng.integers(0,2,N)*r*sc;z=rng.integers(0,2,ng)*r*sc;y=np.r_[th+psi,(z-psi[nb:])/(2*P.TAU)]
                s=solve_ivp(rhs,(0,3),y,method='LSODA',rtol=1e-8,atol=1e-10)
                ps=s.y[:N]-th[:,None];X=np.vstack([ps,ps[nb:]+2*P.TAU*s.y[N:]]);D_=np.ptp(X,0);w.append(np.diff(D_).max());e.append(D_[-1])
            print(nm,IM,'r',round(np.degrees(r),1),'scale',sc,'max increase %.1e'%max(w),'end spread %.1e'%max(e),flush=True)
