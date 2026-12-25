"""Three-phase faults, Kron-reduced model with constant-impedance loads. Fault at bus b, cleared at t_c by opening line (b,k).
Certified lower bounds on the clearing time (Arb) versus simulated critical clearing time (float RK4)."""
import sys,json,time,numpy as np
from multiprocessing import Pool
from flint import acb,acb_mat,arb,arb_mat,ctx
from grid import prep; from kron import build; import params as P
ctx.prec=120
def setup(nm):
    global g,n,ng,gb,S,x,E,yl,Ybus,m,kt,Y0,Ea,mA,P0,Pcap
    g=prep(nm);n=g['n'];gb,S,x,E,Sg=build(g,P.X,P.LOAD);ng=len(gb)
    assert g['ok'];Sd=g['Sd'].copy();rest=np.setdiff1d(np.where(g['hasg'])[0],gb);Sd[rest]-=g['Sg'][rest]   # unrated units: constant admittance
    yl=np.conj(Sd)/abs(g['V'])**2; m=P.DROOP*P.W0/S
    Ybus=g['Y'].toarray()+np.diag(yl); Ybus[gb,gb]+=1/(1j*x)
    Ea=[acb(float(e.real),float(e.imag)) for e in E];mA=[arb(float(q)) for q in m]
    Pcap=[arb(1.2)*arb(float(s))*e.abs_upper() for s,e in zip(S,Ea)]      # current limit 1.2 pu, any limiter
    Y0=kron(Ybus);P0=powers(Y0)[0]
def kron(Yb):
    N=len(Yb);A=acb_mat(N,N,[acb(float(z.real),float(z.imag)) for z in Yb.ravel()])
    B=acb_mat(N,ng); yc=[1/(acb(0,1)*arb(float(q))) for q in x]
    for k in range(ng): B[int(gb[k]),k]=-yc[k]
    Z=A.solve(B); return [[(yc[i] if i==j else acb(0))+yc[i]*Z[int(gb[i]),j] for j in range(ng)] for i in range(ng)]
def powers(Y):
    W=[[Ea[i]*(Y[i][j]*Ea[j]).conjugate() for j in range(ng)] for i in range(ng)]
    return [sum((w.real for w in r),arb(0)) for r in W],W
def fl(z): return float(z.mid())
def one(job):
    b,l=job; Yb=Ybus.copy(); f,t=g['f'][l],g['t'][l]
    # post-fault network: line l open
    yy=g['y'][l]; tap=g['tap'][l]; Yff=(yy+BC[l])/abs(tap)**2; Ytt=yy+BC[l]
    Yp=Yb.copy();Yp[f,f]-=Yff;Yp[t,t]-=Ytt;Yp[f,t]-=g['Yft'][l];Yp[t,f]-=g['Ytf'][l]
    keep=np.array([q for q in range(n) if q!=b])
    try: Yq=kron(Yp)
    except ZeroDivisionError: return [int(b),int(l),'island']
    import scipy.sparse as sp
    M=abs(Yp)>1e-9; 
    if sp.csgraph.connected_components(sp.csr_matrix(M))[0]>1: return [int(b),int(l),'island']
    Wq=powers(Yq)[1]; Yn=np.array([[complex(fl(z.real),fl(z.imag)) for z in r] for r in Wq]);np.fill_diagonal(Yn,0)
    c=abs(Yn);a0=np.arctan2(Yn.real,-Yn.imag);np.fill_diagonal(a0,0)
    P0f=np.array([fl(q) for q in P0]);gii=np.array([fl(Wq[i][i].real) for i in range(ng)])
    th=np.zeros(ng);Om=0.
    for _ in range(15):
        A=a0+th[:,None]-th[None];F=P0f-gii-(c*np.sin(A)).sum(1)-Om/m
        if abs(F).max()<1e-13 and _: break
        w=c*np.cos(A);L=np.diag(w.sum(1))-w;J=np.c_[L[:,1:],1/m];d=np.linalg.solve(J,F);th[1:]+=d[:-1];Om+=d[-1]
        if abs(th).max()>20: return [int(b),int(l),'no equilibrium']
    if abs(F).max()>1e-9: return [int(b),int(l),'no equilibrium']
    # rigorous existence + margin
    w=c*np.cos(a0+th[:,None]-th[None]);L=np.diag(w.sum(1))-w;D=1/m
    rhs=abs(F)+D*(abs(F)/D).max();rhs=np.maximum(rhs/max(rhs.max(),1e-300),1e-3);v=np.zeros(ng);v[1:]=np.linalg.solve(L[1:,1:],rhs[1:])
    eps=1e-6;T=[arb(q) for q in th];rad=arb(0,2*eps);amax=arb(0);res=[P0[i]-Wq[i][i].real-arb(Om)/mA[i] for i in range(ng)];s=[arb(0)]*ng
    for i in range(ng):
        for j in range(ng):
            if i==j: continue
            W=Wq[i][j];R0,I0=W.real,-W.imag;A=T[i]-T[j]
            res[i]-=R0*A.cos()+I0*A.sin()                          # c sin(a0+A)
            A=A+rad;co=I0*A.cos()-R0*A.sin();si=R0*A.cos()+I0*A.sin() # c cos, c sin
            if not co>0: return [int(b),int(l),'angle>90']
            amax=amax.max(abs((si/co).atan()));s[i]=s[i]+co*(arb(v[i])-arb(v[j]))
    eta=arb(0)
    for i in range(ng): eta=eta.max(abs(res[i])*mA[i])
    q=arb(0)
    for i in range(1,ng):
        if not s[i]>0: return [int(b),int(l),'M-matrix']
        q=q.max((abs(res[i])+eta/mA[i])/s[i])
    if not q*arb(v.max())<=eps: return [int(b),int(l),'existence']
    r=arb.pi()-2*amax
    # condition (C) on post-fault network
    sg=P.SIGMA_NUM/P.SIGMA_DEN
    for i in range(ng):
        d=mA[i]*sum((abs(Wq[i][j]) for j in range(ng) if j!=i),arb(0))
        if not arb(P.TAU)*d*arb(1+sg)**2<=1: return [int(b),int(l),'filter']
    tau=arb(P.TAU);kt=(sg*sg+sg)*tau; off=[-q for q in T]; OmA=arb(Om)+arb(0,1)*eta
    # fault-on network
    Yf=Yb[np.ix_(keep,keep)]; 
    if b in set(gb): pass
    pos={q:i for i,q in enumerate(keep)}
    A=acb_mat(n-1,n-1,[acb(float(z.real),float(z.imag)) for z in Yf.ravel()]);yc=[1/(acb(0,1)*arb(float(q))) for q in x];B=acb_mat(n-1,ng)
    for k in range(ng):
        if gb[k]!=b: B[pos[gb[k]],k]=-yc[k]
    Z=A.solve(B);YF=[[(yc[i] if i==j else acb(0))+(yc[i]*Z[pos[gb[i]],j] if gb[i]!=b else acb(0)) for j in range(ng)] for i in range(ng)]
    WF=powers(YF)[1]; WFn=np.array([[complex(fl(z.real),fl(z.imag)) for z in r_] for r_ in WF]);
    def spread(tc,lo,hi):   # lo,hi: bounds on m(P*-P^F)
        e=1-(-arb(tc)/tau).exp();A1=arb(tc)-sg*sg*tau*e;A2=arb(tc)+sg*tau*e
        U=None;Lw=None
        for i in range(ng):
            for u in (off[i]+hi[i]*A1,off[i]+hi[i]*A2-kt*OmA): U=u if U is None else U.max(u)
            for u in (off[i]+lo[i]*A1,off[i]+lo[i]*A2-kt*OmA): Lw=u if Lw is None else Lw.min(u)
        return U-Lw+2*arb(eps)
    lou=[mA[i]*(P0[i]-Pcap[i]) for i in range(ng)];hiu=[mA[i]*P0[i] for i in range(ng)]
    def net(tc):
        """a priori enclosure of the fault-on power over [0,tc] by a verified fixed point (interval bootstrap)"""
        cF=abs(WFn);aF=np.arctan2(WFn.real,-WFn.imag);gF=np.diag(WFn).real;cF=cF.copy();np.fill_diagonal(cF,0)
        lo=np.zeros(ng);hi=np.zeros(ng);m_=m
        def rng(lo,hi):
            # A1 is increasing in t so displacements over [0,tc] lie in [min(0,lo A1),max(0,hi A1)]
            A1=tc-sg*sg*P.TAU*(1-np.exp(-tc/P.TAU));u=np.maximum(0,hi*A1);l_=np.minimum(0,lo*A1)
            a=aF+l_[:,None]-u[None];b_=aF+u[:,None]-l_[None]
            has=lambda q:np.floor((b_-q)/(2*np.pi))>=np.ceil((a-q)/(2*np.pi))
            smx=np.where(has(np.pi/2),1,np.maximum(np.sin(a),np.sin(b_)));smn=np.where(has(-np.pi/2),-1,np.minimum(np.sin(a),np.sin(b_)))
            return m_*(P0f-gF-(cF*smx).sum(1)),m_*(P0f-gF-(cF*smn).sum(1))
        # start from an inflated guess and look for a self-consistent box; float with 1e-9 outward margin
        for _ in range(60):
            l2,h2=rng(lo,hi)
            if (l2-1e-9>=lo).all() and (h2+1e-9<=hi).all(): return [arb(float(q)) for q in lo],[arb(float(q)) for q in hi]
            lo=np.minimum(lo,l2-1e-3-.02*abs(l2));hi=np.maximum(hi,h2+1e-3+.02*abs(h2))
        return None
    def best(f):
        a,b_=0.,4.
        if not f(0.): return 0.
        for _ in range(11):
            q=(a+b_)/2
            if f(q): a=q
            else: b_=q
        return a
    t_any=best(lambda q:bool(spread(q,lou,hiu)<r))
    def fn(q):
        z=net(q); return z is not None and bool(spread(q,*z)<r)
    t_net=t_any
    # limiter also allowed after clearing: it must never act.  |I_i| <= |I_i*| + 2 sin(D/2) sum_{j!=i}|Y_ij E_j| <= Imax S_i
    rotE=[Ea[j]*acb(T[j].cos(),T[j].sin()) for j in range(ng)];box=2*(arb(eps)).sin()   # equilibrium known within eps
    Is=[];Js=[]
    for i in range(ng):
        J_=sum((abs(Yq[i][j]*Ea[j]) for j in range(ng) if j!=i),arb(0));Is.append(abs(sum((Yq[i][j]*rotE[j] for j in range(ng)),acb(0)))+box*J_);Js.append(J_)
    def lim(Im):
        hh=[mA[i]*P0[i] for i in range(ng)];ll=[mA[i]*(P0[i]-arb(Im)*arb(float(S[i]))*abs(Ea[i])) for i in range(ng)]
        def f(q):
            Dq=spread(q,ll,hh)
            return bool(Dq<r) and bool(Dq<arb.pi()) and all(bool(Is[i]+2*(Dq/2).sin()*Js[i]<=arb(Im)*arb(float(S[i]))) for i in range(ng))
        return best(f)
    tI=[lim(z) for z in ('1.2','1.5','2','3')]
    # simulation
    cF=abs(WFn);aF=np.arctan2(WFn.real,-WFn.imag);Wp=Yn
    KF=(WFn.real,-WFn.imag);KP=(np.array([[fl(z.real) for z in r_] for r_ in Wq]),np.array([[-fl(z.imag) for z in r_] for r_ in Wq]))
    def pw(K,t):
        C,Sn=np.cos(t),np.sin(t); # re cos(ti-tj)+im sin(ti-tj)
        return C*(K[0]@C)+Sn*(K[0]@Sn)+Sn*(K[1]@C)-C*(K[1]@Sn)
    def step(K,t,u,h):
        f=lambda t,u:(u,(m*(P0f-pw(K,t))-u)/P.TAU)
        a1=f(t,u);a2=f(t+h/2*a1[0],u+h/2*a1[1]);a3=f(t+h/2*a2[0],u+h/2*a2[1]);a4=f(t+h*a3[0],u+h*a3[1])
        return t+h/6*(a1[0]+2*a2[0]+2*a3[0]+a4[0]),u+h/6*(a1[1]+2*a2[1]+2*a3[1]+a4[1])
    h=.004;st=[(np.zeros(ng),np.zeros(ng))]
    while len(st)*h<4: st.append(step(KF,*st[-1],h))
    def back(k):
        t,u=st[k]
        for q in range(750):
            t,u=step(KP,t,u,h)
            if q%25==0:
                z=t-th
                if np.ptp(z)<.3: return True
                if np.ptp(z)>12: return False
        return np.ptp(t-th)<.5
    a,b_=0,len(st)-1
    if back(b_): a=b_
    else:
        while b_-a>4:
            q=(a+b_)//2
            if back(q): a=q
            else: b_=q
    return [int(b),int(l),'ok',float(r.mid())*57.2958,t_any,t_net,a*h]+tI
def init(nm):
    global BC; setup(nm); from grid import load
    c=load(nm);b=c['bus'];b=b[b[:,1]!=4];br=c['branch'];br=br[br[:,10]>0];BC=1j*br[:,4]/2
if __name__=='__main__':
    nm=sys.argv[1];t=time.time();init(nm);J=[(b,l) for l in range(len(g['f'])) for b in (g['f'][l],g['t'][l])]
    if len(sys.argv)>2: J=J[::int(sys.argv[2])]
    with Pool(int(sys.argv[3]) if len(sys.argv)>3 else 4,initializer=init,initargs=(nm,)) as p: R=p.map(one,J,chunksize=2)
    json.dump(R,open(f'res/fault_{nm}.json','w'))
    from collections import Counter;print(nm,ng,Counter(q[2] for q in R));K=np.array([q[3:] for q in R if q[2]=='ok'])
    print('r[min,med]',K[:,0].min(),np.median(K[:,0]));
    for i,s in((1,'any limiter'),(2,'network'),(3,'simulated')): print(s,'min/med/max',K[:,i].min(),np.median(K[:,i]),K[:,i].max())
    print('with limiter after clearing 1.2/1.5/2/3 pu: median',np.median(K[:,4:],0),'min',K[:,4:].min(0),'zeros',(K[:,4:]==0).sum(0),'>=.15',(K[:,4:]>=.15).sum(0));print('>=.15',(K[:,1]>=.15).sum(),'zeros',(K[:,1]==0).sum());print('violations',(np.maximum(K[:,1]*0,K[:,2])>K[:,3]+.017).sum(),'ratio med',np.median(K[:,2]/np.maximum(K[:,3],1e-3)),f'{time.time()-t:.0f}s')
