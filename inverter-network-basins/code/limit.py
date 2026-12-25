"""Short circuit cleared by opening a corridor, Model S, circular current limiter (limit IM pu) during and after the fault.
Derived from nminus1.py: same existence proof; then certified clearing time.

Original header: N-1 line trips, structure-preserving model. For each trip: float Newton proposes the post-trip synchronous state,
Arb proves existence nearby (M-matrix + Brouwer) and that the pre-trip state lies in its certified basin."""
import sys,json,time,numpy as np,scipy.sparse as sp,scipy.sparse.linalg as sl
from multiprocessing import Pool
from flint import arb,ctx
import params as P
ctx.prec=80
def setup(nm):
    global Slim,X_,KB,gself,N,ng,i0,j0,Y0,mag,th,D,nb,NM,TAU,K,mm
    d=json.load(open(f'res/{nm}.json'));f=float.fromhex
    V=np.array([complex(f(a),f(b)) for a,b in d['V']]);nb=len(V);G=d['gfm'];ng=len(G);N=nb+ng
    E=np.array([complex(f(a),f(b)) for _,a,b,_,_ in G]);k=np.array([g[0] for g in G]);x=np.array([f(g[3]) for g in G]);mm=np.array([f(g[4]) for g in G])
    e=d['edges'];i=np.array([q[0] for q in e]);j=np.array([q[1] for q in e]);y=np.array([complex(f(q[2]),f(q[3])) for q in e])
    gi=nb+np.arange(ng);i0=np.r_[i,k,gi];j0=np.r_[j,gi,k];Y0=np.r_[y,1j/x,1j/x]     # off-diagonal Y=-1/(jx)=j/x
    Slim=P.DROOP*P.W0/mm;X_=x;KB=k
    U=np.r_[V,E];mag=abs(U);th=np.angle(U)
    # droop slopes 1/m ; loads: frequency sensitivity 1 % of the load per 1 % frequency, load floored at 0.01 pu
    p=np.r_[[f(q) for q in d['load']],np.zeros(ng)]
    gself=[None if q is None else f(q) for q in d['selfg']]+[None]*(2*ng)
    D=np.maximum(p,0.01)/P.W0; D[nb:]=1/mm; NM=nm
def flows(t,c,phi,i,j): return c*np.sin(t[i]-t[j]+phi)
def one(e):
    for eps in (3e-6,2e-5,4e-5,8e-5):
        q=one_(e,eps)
        if q[1] not in('existence test','M-matrix test'): break
    return q
def one_(e,eps):
    a,b=i0[e],j0[e]
    keep=~(((i0==a)&(j0==b))|((i0==b)&(j0==a))); i,j=i0[keep],j0[keep]
    nc,_=sp.csgraph.connected_components(sp.csr_matrix((np.ones(len(i)),(i,j)),(N,N)))
    if nc>1: return e,'island',0,0
    c0=mag[i0]*mag[j0]*abs(Y0); ph0=np.arctan2(Y0.real,-Y0.imag)*0+np.angle(np.conj(Y0))+np.pi/2
    c,ph=c0[keep],ph0[keep]
    # set points: the pre-trip state is the exact synchronous state (Omega=0); self terms of the tripped line V^2 g removed
    gl=np.zeros(N); gl[a]=gself[e]; er=np.where((i0==b)&(j0==a))[0][0]; gl[b]=gself[er]   # self conductance of the opened corridor at each end
    inj0=np.bincount(i0,flows(th,c0,ph0,i0,j0),N); inj=inj0+mag**2*gl
    t=th.copy();Om=0.;r=nb
    free=np.r_[0:r,r+1:N]
    for it in range(12):
        F=inj-np.bincount(i,flows(t,c,ph,i,j),N)-D*Om
        if it and abs(F).max()<1e-13: break
        w=c*np.cos(t[i]-t[j]+ph)
        L=sp.csc_matrix((np.r_[-w,np.bincount(i,w,N)],(np.r_[i,range(N)],np.r_[j,range(N)])),(N,N))
        J=sp.hstack([L[:,free],sp.csc_matrix(D[:,None])]).tocsc()
        dx=sl.spsolve(J,F)
        if not np.isfinite(dx).all() or abs(dx).max()>50: return e,'no equilibrium found',0,0
        t[free]+=dx[:-1];Om+=dx[-1]
    if abs(F).max()>1e-9: return e,'no equilibrium found',0,0
    ang=t[i]-t[j]+ph
    if abs(ang).max()>=np.pi/2-1e-3: return e,'angle>90',0,0
    w=c*np.cos(ang);L=sp.csc_matrix((np.r_[-w,np.bincount(i,w,N)],(np.r_[i,range(N)],np.r_[j,range(N)])),(N,N))
    rhs=abs(F)+D*(abs(F)/D).max(); rhs=np.maximum(rhs/rhs.max(),1e-3); v=np.zeros(N);v[free]=sl.spsolve(L[free][:,free].tocsc(),rhs[free])
    # --- rigorous part (Arb) ---
    pi=arb.pi();T=[arb(q) for q in t];Oa=arb(Om)
    C=[arb(q) for q in c];PH=[arb(q) for q in ph]
    res=[arb(inj_) for inj_ in np.zeros(N)]
    # injections recomputed in Arb from the exact data
    T0=[arb(q) for q in th]
    for ii,jj,cc,pp in zip(i0.tolist(),j0.tolist(),c0.tolist(),ph0.tolist()): res[ii]+=arb(cc)*(T0[ii]-T0[jj]+arb(pp)).sin()
    for q in (a,b): res[q]+=arb(mag[q])**2*arb(gl[q])
    s=[arb(0)]*N; amax=arb(0); rad=arb(0,2*eps)
    for ii,jj,cc,pp in zip(i.tolist(),j.tolist(),C,PH):
        A=T[ii]-T[jj]+pp; res[ii]-=cc*A.sin(); A=A+rad; amax=amax.max(abs(A)); s[ii]=s[ii]+cc*A.cos()*(arb(v[ii])-arb(v[jj]))
    if not amax<pi/2: return e,'angle>90',0,0
    res=[abs(q-arb(z)*Oa) for q,z in zip(res,D.tolist())]
    eta=arb(0)
    for q,z in zip(res,D.tolist()): eta=eta.max(q/arb(z))
    qmax=arb(0)
    for q in range(N):
        if q==r: continue
        if not(s[q]>0 and v[q]>0): return e,'M-matrix test',0,0
        qmax=qmax.max((res[q]+arb(D[q])*eta)/s[q])
    if not qmax*arb(v.max())<=eps: return e,'existence test',float(qmax),float(v.max())
    sg=arb(P.SIGMA_NUM)/arb(P.SIGMA_DEN);tau=arb(P.TAU);kt=(sg*sg+sg)*tau;OmA=Oa+arb(0,1)*eta
    r0=pi-2*amax;out=[]
    data=[]
    for q in range(ng):
        E_=arb(mag[nb+q]);V_=arb(mag[KB[q]]);x_=arb(X_[q]);de=abs(T[nb+q]-T[KB[q]]+rad);P0q=E_*V_*T0[nb+q].__sub__(T0[KB[q]]).sin()/x_
        data.append((E_,V_,x_,de,P0q))
    for IM,sym in IMS:
        rr=r0;bad=None;lo=[];hi=[]
        for q,(E_,V_,x_,de,P0q) in enumerate(data):
            I=arb(IM)*arb(Slim[q]);dmax=de.upper()
            if not E_*E_+V_*V_-2*E_*V_*dmax.cos()<(I*x_)**2: bad='limited at equilibrium';break
            if not E_*E_+V_*V_-2*E_*V_*(T0[nb+q]-T0[KB[q]]).cos()<(I*x_)**2: bad='limited before the fault';break
            Ps=E_*V_*dmax.sin()/x_;K_=(I*E_*V_)**2;p2=Ps*Ps
            # K(1-u^2)-p2(E^2+V^2-2EVu)=0, smaller root
            B_=p2*E_*V_;disc=B_*B_+K_*(K_-p2*(E_*E_+V_*V_));u1=(B_-disc.sqrt())/K_
            if not (disc>0 and u1.is_finite() and u1<1): bad='limiter root';break
            uu=arb(u1.upper());ac=arb((uu.acos() if uu>-1 else pi).lower())      # lower bound: acos is decreasing
            rr=rr.min(ac-dmax)
            cap=I*E_
            if not abs(P0q)<=cap: bad='power';break
            m_=arb(mm[q]);lo.append(m_*(P0q-cap));hi.append(m_*(P0q+cap) if sym else m_*P0q)
        if bad: out.append(-1.);continue
        psi=[T0[nb+q]-T[nb+q] for q in range(ng)]
        def f(tc):
            e_=1-(-arb(tc)/tau).exp();A1=arb(tc)-sg*sg*tau*e_;A2=arb(tc)+sg*tau*e_;h_=None
            for q in range(ng):
                for u,l in((psi[q]+hi[q]*A1,psi[q]+lo[q]*A1),(psi[q]+hi[q]*A2-kt*OmA,psi[q]+lo[q]*A2-kt*OmA)):
                    if h_ is None: h_,l_=u,l
                    else: h_=h_.max(u);l_=l_.min(l)
            return bool(h_-l_+2*arb(eps)<rr)
        if not f(0.): out.append(0.);continue
        x0,x1=0.,2.
        for _ in range(11):
            z=(x0+x1)/2
            if f(z): x0=z
            else: x1=z
        out.append(x0)
    return e,'certified',float(r0.lower())*57.29577,float(rr.lower())*57.29577,out
# current limit (pu); True: power during the fault in [-Imax E, Imax E], False: in [0, Imax E]
# Condition (C) is the one checked by judge.py: a trip does not change the only edge of an inverter.
IMS=(('1.2',False),('1.2',True),('1.5',True),('2',True))
if __name__=='__main__':
    nm=sys.argv[1];setup(nm);U=[e for e in range(len(i0)) if i0[e]<j0[e]<nb and gself[e] is not None];t=time.time()
    with Pool(4,initializer=setup,initargs=(nm,)) as pool: R=pool.map(one,U,chunksize=8)
    from collections import Counter
    A=np.array([r[4] for r in R if r[1]=='certified'])
    print(nm,'corridors',len(R),dict(Counter(r[1] for r in R)))
    for k,IM in enumerate(IMS):
        a=A[:,k];print('  Imax',IM,'t>=.15',(a>=.15).sum(),'>=.1',(a>=.1).sum(),'median',np.median(a).round(4),'min',a.min().round(4),'zero',(a==0).sum(),'limited at eq',(a<0).sum())
    print('  median r lines',np.median([r[2] for r in R if r[1]=='certified']),'r with limiter',np.median([r[3] for r in R if r[1]=='certified']),f'{time.time()-t:.0f}s',flush=True)
    json.dump([[int(r[0]),int(i0[r[0]]),int(j0[r[0]])]+list(r[1:]) for r in R],open(f'res/lim_{nm}.json','w'))
