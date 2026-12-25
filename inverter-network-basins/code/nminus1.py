"""N-1 line trips, structure-preserving model. For each trip: float Newton proposes the post-trip synchronous state,
Arb proves existence nearby (M-matrix + Brouwer) and that the pre-trip state lies in its certified basin."""
import sys,json,time,numpy as np,scipy.sparse as sp,scipy.sparse.linalg as sl
from multiprocessing import Pool
from flint import arb,ctx
import params as P
ctx.prec=80
def setup(nm):
    global gself,N,ng,i0,j0,Y0,mag,th,D,nb,NM,TAU,K,mm
    d=json.load(open(f'res/{nm}.json'));f=float.fromhex
    V=np.array([complex(f(a),f(b)) for a,b in d['V']]);nb=len(V);G=d['gfm'];ng=len(G);N=nb+ng
    E=np.array([complex(f(a),f(b)) for _,a,b,_,_ in G]);k=np.array([g[0] for g in G]);x=np.array([f(g[3]) for g in G]);mm=np.array([f(g[4]) for g in G])
    e=d['edges'];i=np.array([q[0] for q in e]);j=np.array([q[1] for q in e]);y=np.array([complex(f(q[2]),f(q[3])) for q in e])
    gi=nb+np.arange(ng);i0=np.r_[i,k,gi];j0=np.r_[j,gi,k];Y0=np.r_[y,1j/x,1j/x]     # off-diagonal Y=-1/(jx)=j/x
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
    # spread of the pre-trip state seen from the post-trip one; z = psi + k tau (0-Omega), k=sigma^2+sigma
    sg=P.SIGMA_NUM/P.SIGMA_DEN;kt=arb((sg*sg+sg)*P.TAU);dz=-kt*(Oa+arb(0,1)*eta)
    psi=[x-y for x,y in zip(T0,T)];hi=psi[0];lo=psi[0]
    for q,x in enumerate(psi):
        hi=hi.max(x);lo=lo.min(x)
        if q>=nb: hi=hi.max(x+dz);lo=lo.min(x+dz)
    Dd=hi-lo+2*arb(eps); R=pi-2*amax
    return e,('certified' if Dd<R else 'outside basin'),float(Dd.mid())*57.29578,float(R.mid())*57.29578
if __name__=='__main__':
    nm=sys.argv[1];setup(nm);U=[e for e in range(len(i0)) if i0[e]<j0[e]<nb and gself[e] is not None]
    if len(sys.argv)>2: U=U[:int(sys.argv[2])]
    t=time.time()
    with Pool(4,initializer=setup,initargs=(nm,)) as pool: R=pool.map(one,U,chunksize=8)
    from collections import Counter
    c=Counter(r[1] for r in R);ok=[r for r in R if r[1]=='certified'];n1=len(R)-c['island']
    print(f"{nm:16s} lines {len(R)} islanding {c['island']} tested {n1} certified {len(ok)} ({100*len(ok)/max(n1,1):.2f}%) other {dict((k,v) for k,v in c.items() if k not in('certified','island'))} worst D/r {max([r[2]/r[3] for r in ok] or [0]):.3f} min r {min([r[3] for r in ok] or [0]):.1f} {time.time()-t:.0f}s",flush=True)
    json.dump([[int(r[0]),int(i0[r[0]]),int(j0[r[0]])]+list(r[1:]) for r in R],open(f'res/n1_{nm}.json','w'))
