"""Circular limiters, constant-admittance loads, bus voltages FREE (Model K). For every trip: largest D (grid) such that
 P_i(psi)>P_i^eq for psi in [-D,0]^N, psi_i=0, psi!=0  and  P_i<P_i^eq on [0,D]^N, by branch and bound.
Currents I solve the variational inequality  A I - E/j in -N_C(I), A=diag(x)+Z/j, Herm(A)>=kappa diag(x):
 unique, and kappa*sum x_k|dI_k|^2 <= sum|dE_k||dI_k|  =>  |dI_i|<=sqrt(sum|dE_k|^2/x_k)/(kappa sqrt(x_i)).
Binary64, every comparison with guard G."""
import sys,time,json,numpy as np,params as P
from nov import mk
from multiprocessing import Pool
G=1e-6;MAXB=600000;EQ=1e-6
def solve(Z,x,E,Im):
    """batched: E (B,N). returns I, and a bound on the distance to the exact solution"""
    B,N=E.shape;lam=np.ones((B,N));A0=np.broadcast_to(Z,(B,N,N))
    act=np.arange(B);I=np.zeros((B,N),complex)
    for it in range(60):
        M=A0[act].copy();M[:,range(N),range(N)]+=1j*x/lam[act]
        Ia=np.linalg.solve(M,E[act][...,None])[...,0];I[act]=Ia
        l2=np.minimum(1,Im*x/np.maximum(abs(E[act]-Ia@Z.T),1e-12));d=abs(l2-lam[act]).max(1)
        lam[act]=l2 if it<30 else np.sqrt(lam[act]*l2)
        act=act[d>1e-13]
        if len(act)==0: break
    if len(act):                                   # semismooth Newton on I-Proj((E-ZI)/(jx)) for the slow ones
        Q=-Z/(1j*x)[:,None];Qr=np.block([[Q.real,-Q.imag],[Q.imag,Q.real]]);J_=I[act].copy();E_=E[act]
        for it in range(40):
            w=(E_-J_@Z.T)/(1j*x);aw=np.maximum(abs(w),1e-300);sat=aw>Im;fa=np.where(sat,Im/aw,1.);F=J_-w*fa
            if abs(F).max()<1e-13: break
            u=np.where(sat,(w/aw).real,0);v=np.where(sat,(w/aw).imag,0);n_=len(act)
            a11=fa*(1-u*u);a12=-fa*u*v;a22=fa*(1-v*v)
            T=np.empty((n_,2*N,2*N));T[:,:N]=a11[...,None]*Qr[None,:N]+a12[...,None]*Qr[None,N:];T[:,N:]=a12[...,None]*Qr[None,:N]+a22[...,None]*Qr[None,N:]
            d=np.linalg.solve(np.eye(2*N)-T,-np.concatenate([F.real,F.imag],1)[...,None])[...,0];J_=J_+d[:,:N]+1j*d[:,N:]
        w=(E_-J_@Z.T)/(1j*x);lam[act]=np.minimum(1,Im/np.maximum(abs(w),1e-300))
        M=A0[act].copy();M[:,range(N),range(N)]+=1j*x/lam[act];I[act]=np.linalg.solve(M,E_[...,None])[...,0]
    # I is the exact solution for discs of radius |I_k| where lam<1
    s=np.where(lam<1,abs(I)/Im,np.maximum(abs(I)/Im,1));dev=abs(s-1).max(1);res=abs((1j*x/lam)*I+I@Z.T-E).max(1)
    return I,dev,res
def cert(Z,x,E,Im,Peq,D,maxbox=MAXB):
    N=len(x);X=(Z/1j);H=(X+X.conj().T)/2;sx=np.sqrt(x);K=np.linalg.eigvalsh(np.eye(N)+H/np.outer(sx,sx)).min()-1e-9
    if K<=0: return None,'kappa'
    m=P.DROOP*P.W0;aE=abs(E)
    own=4*P.TAU*mI*aE*(Im+aE/(K*x))
    if own.max()>=1: return None,f'own {own.max():.3f}'
    # radius D1 on which no limiter acts and the Kron secants are positive
    Y=np.linalg.inv(np.diag(1j*x)+Z);W=E[:,None]*np.conj(Y*E[None]);a=np.arctan2(W.real,-W.imag);np.fill_diagonal(a,0);J=abs(Y*E[None]);np.fill_diagonal(J,0);J=J.sum(1)
    I0=abs(Y@E);D1=min(2*np.arcsin(np.clip((Im*(1-1e-4)-I0)/(2*J),0,1)).min(),np.pi-2*abs(a).max()-1e-3)
    if D1<=1e-3: return None,'D1'
    # crude bound for the disc-radius error: kappa sum x|d|^2 <= dev*C
    vb=abs(Z)@Im;C=(2*(aE+vb+x*Im)*Im).sum();nb=0
    for sg in(1,-1):
        for i in range(N):
            oth=[k for k in range(N) if k!=i]
            c=np.full((1,N-1),D/2);h=np.full((1,N-1),D/2)
            while len(c):
                nb+=len(c)
                if nb>maxbox: return False,f'boxes {nb}'
                psi=np.zeros((len(c),N));psi[:,oth]=-sg*c
                I,dev,res=solve(Z,x,E*np.exp(1j*psi),Im)
                if dev.max()>1e-7 or res.max()>1e-9: return False,f'solver {dev.max():.1e}'
                dE=np.zeros((len(c),N));dE[:,oth]=aE[oth]*h;dE+=aE*EQ
                r=np.sqrt((dE**2/x).sum(1))/(K*sx[i])+np.sqrt(dev*C/(K*x[i]))+1e-7
                g=sg*((E[i]*np.conj(I[:,i])).real-Peq[i])-aE[i]*r-G
                ok=(g>0)|((c+h)<=D1).all(1)
                far=~ok; 
                if far.any():
                    bad=sg*((E[i]*np.conj(I[:,i])).real-Peq[i])<=-1e-5
                    if (far&bad).any(): return False,'counterexample'
                c,h=c[far],h[far]
                if len(c)==0: break
                k=(h*aE[oth]/sx[oth]).argmax(1);R=np.arange(len(c));h2=h.copy();h2[R,k]/=2;ca=c.copy();cb=c.copy();ca[R,k]-=h2[R,k];cb[R,k]+=h2[R,k]
                c=np.r_[ca,cb];h=np.r_[h2,h2]
    return True,nb
def post(nm,l):
    g,gb,S,x,E,Y=mk(nm);f,t=g['f'],g['t'];Yp=Y.copy()
    if l>=0:
        same=((f==f[l])&(t==t[l]))|((f==t[l])&(t==f[l]))
        for q in np.where(same)[0]:
            y=g['y'][q];tp=abs(g['tap'][q])**2;ys=0
            Yp[f[q],f[q]]-=(y+BC(nm)[q])/tp;Yp[t[q],t[q]]-=y+BC(nm)[q];Yp[f[q],t[q]]-=g['Yft'][q];Yp[t[q],f[q]]-=g['Ytf'][q]
    import scipy.sparse as sp
    # islanding: some bus group without connection
    if sp.csgraph.connected_components(sp.csr_matrix(abs(Yp)>1e-9))[0]>1: return None
    sel=np.ix_(gb,gb);Z0=np.linalg.inv(Y)[sel];Z=np.linalg.inv(Yp)[sel]
    P0=(E*np.conj(np.linalg.solve(np.diag(1j*x)+Z0,E))).real;m=P.DROOP*P.W0/S
    Yk=np.linalg.inv(np.diag(1j*x)+Z);N=len(E);W=E[:,None]*np.conj(Yk*E[None]);gi=np.diag(W).real.copy();a=np.arctan2(W.real,-W.imag);c=abs(W);np.fill_diagonal(c,0);np.fill_diagonal(a,0)
    th=np.zeros(N);Om=0.
    for _ in range(30):
        A=a+th[:,None]-th[None];F=P0-gi-(c*np.sin(A)).sum(1)-Om/m;w=c*np.cos(A);L=np.diag(w.sum(1))-w
        d=np.linalg.solve(np.c_[L[:,1:],1/m],F);th[1:]+=d[:-1];Om+=d[-1]
    # existence near th (Lemma, eps=EQ/2)
    ang=abs(A).max();ro=abs(F).max()+1e-12;eta=ro*m.max();v=np.linalg.solve(L[1:,1:],np.ones(N-1));wlo=L-0
    lo=c*np.cos(np.minimum(abs(A)+EQ,np.pi));s=np.array([(np.where(True,c*np.cos(A),0)[i]*(np.r_[0,v][i]-np.r_[0,v])).sum() for i in range(1,N)])-EQ*2*c.sum(1)[1:]*abs(v).max()
    if not(ang+EQ<np.pi/2 and (s>0).all() and (v>0).all() and ((ro+eta/m[1:])/s).max()*v.max()<=EQ/2): return 'existence'
    return dict(Z=Z,x=x,E=E*np.exp(1j*th),S=S,Peq=P0-Om/m,P0=P0,th=th,Om=Om,m=m,eta=eta)
_b={}
def BC(nm):
    if nm not in _b:
        from grid import load
        c=load(nm);b=c['bus'];b=b[b[:,1]!=4];ids=set(b[:,0].astype(int));br=c['branch'];br=br[br[:,10]>0];br=np.array([r for r in br if int(r[0]) in ids and int(r[1]) in ids]);_b[nm]=1j*br[:,4]/2
    return _b[nm]
def job(a):
    global mI
    nm,l,IM=a;q=post(nm,l)
    if q is None: return nm,l,IM,'island'
    if q=='existence': return nm,l,IM,q
    mI=q['m'];Im=IM*q['S'];best=0;why='';nb=0;t=time.time()
    for D in DS:
        ok,w=cert(q['Z'],q['x'],q['E'],Im,q['Peq'],np.radians(D))
        if ok: best=D;nb+=w
        else: why=str(w);break
    # clearing time, power anywhere in [-Imax E, Imax E]
    cap=Im*abs(q['E']);hi=q['m']*(q['P0']+cap);lo=q['m']*(q['P0']-cap);tc=0
    for T in np.arange(1,400)*1e-3:
        e=1-np.exp(-T/P.TAU);A1=T-P.TAU*e;A2=T+P.TAU*e;sh=2*P.TAU*q['Om'];b=-q['th']
        U=max((b+hi*A1).max(),(b+hi*A2-sh).max());Lw=min((b+lo*A1).min(),(b+lo*A2-sh).min())
        if U-Lw+2*EQ+4*P.TAU*q['eta']<np.radians(best): tc=T
        else: break
    return nm,l,IM,'ok',best,round(float(tc),3),why,nb,round(time.time()-t)
DS=(10,20,30,40,50,60,70,80,90,100,110,120)
if __name__=='__main__':
    J=[]
    if len(sys.argv)==3 and sys.argv[2]=='case5': DS=(30,50,60,70,80)   # the search is long beyond, stop there
    for nm in sys.argv[2:]: J+=[(nm,l,float(sys.argv[1])) for l in range(-1,len(mk(nm)[0]['f']))]
    with Pool(4) as p:
        R=[]
        for r in p.imap_unordered(job,J):  # DS: tested values of D
            R.append(r)
            if r[3]!='island': print(*r,flush=True)
    json.dump(R,open(f'res/free_{sys.argv[1]}_{"_".join(sys.argv[2:])}.json','w'))
