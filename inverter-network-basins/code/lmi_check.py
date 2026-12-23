"""Independent checker of the certificates written by lmi_cert.py.  Shares no code with the producer.
Data Z,x,E,Imax are taken as exact binary64 numbers.  The matrices are assembled in 80-bit arithmetic with an entrywise error
bound; positive semidefiniteness is proved by a binary64 Cholesky factorization with Rump's a priori bound.
Unknowns, in units I_k/Imax_k (I), (E_k-V_k)/(i x_k Imax_k) (w), e_k=exp(i psi_k):
 (0) 1-|I|^2>=0 (=0 if saturated)   (1) Im(conj(I) w)=0     (2) 1-|e|^2=0   (3) Re(conj(c)e)>=cos(h), arc of centre c, half-width h
 (4..11) Re(conj(w-I)(I-u))>=0, |u|<=1, u=exp(i pi t/4+i arg a)   (12) same, u=a (steady current)
 (13) saturated: Re(conj(I)w)>=1    (14) rho Re(conj(w-I)I)-|w-I|^2>=0   (15) saturated: |w|<=1+rho ; linear mode: w=I."""
import sys,json,gzip,numpy as np
L=np.longdouble;UL=2.0**-63;
if np.finfo(L).nmant<63: raise SystemExit('lmi_check needs an 80-bit or 128-bit long double (x86-64 Linux; not Apple silicon macOS nor Windows)')
U=2.0**-53;EPS=2e-9
def load(f):
    """certificates are plain JSON; json turns decimal strings back into the same binary64 numbers"""
    d=json.load(gzip.open(f,'rt'));cx=lambda v:np.array(v['re'],float)+1j*np.array(v['im'],float)
    d['Z']=cx(d['Z']);d['E']=cx(d['E'])
    for k in ('x','S','Im','m','th','P0'): d[k]=np.array(d[k],float)
    d['trees']={(int(i),int(s)):t for i,s,t in d['trees']}
    return d
def compare(d):
    """the data of the file against the network rebuilt from the MATPOWER case (largest relative difference)"""
    import free
    q=free.post(d['case'],d['line']);r=0.
    for k in ('Z','x','E','S','m','P0'): r=max(r,abs(np.asarray(q[k])-d[k]).max()/abs(d[k]).max())
    return max(r,abs(d['Im']-d['IM']*d['S']).max()/d['Im'].max())
def finite(o):
    return all(finite(v) for v in o) if isinstance(o,(list,tuple)) else not isinstance(o,float) or np.isfinite(o)
class Chk:
    def __init__(s,C):
        s.C=C;s.Z=np.asarray(C['Z'],complex);s.x=np.asarray(C['x'],float);s.E=np.asarray(C['E'],complex);s.Im=np.asarray(C['Im'],float);s.N=N=len(s.x);s.D=C['D'];s.eta=C['eta']
        I=np.linalg.solve(s.Z+np.diag(1j*s.x),s.E);s.a=I/s.Im;s.ar=s.a.real.astype(L);s.ai=s.a.imag.astype(L)
        z=s.Z;f=(s.Im[None]/(s.x*s.Im)[:,None])       # only used through longdouble below
        F_=s.Im.astype(L)[None]/(s.x.astype(L)*s.Im.astype(L))[:,None]
        # w = (E e - Z Imax I)/(i x Imax):  real part = Im(.)/(x Imax), imaginary part = -Re(.)/(x Imax)
        s.Gr=z.imag.astype(L)*F_;s.Gi=z.real.astype(L)*F_
        q=1/(s.x.astype(L)*s.Im.astype(L));s.er=s.E.real.astype(L)*q;s.ei=s.E.imag.astype(L)*q
        s.debug=None
    def forms(s,free,lin,i):
        """linear forms (real rows, long double) of Ir,Ii,wr,wi,er,ei per k on y=(1,dI..,de..); extra: pinned and linear"""
        N=s.N;ek=[k for k in free if not lin[k]];d=1+2*N+2*len(ek);B=np.zeros((N,6,d),L)
        for k in range(N): B[k,0,0]=s.ar[k];B[k,1,0]=s.ai[k];B[k,0,1+2*k]=1;B[k,1,2+2*k]=1
        for j,k in enumerate(ek): B[k,4,0]=1;B[k,4,1+2*N+2*j]=1;B[k,5,2+2*N+2*j]=1
        for k in range(N):
            if k==i: B[k,4,0]=1
        Ir,Ii=B[:,0],B[:,1];GIr=s.Gr@Ir+s.Gi@Ii;GIi=s.Gr@Ii-s.Gi@Ir        # Re, Im of (Z Imax I)/(i x Imax)
        for k in free:
            if lin[k]:   # w=I : E e = (i x Imax)(I + G I)
                r=Ir[k]+GIr[k];m=Ii[k]+GIi[k];c=s.x[k].astype(L)*s.Im[k]*np.array(1,L);Er,Ei=s.E[k].real,s.E[k].imag;h=L(Er)**2+L(Ei)**2
                pr,pi=-m*c,r*c;B[k,4]=(pr*L(Er)+pi*L(Ei))/h;B[k,5]=(pi*L(Er)-pr*L(Ei))/h
        for k in range(N):
            er,ei=B[k,4],B[k,5];B[k,2]=(s.ei[k]*er+s.er[k]*ei)-GIr[k];B[k,3]=-(s.er[k]*er-s.ei[k]*ei)-GIi[k]
        R=None
        for k in range(N):
            if lin[k]:
                if k==i: R=B[k,2:4]-B[k,0:2]
                B[k,2:4]=B[k,0:2]
        return B,R
    def psd(s,A,M,t0=0.):
        """A long double symmetric, entrywise error <= c UL * M, c=max(400,8N+100) : proof that A>=0"""
        d=len(A);Af=A.astype(float);er=(M.astype(float)*(max(400,8*s.N+100)*UL)+abs(Af)*(2*U)).sum(1)*1.01
        dg=np.diag(Af)-er
        if not (dg>0).all(): return False
        g=(d+3)*U;c=1.02*d*g/(1-2*g);W=Af.copy();W[range(d),range(d)]=dg*(1-c-1e-14)
        try: np.linalg.cholesky(W);return True
        except np.linalg.LinAlgError: return False
    def leaf(s,i,box,mode,lam,rho,obj,t):
        """obj=(sg) for the lead/lag functional at i ; or ('w',k) for -|w_k|^2. proves functional>=t on the box"""
        N=s.N;lin=[m=='lin' for m in mode];sat=[m=='sat' for m in mode];free=[k for k in range(N) if k!=i]
        for k in range(N):
            if lin[k] is False and rho[k]<0: return False
        lam=np.asarray(lam,float);B,R=s.forms(free,lin,i)
        A=np.zeros((N,7,7),L);Ab=np.zeros((N,7,7),L)       # forms: 0:one 1:Ir 2:Ii 3:wr 4:wi 5:er 6:ei
        def add(k,co,terms):   # co*(sum c * form_a*form_b)
            co=L(co)
            for c,a,b in terms:
                v=co*L(c)/2;A[k,a,b]+=v;A[k,b,a]+=v;Ab[k,a,b]+=abs(v);Ab[k,b,a]+=abs(v)
        I2=[(1,1,1),(1,2,2)];w2=[(1,3,3),(1,4,4)];Iw=[(1,1,3),(1,2,4)];neg=lambda T:[(-c,a,b) for c,a,b in T];one=lambda c:[(c,0,0)]
        for k in range(N):
            l=lam[k]
            ineq=[j for j in range(3,16)]+([] if sat[k] else [0])
            if (l[ineq]<0).any(): return False
            used={0}|({2,3} if k!=i else set())|(set() if lin[k] else {1,14}|set(range(4,13))|({13,15} if sat[k] else set()))
            if any(l[j]!=0 for j in range(16) if j not in used): return False
            add(k,-l[0],one(1)+neg(I2))
            if not lin[k]:
                add(k,-l[1],[(1,1,4),(-1,2,3)])
                for j in range(4,13):
                    if l[j]:
                        th=np.angle(s.a[k])+(j-4)*np.pi/4;u=(complex(np.cos(th),np.sin(th))*(1-1e-15)) if j<12 else complex(s.a[k])
                        if not abs(u)<1-2e-16: return False
                        # Re conj(w-I)(I-u) = Re conj(w)I -|I|^2 - Re conj(w)u + Re conj(I)u
                        add(k,-l[j],Iw+neg(I2)+[(-u.real,3,0),(-u.imag,4,0),(u.real,1,0),(u.imag,2,0)])
                rh=max(rho[k],1e-6)
                sc=1/L((1+rh)**2)
                if l[14]: add(k,-L(l[14])*sc,[(rh,1,3),(rh,2,4),(-rh,1,1),(-rh,2,2),(-1,3,3),(-1,4,4),(2,1,3),(2,2,4),(-1,1,1),(-1,2,2)])
                if sat[k]:
                    add(k,-l[13],Iw+one(-1));add(k,-L(l[15])*sc,one(L(1+rh)**2)+neg(w2))
            if k!=i:
                add(k,-l[2],one(1)+[(-1,5,5),(-1,6,6)])
                if l[3]:
                    lo,hi=box[k];m=(lo+hi)/2;add(k,-l[3],[(np.cos(m),5,0),(np.sin(m),6,0),(-(np.cos((hi-lo)/2)-1e-15),0,0)])
        if isinstance(obj,tuple): add(obj[1],-1,w2)
        else:
            sg=obj;u=s.E[i]/abs(s.E[i]);Ai=L(u.real)*s.ar[i]+L(u.imag)*s.ai[i];add(i,sg,[(u.real,1,0),(u.imag,2,0),(-Ai,0,0)])
            for k in range(N):   # - eta*wt_i*( sin(|psi|-D/2)+sin(D/2) ), |psi|=-sg*psi : sin(-sg psi - D/2) = -sg*sin(psi)cos(D/2)-cos(psi) sin(D/2)
                if k!=i:
                    v=s.eta*s.wt[i];add(k,-v,[(-sg*np.cos(s.D/2),6,0),(-np.sin(s.D/2),5,0),(np.sin(s.D/2),0,0)])
        add(0,-1,one(L(t)))
        d=B.shape[2];F_=np.zeros((N,7,d),L);F_[:,0,0]=1;F_[:,1:]=B
        AB=np.einsum('kij,kjd->kid',A,F_);S=np.tensordot(F_,AB,([0,1],[0,1]));aF=abs(F_)
        # absolute sizes, including the cancellations inside w
        aF[:,3:5]+=2*((abs(s.Gr)+abs(s.Gi))@(aF[:,1]+aF[:,2]))[:,None];aF[:,3:5]+=2*(abs(s.er)+abs(s.ei))[:,None,None]*(aF[:,5:6]+aF[:,6:7])
        for k in free:
            if lin[k]: aF[k,5:7]+=2*s.x[k]*s.Im[k]/abs(s.E[k])*((abs(s.Gr[k])+abs(s.Gi[k]))@(aF[:,1]+aF[:,2])+aF[k,1]+aF[k,2])
        M=np.tensordot(aF,np.einsum('kij,kjd->kid',Ab,aF),([0,1],[0,1]))
        if R is not None:   # R y=0 on admissible points: add sym(R^T V), V arbitrary (chosen in floating point)
            Rf=R.astype(float);Sf=S.astype(float);Np=np.linalg.pinv(Rf);T=np.eye(d)-Np@Rf
            NSN=Np.T@Sf@Np;V=-2*Np.T@Sf@T+(np.eye(2)*(abs(Sf).max()+1)-NSN)@Rf;V=V.astype(L)
            aR=(abs(s.Gr[i])+abs(s.Gi[i]))@(aF[:,1]+aF[:,2]);aR=2*(np.stack([aR,aR])+aF[i,1:3]+(abs(s.er[i])+abs(s.ei[i]))*(aF[i,5:6]+aF[i,6:7]))
            Q=R.T@V;S=S+(Q+Q.T)/2;Q=aR.T@abs(V);M=M+(Q+Q.T)/2
        S=(S+S.T)/2
        if s.debug is not None: s.debug.append((i,box,mode,obj,t,S,lam))
        return s.psd(S,M)
    def run(s,verbose=True):
        N=s.N;C=s.C;D=s.D;x=s.x;aE=abs(s.E);G=1e-9
        # steady state, kappa, own condition
        res=abs((s.Z+np.diag(1j*x))@(s.a*s.Im)-s.E).max()
        X=s.Z/1j;H=(X+X.conj().T)/2;sx=np.sqrt(x);kap=float(np.linalg.eigvalsh(np.eye(N)+H/np.outer(sx,sx))[0])-1e-9
        own=(4*.008*C['m']*aE*(s.Im+aE/(kap*x))).max() if kap>0 else 9
        Y=np.linalg.inv(s.Z+np.diag(1j*x));s.sens=abs(Y*s.E[None])/s.Im[:,None]
        W=s.E[:,None]*np.conj(Y*s.E[None]);al=np.arctan2(W.real,-W.imag);np.fill_diagonal(al,0);J=s.sens.copy();np.fill_diagonal(J,0)
        D1=2*np.arcsin(np.clip((1-1e-6-abs(s.a))/(2*J.sum(1)),0,1)).min();D1=min(D1,np.pi-2*abs(al).max()-1e-6,D)
        out=dict(case=C['case'],line=C['line'],N=N,Ddeg=round(np.degrees(D),9),Imax=C['IM'],kappa=kap,own=own,D1=np.degrees(D1),res=res)
        if not(kap>0 and own<1-G and D1>1e-3 and res<1e-12*max(1,aE.max()) and 0<D<np.pi and np.isfinite(D) and 0<s.eta<1 and finite(C['rounds']) and finite(list(C['trees'].values()))): return dict(out,ok=False,why='local')
        np.fill_diagonal(J,9);s.wt=J.min(1);floor=s.eta*s.wt*(np.sin(D1-D/2)+np.sin(D/2));out['margin']=floor.min()
        if not floor.min()>2*EPS+10*(np.sqrt(N)*res+1e-15*N)/(kap*np.sqrt(x.min()*x)*s.Im).min(): return dict(out,ok=False,why='floor')
        # overshoot
        rho=(aE+abs(s.Z)@s.Im)/(x*s.Im)-1+1e-9;cnt=0
        for rd in C['rounds']:
            new=rho.copy();mode=['lin' if v<0 else None for v in rho]
            for k,c in enumerate(rd):
                if c is None: continue
                sc=(1+rho[k])**2                       # producer's scaling of the functional
                if not s.leaf(-1,[(-D,0.)]*N,mode,np.array(c[1],float)*sc,rho,('w',k),c[0]*sc): return dict(out,ok=False,why=f'rho {k}')
                cnt+=1;new[k]=min(rho[k],np.sqrt(-c[0]*sc)*(1+1e-12)-1)
            rho=new
        out['rho']=rho.max()
        jobs=[(i,sg) for i in range(N) for sg in(1,-1)]
        for i,sg in jobs:
            nd=C['trees'].get((i,sg));st=[(nd,[(0.,0.) if k==i else ((-D,0.) if sg>0 else (0.,D)) for k in range(N)],['lin' if v<0 else None for v in rho])]
            while st:
                nd,box,mode=st.pop()
                if nd is None: return dict(out,ok=False,why=f'tree {i} {sg}')
                if nd[0]=='leaf':
                    cnt+=1
                    if not s.leaf(i,box,mode,nd[1],rho,sg,-EPS): return dict(out,ok=False,why=f'leaf {i} {sg}')
                elif nd[0]=='b':
                    k,a=nd[1],nd[2];lo,hi=box[k];
                    if not (lo<a<hi and k!=i and len(nd)==5): return dict(out,ok=False,why='split')
                    for q,b in((3,(lo,a)),(4,(a,hi))): bx=list(box);bx[k]=b;st.append((nd[q],bx,mode))
                elif nd[0]!='m': return dict(out,ok=False,why='node')
                else:
                    k=nd[1]
                    if mode[k] is not None or len(nd)!=4: return dict(out,ok=False,why='mode')
                    for q,v in((2,'lin'),(3,'sat')): mm=list(mode);mm[k]=v;st.append((nd[q],box,mm))
        return dict(out,ok=True,lmis=cnt)
def one(f):
    import time;t=time.time();d=load(f);r=Chk(d).run();r['data']=compare(d);r['ok']=bool(r['ok'] and r['data']<1e-9);r['sec']=round(time.time()-t,1);return r
if __name__=='__main__':
    from multiprocessing import Pool
    with Pool(4) as p:
        for r in p.imap_unordered(one,sys.argv[1:]): print({k:(round(float(v),6) if isinstance(v,(float,np.floating)) else v) for k,v in r.items()},flush=True)
