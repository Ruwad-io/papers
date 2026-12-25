"""Fast LMI branch and bound for (eq:lead).  local coords v=(o,I1,I2,w1,w2,e1,e2), I,w in units of I^max_k, e in units of E_k."""
import sys,time,numpy as np,free as F,scipy.linalg as sl
from multiprocessing import Pool
def V(re=0,im=0):   # complex linear form -> 2 rows on local coords
    return None
Lo=np.zeros(7,complex);Lo[0]=1;LI=np.array([0,1,1j,0,0,0,0]);Lw=np.array([0,0,0,1,1j,0,0]);Le=np.array([0,0,0,0,0,1,1j])
def her(a,b): M=np.outer(a.real,b.real)+np.outer(a.imag,b.imag);return (M+M.T)/2
NU=8;K=NU+4   # multipliers: 0 disc(or eq), 1 align, 2 radial(eq), 3 chord, 4.. VI with u ; plus VI u=Is
K=NU+8
class Net:
    def __init__(s,q,IM):
        s.Z,s.x,s.E,s.Peq=q['Z'],q['x'],q['E'],q['Peq'];s.N=N=len(s.x);s.rho=None;s.xq=None;s.rf=1.;s.Im=IM*q['S']
        s.Y=np.linalg.inv(s.Z+np.diag(1j*s.x));s.Is=s.Y@s.E;s.a=s.Is/s.Im
        s.A=(s.Is*np.conj(s.E)/abs(s.E)).real        # = steady current in phase
        s.sens=abs(s.Y*s.E[None])/s.Im[:,None]
        s.wt=(s.sens+9*np.eye(N)).min(1)
        s.qI=her(LI,LI);s.oo=her(Lo,Lo);s.q0=[s.oo-s.qI,her(1j*LI,Lw),s.oo-her(Le,Le)]
        s.us=[[np.exp(2j*np.pi*t/NU+1j*np.angle(s.a[k])) for t in range(NU)]+[s.a[k]] for k in range(N)]
        s.qv=np.array([[her(Lw-LI,LI-u*Lo) for u in s.us[k]] for k in range(N)])
    def geom(s,i,box,mode):
        """rows B (N,7,d) in shifted coords (1,delta) ; unknown per k: I_k (None,sat) + e_k if free ; lin: I_k only"""
        N=s.N;free=[k for k in range(N) if box[k][1]-box[k][0]>1e-12]
        cols=1+2*N+2*sum(1 for k in free if mode[k]!='lin')
        I=np.zeros((N,cols),complex);e=np.zeros((N,cols),complex);p=1
        base=1.0
        I[:,0]=s.a*base
        for k in range(N): I[k,p]=1;I[k,p+1]=1j;p+=2
        fix=[]
        for k in range(N):
            if k in free:
                if mode[k]!='lin': e[k,0]=1;e[k,p]=1;e[k,p+1]=1j;p+=2
                else: e[k]=((s.Z[k]*s.Im)@I+1j*s.x[k]*s.Im[k]*I[k])/s.E[k]
            else:
                e[k,0]=np.exp(1j*box[k][0]);
                if mode[k]=='lin': fix.append(((s.Z[k]*s.Im)@I+1j*s.x[k]*s.Im[k]*I[k])/s.E[k]-e[k])
        w=(e*s.E[:,None]-(s.Z*s.Im[None])@I)/(1j*s.x*s.Im)[:,None]
        if fix:
            R=np.array([g for f in fix for g in(f.real,f.imag)]);Q,Rr,pv=sl.qr(R[:,1:],pivoting=True,mode='economic');r=len(R)
            # solve pivot vars from others
            pc=pv[:r]+1;oc=[0]+[c for c in range(1,cols) if c not in set(pc)]
            T=np.zeros((cols,len(oc)));T[oc,range(len(oc))]=1;T[pc]=-np.linalg.solve(R[:,pc],R[:,oc])
            I,w,e=I@T,w@T,e@T
        o=np.zeros_like(I);o[:,0]=1
        for k in range(N):
            if mode[k]=='lin': w[k]=I[k]
        return np.stack([o.real,I.real,I.imag,w.real,w.imag,e.real,e.imag],1)
    def problem(s,i,sg,D,box,mode,eta,fo=None):
        N=s.N;Q=np.zeros((N,K,7,7));act=np.zeros((N,K),bool);ineq=np.zeros((N,K),bool)
        for k in range(N):
            Q[k,0]=s.q0[0];act[k,0]=1;ineq[k,0]=mode[k]!='sat'
            if mode[k]!='lin':
                Q[k,1]=s.q0[1];act[k,1]=1
                Q[k,4:13]=s.qv[k];act[k,4:13]=1;ineq[k,4:13]=1
                if mode[k]=='sat': 
                    Q[k,13]=her(LI,Lw)-s.oo;act[k,13]=ineq[k,13]=1
                if s.rho is not None:
                    rh=max(s.rho[k],1e-6)*s.rf;Q[k,14]=(rh*her(Lw-LI,LI)-her(Lw-LI,Lw-LI))/(1+rh)**2;act[k,14]=ineq[k,14]=1
                    if mode[k]=='sat': Q[k,15]=((1+rh)**2*s.oo-her(Lw,Lw))/(1+rh)**2;act[k,15]=ineq[k,15]=1
            if s.xq is not None:
                for j,(M,lz) in enumerate(s.xq[k]):
                    if not(mode[k]=='lin' and lz): Q[k,16+j]=M;act[k,16+j]=ineq[k,16+j]=1
            lo,hi=box[k]
            if hi-lo>1e-12:
                Q[k,2]=s.q0[2];act[k,2]=1
                Q[k,3]=her(np.exp(.5j*(lo+hi))*Lo,Le)-np.cos((hi-lo)/2)*s.oo;act[k,3]=1;ineq[k,3]=1
        if fo is not None: return Q,act,ineq,fo
        f=np.zeros((N,7,7));u=s.E[i]/abs(s.E[i]);f[i]=sg*her(u*Lo,LI)-sg*s.A[i]/s.Im[i]*s.oo
        for k in range(N):
            if k!=i:  # - eta * sens * ( sin(x-D/2)+sin(D/2) ), psi=-sg x
                # sin(x-D/2)=Im(e^{i(x-D/2)}) ; e=exp(-i sg x)
                g=her(1j*np.exp(-1j*sg*D/2)*Lo,Le)*(-sg)   # Re(conj(i c) e)*(-sg)
                f[k]-=eta*s.wt[i]*(g+np.sin(D/2)*s.oo)
        return Q,act,ineq,f
def solve(n,i,sg,D,box,mode,eta,goal=0.,verbose=False,maxit=60,fo=None):
    """primal-dual (HKM, Mehrotra) for  max t : S=F - t oo - sum lam Q >=0, lam_ineq>=0"""
    B=n.geom(i,box,mode);Q,act,ineq,f=n.problem(i,sg,D,box,mode,eta,fo);N=n.N;d=B.shape[2]
    idx=np.flatnonzero(act.ravel());iq=ineq.ravel()[idx];m=len(idx);BS=B.reshape(7*N,d)
    q=Q.reshape(N*K,7,7)[idx];ow=idx//K
    def build(M): return BS.T@np.matmul(M,B).reshape(7*N,d)
    def At(y,t):
        L=np.zeros(N*K);L[idx]=y;R=build(np.tensordot(np.eye(1),np.einsum('ka,kaij->kij',L.reshape(N,K),Q)[None],1)[0]);R[0,0]+=t;return R
    def Aop(X):  # <Q_a,X>, X[0,0]
        W=np.matmul(np.matmul(B,X),B.transpose(0,2,1));return np.append(np.einsum('kaij,kij->ka',Q,(W+W.transpose(0,2,1))/2).ravel()[idx],X[0,0])
    F0=build(f);I=np.eye(d);sc=1+abs(F0).max()
    X=I*1.;S=I*sc*3;x=np.ones(m);z=np.ones(m)*sc;y=np.zeros(m);t=0.;b=np.zeros(m+1);b[m]=1;nu=d+iq.sum()
    zero=goal<1e8 and all(lo<=0<=hi for lo,hi in box) and 'sat' not in mode
    if zero:
        B0=B[:,:,0];C0=np.einsum('akd,ak->da',B[ow],np.einsum('aij,aj->ai',q,B0[ow]));act0=abs(C0[0])<1e-12;C0=C0[1:][:,act0];thrp=1e-3
        qa=q[act0];oa=ow[act0];ia=iq[act0];ka=np.flatnonzero(act0);kk=idx[act0]
        def reduced(y,S):
            '''Newton for  min -logdet S'(l)-sum log l  s.t. S[0,:]=0 (t=0): exact certificate on a box that contains the steady state'''
            l=y[act0].copy();Sp=S[1:,1:].copy();y2=np.zeros(m);y2[act0]=l
            Sp=(F0-At(y2,0.))[1:,1:];Sp0=S[1:,1:]        # inactive multipliers dropped: keep PD by a decreasing shift
            try: np.linalg.cholesky(Sp);sh=np.zeros((d-1,d-1))
            except np.linalg.LinAlgError: sh=Sp0-Sp
            cs=1.                                     # S' = Sp + cs*sh, cs -> 0
            for it2 in range(14):
                Sc=Sp+cs*sh
                try: Si=np.linalg.inv(Sc)
                except np.linalg.LinAlgError: return None
                B1=BS[:,1:];W=(B1@Si@B1.T).reshape(N,7,N,7);WW=W.transpose(0,2,1,3)
                QW=np.matmul(Q[:,None],WW[:,:,None]).reshape(N,N,K,49);QV=np.matmul(Q[:,None],WW[:,:,None]).transpose(1,0,2,4,3).reshape(N,N,K,49)
                H=np.matmul(QW,QV.transpose(0,1,3,2)).transpose(0,2,1,3).reshape(N*K,N*K)[np.ix_(kk,kk)]
                g=np.einsum('kaij,kjki->ka',Q,W).ravel()[kk]-np.where(ia,1/np.where(ia,l,1),0)
                dsh=-cs*sh;hs=-np.einsum('kaij,kjki->ka',Q,(B1@Si@dsh@Si@B1.T).reshape(N,7,N,7)).ravel()[kk]   # effect of removing the shift
                H=(H+H.T)/2;H[range(len(l)),range(len(l))]+=np.where(ia,1/np.where(ia,l,1)**2,0)
                dg=1/np.sqrt(np.diag(H));A=H*dg[:,None]*dg;A[range(len(l)),range(len(l))]+=1e-13
                r=F0[0,1:]-C0@l
                try:
                    cf=sl.cho_factor(A);CC=C0*dg;Y=sl.cho_solve(cf,CC.T);G=-dg*(g+hs);M1=CC@Y;e=1/np.sqrt(np.diag(M1)+1e-300);M1=M1*e[:,None]*e;M1[range(d-1),range(d-1)]+=1e-14
                    y0=sl.cho_solve(cf,G);cm=sl.cho_factor(M1);mu_=e*sl.cho_solve(cm,e*(r-CC@y0));u=y0+Y@mu_
                    for _ in range(2): mu2=e*sl.cho_solve(cm,e*(r-CC@u));u=u+Y@mu2
                except Exception: return None
                dl=dg*u;y2[:]=0;y2[act0]=dl;dSp=-At(y2,0.)[1:,1:]
                a=1.;neg=ia&(dl<0)
                if neg.any(): a=min(1.,.9*(-l[neg]/dl[neg]).min())
                e_=step(Sc,dSp+dsh);a=min(a,e_ if e_==1 else e_/.95*.9)
                if a<.02: return None
                l=l+a*dl;cs*=1-a;y2[:]=0;y2[act0]=l;Sp=(F0-At(y2,0.))[1:,1:]
                if cs==0 and abs(F0[0,1:]-C0@l).max()<1e-13:
                    try: np.linalg.cholesky(Sp);return y2
                    except np.linalg.LinAlgError: return None
            return None
    def step(X,dX):
        try: L=np.linalg.cholesky(X)
        except np.linalg.LinAlgError: return 0.
        Y=sl.solve_triangular(L,dX,lower=True);Y=sl.solve_triangular(L,Y.T,lower=True);e=np.linalg.eigvalsh((Y+Y.T)/2)[0]
        return 1. if e>=0 else min(1,-.95/e)
    st=lambda v,dv:min(1.,(.95*(-v[dv<0]/dv[dv<0]).min()) if (dv<0).any() else 1.)
    for it in range(maxit):
        Si=np.linalg.inv(S);Si=(Si+Si.T)/2
        xx=np.where(iq,x,0);mu=((X*S).sum()+(xx*z)[iq].sum())/nu
        rp=b-Aop(X);rp[:m]+=xx;Rd=F0-At(y,t)-S;rd=np.where(iq,y-z,0)
        pf=abs(rp).max();df=max(abs(Rd).max(),abs(rd).max())/sc;po=(F0*X).sum()
        if verbose: print(it,'mu %.2g pf %.2g df %.2g t %.6g po %.6g'%(mu,pf,df,t,po))
        if goal>1e8 and df<1e-11 and pf<1e-5 and abs(po-t)<1e-4*(1+abs(t)): return 'low',t,(idx,y),None
        if zero and df<1e-10 and -thrp<t<goal:
            thrp=-t/20;yp=reduced(y,S)
            if yp is not None: return 'ok',0.,(idx,yp),None
        if df<1e-11 and t>=goal: return 'ok',t,(idx,y),None
        W=(BS@X@BS.T).reshape(N,7,N,7);V=(BS@Si@BS.T).reshape(N,7,N,7)
        if goal<1e8 and (pf<1e-6 and po<goal-1e-6 and (df>1e-11 or po-t<.3*(goal-t))): return 'low',po,(idx,y),W
        if mu<1e-13: break
        QW=np.matmul(Q[:,None],W.transpose(0,2,1,3)[:,:,None]).reshape(N,N,K,49)        # k,l,a,(i,m)
        QV=np.matmul(Q[:,None],V.transpose(0,2,1,3)[:,:,None]).transpose(1,0,2,4,3).reshape(N,N,K,49) # k,l,b,(i,m)=QV[l,k,b,m,i]
        H=np.matmul(QW,QV.transpose(0,1,3,2)).transpose(0,2,1,3).reshape(N*K,N*K)[np.ix_(idx,idx)]
        BX=B@X[:,0];BV=B@Si[:,0];h=np.einsum('ka,ka->k',(np.matmul(q,BX[ow][:,:,None])[:,:,0]),BV[ow])
        MM=np.empty((m+1,m+1));MM[:m,:m]=H;MM[:m,m]=MM[m,:m]=h;MM[m,m]=X[0,0]*Si[0,0];MM=(MM+MM.T)/2
        r=np.where(iq,xx/z,0);MM[range(m),range(m)]+=r
        dg=1/np.sqrt(np.maximum(np.diag(MM),1e-300));A=MM*dg[:,None]*dg;A[range(m+1),range(m+1)]+=1e-14
        try: cf=sl.cho_factor(A);sol=lambda v:dg*sl.cho_solve(cf,dg*v)
        except Exception:
            A[range(m+1),range(m+1)]+=1e-10
            try: cf=sl.cho_factor(A);sol=lambda v:dg*sl.cho_solve(cf,dg*v)
            except Exception: break
        def dirn(sig,Cor=None,cor=0.):
            G=sig*mu*Si-X-X@Rd@Si;l=np.where(iq,sig*mu/z-xx-xx*rd/z,0)
            if Cor is not None: G=G-Cor@Si;l=l-np.where(iq,cor/z,0)
            G=(G+G.T)/2;v=rp-Aop(G);v[:m]+=l
            dy=sol(v);dt=dy[m];dy=dy[:m];dS=Rd-At(dy,dt);dS=(dS+dS.T)/2;dX=sig*mu*Si-X-X@dS@Si
            dz=np.where(iq,rd+dy,0);dx=np.where(iq,sig*mu/z-xx-xx*dz/z,0)
            if Cor is not None: dX=dX-Cor@Si;dx=dx-np.where(iq,cor/z,0)
            return dy,dt,dS,(dX+dX.T)/2,dz,dx
        dy,dt,dS,dX,dz,dx=dirn(0.)
        ap=min(step(X,dX),st(x[iq],dx[iq]));ad=min(step(S,dS),st(z[iq],dz[iq]))
        mua=(((X+ap*dX)*(S+ad*dS)).sum()+((xx+ap*dx)*(z+ad*dz))[iq].sum())/nu
        sig=min(1,max(1e-6,(mua/mu))**2) if mua>0 else .1
        dy,dt,dS,dX,dz,dx=dirn(sig,dX@dS,dx*dz)
        ap=min(step(X,dX),st(x[iq],dx[iq]));ad=min(step(S,dS),st(z[iq],dz[iq]))
        if max(ap,ad)<1e-6: break
        X=X+ap*dX;x=x+ap*dx;y=y+ad*dy;t+=ad*dt;S=S+ad*dS;z=np.where(iq,z+ad*dz,1.);X=(X+X.T)/2;S=(S+S.T)/2
        if t>1e7: return 'ok',t,(idx,y),None
    W=(BS@X@BS.T).reshape(N,7,N,7);return ('stall' if df<1e-10 else 'nodual'),t,(idx,y),W
def bb(n,i,sg,D,eta=.01,tol=-1e-9,maxn=400,log=None):
    st=[([(0,0) if k==i else ((-D,0) if sg>0 else (0,D)) for k in range(n.N)],['lin' if n.rho is not None and n.rho[k]<-.01 else None for k in range(n.N)],0)];c=0;worst=0;N=n.N
    while st:
        box,mode,dep=st.pop();c+=1
        if c>maxn: return c,len(st),False,worst
        r,t,L,M=solve(n,i,sg,D,box,mode,eta,tol)
        if r=='ok': continue
        worst=min(worst,float(t));ga=[]
        if M is None: return c,len(st),False,r
        for k in range(N):
            m=M[k,:,k,:];m=m/m[0,0];e=m[0,5]+1j*m[0,6]
            if box[k][1]-box[k][0]>1e-9: ga.append((1-abs(e)**2,'b',k,np.angle(e)))
            if mode[k] is None: ga.append((.05*(m[1,1]+m[2,2]-m[0,1]**2-m[0,2]**2),'m',k,0))
        if not ga: return c,len(st),False,t
        g,ty,k,an=max(ga)
        if ty=='m':
            for v in('lin','sat'): mm=list(mode);mm[k]=v;st.append((box,mm,dep+1))
        else:
            lo,hi=box[k];an=min(max(an,lo+.25*(hi-lo)),hi-.25*(hi-lo))
            for b in((lo,an),(an,hi)): bx=list(box);bx[k]=b;st.append((bx,mode,dep+1))
    return c,0,True,worst
def jrho(a):
    k,D=a;N=n.N;f=np.zeros((N,7,7));sc=(1+min(n.rho[k],20))**2;f[k]=-her(Lw,Lw)/sc
    r,t,L,M=solve(n,0,1,D,[(-D,0)]*N,['lin' if n.rho[l]<-.01 else None for l in range(N)],0,1e9,fo=f)
    y=L[1] # dual value t valid only if dual feasible
    return k,(np.sqrt(-t*sc)-1 if r in('stall','low') and np.isfinite(t) and t<0 else n.rho[k]),r
def rhobound(D,rounds=12,tolr=.02,verbose=True):
    """rigorous (up to rounding) overshoot bounds: |w_k|<=1+rho_k on the whole box"""
    global n
    n.rho=(abs(n.E)+abs(n.Z)@n.Im)/(n.x*n.Im)-1
    for it in range(rounds):
        with Pool(4) as p: R=p.map(jrho,[(k,D) for k in range(n.N)],chunksize=1)
        new=np.minimum(n.rho,np.array([r[1]+1e-6 for r in R]));dl=(n.rho-new).max();n.rho=new
        if verbose: print('  rho round',it,np.round(np.sort(new)[::-1][[0,1,n.N//2,-1]],3),'clip',(new>-.01).sum(),{r[2] for r in R},flush=True)
        if dl<tolr: break
def job(a):
    i,sg,D=a;t=time.time();return (i,sg),bb(n,i,sg,D,maxn=MX),time.time()-t
if __name__=='__main__':
    n=Net(F.post(sys.argv[2],-1),float(sys.argv[1]));MX=int(sys.argv[4])
    I=range(n.N) if len(sys.argv)<6 else range(n.N)[slice(*map(int,sys.argv[5].split(":")))]
    for D in map(float,sys.argv[3].split(',')):
            if len(sys.argv)>6:
                rhobound(np.radians(D));t=time.time()
            t=time.time()
            with Pool(4) as p: R=list(p.imap_unordered(job,[(i,sg,np.radians(D)) for i in I for sg in(1,-1)],chunksize=1))
            bad=[(x[0],x[1]) for x in R if not x[1][2]]
            print(sys.argv[2],n.N,D,'boxes',sum(x[1][0] for x in R),'max',max(x[1][0] for x in R),'failed %d/%d'%(len(bad),len(R)),bad[:3],'%.0fs cpu %.0f'%(time.time()-t,sum(x[2] for x in R)),flush=True)
