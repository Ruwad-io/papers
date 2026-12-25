"""Ball-arithmetic judge for Theorem 2 (angles, power filters and voltage droop), Model K.
Kron reduction, equilibrium data and all inequalities are enclosed in Arb; R, rho, eps1, eps2 are only proposed in float."""
import sys,time,math,numpy as np
from flint import arb,acb,acb_mat,ctx
from grid import prep; from kron import build; import params as P, volt
ctx.prec=100
def fl(x,k): return math.floor(float(x)*(1-1e-15)*10**k)/10**k
def judge(nm,nq,frac=None):
    'frac=None: largest R found, smallest rho. frac in (0,1): R=frac*largest, largest rho found.'
    W,S,E=volt.model(nm);N=len(S)
    R=volt.best(W,S,E,P.TAU,P.DROOP,nq)*.999;fix=None
    if frac and R>0: R*=frac;fix=volt.bestrho(W,S,E,R,P.TAU,P.DROOP,nq)*.999
    if R<=0: return False,'no candidate'
    _,rho,e1=volt.check(W,S,E,R,P.TAU,P.DROOP,nq,fix);rho*=1+1e-7;e1=e1*(1+1e-5)+1e-8;e2=e1+1e-10
    g=prep(nm);assert g['ok'];n=g['n'];gb,S,x,E,Sg=build(g,P.X,P.LOAD);Sd=g['Sd'].copy();rest=np.setdiff1d(np.where(g['hasg'])[0],gb);Sd[rest]-=g['Sg'][rest]
    Y=g['Y'].toarray()+np.diag(np.conj(Sd)/abs(g['V'])**2);Y[gb,gb]+=1/(1j*x)
    A=acb_mat(n,n,[acb(float(z.real),float(z.imag)) for z in Y.ravel()]);B=acb_mat(n,N);yc=[1/(acb(0,1)*arb(float(q))) for q in x]
    for k in range(N): B[int(gb[k]),k]=-yc[k]
    Z=A.solve(B);Ea=[acb(float(e.real),float(e.imag)) for e in E]
    R,rho,e1,e2=map(arb,(R,rho,e1,e2));one=arb(1);pi=arb.pi();D=R*(1+e2);eps=rho*R;h=D/2;F2=2*h.sin()/D
    
    c=[[None]*N for _ in range(N)];w=[];C=[];X=[];H=[];bad=[];b=[];s_=[[None]*N for _ in range(N)]
    for i in range(N):
        m=arb(P.DROOP*P.W0/float(S[i]));Ci=Xi=Hs=Pi=bd=arb(0)
        for j in range(N):
            y=(yc[i] if i==j else acb(0))+yc[i]*Z[int(gb[i]),j];q=Ea[i]*(y*Ea[j]).conjugate()
            if i==j: gi=q.real;bi=q.imag;continue
            cc=abs(q);co=-q.imag;si=q.real;Ci+=cc;Hs+=abs(si);Pi+=si
            sa=abs(si)                                       # c sin|a|, c cos a
            low=(co*h.cos()-sa*h.sin())*F2                   # c * mean of cos on [|a|,|a|+D]
            if co>0 and low>0: s_[i][j]=2*m*low
            else:
                s_[i][j]=arb(0)
                # negative part at most -min cos on [0,min(|a|+D,pi)] <= 1
                aa=(arb.atan2(sa,co))+D
                bd+=m*cc*((-aa.cos()).max(arb(0)) if aa<pi else one)
            # sup over D'<=D of (cos|a|-cos(|a|+D'))/D'
            avg=(co-(co*D.cos()-sa*D.sin()))/D; endsin=sa*D.cos()+co*D.sin(); endcos=co*D.cos()-sa*D.sin()
            a0=arb.atan2(sa,co);Xi+=avg if (a0<pi/2 and (a0+D<pi/2 or endsin>=avg)) else cc
        w.append(m*Ci);C.append(Ci);X.append(Xi);b.append(bi);H.append(m*(abs(Pi+2*gi)+Hs+eps*(abs(gi)+Hs)));bad.append(bd)
    if not (eps<1 and D<pi and all(z>0 for z in b)): return False,'range'
    q=1/(2*arb(P.TAU));dist=[2*(H[i]*rho+bad[i]*(1+eps)**2*(1+e2)) for i in range(N)]
    for i in range(N):
        nu=arb(nq/float(S[i]))/abs(Ea[i])
        if not rho*(1+nu*(b[i]*(2-eps)-(2+eps)*C[i]))>nu*X[i]*(1+e2): return False,f'voltage {i}'
        if not q*e1>q*(e2-e1)+dist[i]: return False,f'layer {i}'
        s_[i][i]=q-2*(1+eps)**2*w[i]
        if not s_[i][i]>=0: return False,f'filter {i}'
        for j in range(N):
            if j!=i: s_[i][j]=s_[i][j]*(1-eps)**2
    # lower bounds as floats rounded down, then exact pair sums with an outward margin
    L=np.array([[max(0.,np.nextafter(float(z.lower()),-1)) for z in r] for r in s_]);du=np.array([np.nextafter(float(z.upper()),9e9) for z in dist]);
    e1f=float(e1.lower());qe=float((q*e1).upper())*(1+1e-14)
    for i in range(N-1):
        m_=np.minimum(L[i][None],L[i+1:]).sum(1)*(1-1e-12)*(1+2*e1f)    # N eps relative rounding < 1e-12
        if not (m_>(2*qe+du[i]+du[i+1:])*(1+1e-12)).all(): return False,f'pair {i}'
    return True,dict(R_deg=fl((R*180/pi).lower(),2),rho_R=fl((100*eps).lower(),2),states=3*N)
if __name__=='__main__':
    FR=float(sys.argv[1].split('@')[1]) if '@' in sys.argv[1] else None
    for nm in sys.argv[2:]:
        for nq in map(float,sys.argv[1].split('@')[0].split(',')):
            t=time.time();print(nm,'nq',nq,*judge(nm,nq,FR),f'{time.time()-t:.0f}s',flush=True)
