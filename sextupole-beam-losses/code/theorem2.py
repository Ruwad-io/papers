# Theorem 2 (and the frequent losses of Theorem 1): enclosure of the probability to leave K={G<c} (contained in the collimator) within n turns, starting at the centre.
# usage: python3 theorem2.py c sigma famP.txt famM.txt n1 n2 ...   famP: drift +delta/s2 (upper bound), famM: drift -delta/s2 (lower bound)
# L_tau=sum b_k e^{-mu_k tau}f_k. Upper bound: L_0>=0 on K, L_tau>=1 on the shell. Lower bound: L_0<=0 on K, L_tau<=1 on the shell.
# All deviations from these conditions are bounded with ball arithmetic and added: the linear program only proposes the b_k.
from common import *
import common
PB=float(__import__('os').environ.get('PB','.3'));NN=[int(float(x)) for x in sys.argv[5:] if x!='-v']
def info(k):
    mu,f=fam[k];mu=arb(mu);lev=[der(f,0),der(f,1)];G=[sup(p,240)/c for p in lev];U=[sup(f,240),up(max(G,key=F))]
    for m in(2,3,4):
        l3=lev;lev=[der(lev[0],0)]+[der(q,1) for q in lev];U.append(up(max((sup(p,130) for p in lev),key=F))/c**m)
    z=1+3*shell+2*(eta[0]+eta[1]);o=sum((abs(v)*z**(i+j) for (i,j),v in ode(mu,f).items()),arb(0))/c
    e1,eo,chi=assemble(U,G,o,mu/c,W=weighted(l3,lev));d1=comb_([arb(1)]*2,[der(f,0),der(f,1)]);d2=comb_([arb(1)]*2,[der(d1,0),der(d1,1)])
    w=line(f,True)+shell/2*line(d1,True)+shell**2/8*line(d2,True)+shell**3/6*c**3*U[3] # |f| on the whole shell, same expansion as in step
    S=lambda x:up(x).str(60);return S(eo),S(s2*chi),S(G[0]),S(G[1]),S(U[3]),S(w)
def step(a):
    """bounds at turn t: min and max of L on the shell, max of -dL/dx, -dL/dy"""
    t,b=a;ks=[k for k,v in enumerate(b) if v];cs=[arb(b[k])*(-arb(fam[k][0])/c*s2*t).exp() for k in ks];P=comb_(cs,[fam[k][1] for k in ks]);N={k:-v for k,v in P.items()}
    X,Y=der(N,0),der(N,1);u3=sum((abs(v)*arb(Z[k][4]) for v,k in zip(cs,ks)),arb(0))
    # point (x,y) of the shell -> foot (x-h/2,y-h/2) on x+y=1, h<=shell: L(point)=L(foot)+h/2 T1+h^2/8 T2+rest, |rest|<=h^3/48*8 c^3 U3, Tm=(dx+dy)^m L at the foot
    one1=[arb(1)]*2;d1=comb_(one1,[der(P,0),der(P,1)]);d2=comb_(one1,[der(d1,0),der(d1,1)]);r=shell**2/8*line(d2,True)+shell**3/6*c**3*u3
    hi=line(P,False);lo=-line(N,False);pos=shell/2*line(d1,False)+r;neg=shell/2*line({k:-v for k,v in d1.items()},False)+r;return float(lo.lower()),F(hi),F(sup(X,200,lo=True)/c),F(sup(Y,200,lo=True)/c),max(0.,F(pos)),max(0.,F(neg))
def run(n,sens):
    K=len(fam);mus=np.array([float(m) for m,_ in fam])/float(c)*float(s2);T1=7.35/float(c)*float(s2)*n
    tg=sorted({0,n}|{int(n*x) for x in np.linspace(0,1,70)}|{int(n*x/T1) for x in np.geomspace(1e-4,.7,100) if x<T1})
    g=40;pts=[(i/g,j/g) for i in range(g+1) for j in range(g+1-i)]+[((i+.5)/200,0.) for i in range(200)]
    def val(f,X,Y):
        v=np.zeros(len(X),dtype=np.longdouble);PX=[np.ones(len(X),dtype=np.longdouble)];PY=[PX[0]]
        for _ in range(max((i+j for i,j in f),default=0)): PX.append(PX[-1]*X);PY.append(PY[-1]*Y)
        for (i,j),a in f.items(): v+=np.longdouble(a.str(25,radius=False))*PX[i]*PY[j]
        return v.astype(float)
    X,Y=np.array(pts).T;V=np.array([val(f,X,Y) for _,f in fam]).T
    rr=np.linspace(.01,1,50);dV=np.array([val(der(f,0),rr/2,rr/2)+val(der(f,1),rr/2,rr/2) for _,f in fam]).T
    E=lambda t:np.exp(-mus*t);sg_=sens # +1 upper bound, -1 lower bound
    f0=np.array([float(f[(0,0)]) for _,f in fam]);eo=np.array([F(z[0]) for z in Z]);chi=np.array([F(z[1]) for z in Z])
    grow=np.array([(1-np.exp(-m*n))/m if abs(m*n)>1e-12 else n for m in mus]);pen=eo*np.abs(grow)+chi+1e-12
    ta=np.array(tg);dt=np.diff(ta);cur=np.array([m*m*(np.exp(-m*ta[:-1])+np.exp(-m*ta[1:]))*dt**2/8 for m in mus]) # K x intervals
    gx=np.array([2*F(de[0]*z[2]+de[1]*z[3]) for z in Z]);pen=pen+PB*cur.max(1)+(cur*dt).sum(1)*gx
    A=[-sg_*V];r=[np.zeros(len(V))];Tb=np.array([E(t) for t in tg]);A.append(-sg_*Tb);r.append(np.full(len(tg),-sg_*1.))
    tc=[tg[int(i)] for i in np.linspace(0,len(tg)-1,25)];A+=[-dV*E(t) for t in tc];r+=[np.full(len(dV),.01/(t/n+.01)) for t in tc]
    A=np.vstack(A);r=np.concatenate(r);obj=sg_*f0*E(n)
    sc=np.maximum(np.abs(np.vstack([V,Tb])).max(0),1e-300);A=A/sc;obj=obj/sc;pen=pen/sc
    res=linprog(np.r_[obj+pen,-obj+pen],A_ub=np.hstack([A,-A]),b_ub=r,bounds=(0,None),method='highs');assert res.status==0,res.message
    if '-v' in sys.argv: print(res.fun,[(round(float(m),1),'%.1e'%e,'%.1e'%p) for (m,_),e,p in zip(fam,eo,pen)])
    if not np.any(np.abs(res.x)>0):
        assert sens<0,'no upper bound proposed'
        return arb(0),[0.]*5,0
    b=(res.x[:K]-res.x[K:])/sc;b=[float(x) if abs(x*s)>1e-11 else 0. for x,s in zip(b,sc)]
    with Pool(4) as p: J=p.map(step,[(t,b) for t in tg],chunksize=2)
    ab=[abs(arb(x)) for x in b];q=lambda k,t:(-arb(fam[k][0])/c*s2*t).exp();v=arb(0);cum=arb(0)
    for (t,u,x,y) in zip(tg,tg[1:],J,J[1:]):
        # between two computed turns: linear interpolation, error (u-t)^2/8 * second time derivative
        m=[a*(arb(fam[k][0])/c*s2)**2*(q(k,t)+q(k,u))*arb(u-t)**2/8 if b[k] else arb(0) for k,a in enumerate(ab)]
        dv=sum((a*arb(z[5]) for a,z in zip(m,Z)),arb(0));bad=1-min(x[0],y[0])+max(x[5],y[5]) if sens>0 else max(x[1],y[1])-1+max(x[4],y[4]);w=arb(max(bad,0.))+dv;
        if '-v' in sys.argv and F(w)>.02: print('edge',t,u,'min/max %.4f %.4f ; %.4f %.4f'%(x[0],x[1],y[0],y[1]),'slopes',x[4],x[5],'interp',F(dv))
        v=w if w>v else v
        for i in(0,1): cum+=(de[i]+abs(DR[i])*s2)*(arb(max(x[2+i],y[2+i],0.))+sum((a*arb(z[2+i]) for a,z in zip(m,Z)),arb(0)))*(u-t)
    if '-v' in sys.argv: print('cum grad',F(cum),'eo',[('%.1f'%float(m),'%.1e'%x,'%.1e'%F(abs(arb(x))*arb(z[0])*n*(1+q(k,n)))) for k,((m,_),x,z) in enumerate(zip(fam,b,Z)) if x],[(t,'%.2e'%x[2],'%.2e'%x[3]) for t,x in list(zip(tg,J))[::12]])
    def geo(k): # sum of q^j, j<n
        m=arb(fam[k][0])/c*s2;return arb(n) if m==0 else up((1-q(k,n))/(1-(-m).exp()))
    cum+=sum((a*arb(z[0])*geo(k) for k,(a,z) in enumerate(zip(ab,Z)) if b[k]),arb(0));X=sum((a*arb(z[1])*(1+q(k,n)) for k,(a,z) in enumerate(zip(ab,Z)) if b[k]),arb(0))
    P=comb_([arb(-sens*x) for x in b],[f for _,f in fam]);e0=sup(P,500,lo=True,L=1+eta[0]+eta[1]+2*shell);e0=e0 if e0>0 else arb(0)
    val0=sum((arb(x)*q(k,n)*fam[k][1][(0,0)] for k,x in enumerate(b) if x),arb(0));tot=cum+X+e0;assert v<H
    # L>=1-v (or <=1+v) on the shell: divide by 1-v (or 1+v)
    return (val0+sens*tot)/(1-sens*v)+sens*arb(n)*arb('1e-29'),[F(z) for z in(val0,cum,X,e0,v)],sum(x!=0 for x in b)
if __name__=='__main__':
    out={n:[] for n in NN}
    for sens,fn in((1,sys.argv[3]),(-1,sys.argv[4])):
        fam=load(fn)
        for i in(0,1): assert (common.DR[i]*s2>=de[i] if sens>0 else common.DR[i]*s2<=-de[i]),'drift'
        import json,os
        ca=fn+'.info'
        if os.path.exists(ca) and '-v' in sys.argv: Zs=json.load(open(ca)) # debugging only
        else:
            with Pool(4) as p: Zs=p.map(info,range(len(fam)),chunksize=1)
            json.dump(Zs,open(ca,'w'))
        Z=[[arb(x) for x in z] for z in Zs]
        for n in NN:
            r,d,m=run(n,sens);out[n].append(float(r.upper() if sens>0 else r.lower()));print('   n=%.0e %s %.6f  [value %.6f cumulated %.1e corr %.1e t=0 %.1e edge %.1e, %d functions] %.0fs'%(n,'loss <=' if sens>0 else 'loss >=',out[n][-1],*d,m,time.time()-t0),flush=True)
    for n in NN: print('sigma=%s n=%.0e  exit from K in [%.5f ; %.5f]'%(sys.argv[2],n,max(out[n][1],0),out[n][0]))
