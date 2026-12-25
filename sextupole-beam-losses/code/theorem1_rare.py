# Theorem 1, rare losses. Exponential bound: f>0, L f=kappa f, f=1 on the edge; P(loss in n turns) <= W(0)(e^{kappa s2}+e)^n/min(edge)+n*4e-30
# usage: python3 theorem1_rare.py c sigma famH.txt n1 n2 ...   (all errors are relative to f: Bernstein coefficients are compared term by term)
from common import *
fam=load(sys.argv[3]);assert DR[0]*s2>=de[0] and DR[1]*s2>=de[1],'drift too small' # the added drift absorbs delta.grad f, since grad f>=0 (tested)
NN=[int(float(x)) for x in sys.argv[4:]]
# domain of (I1,I2): {I2<=y1: I1>=-eps1} and {I2>=y1: I1>=-ETA1}, two triangles
y1=arb(M['PETIT'][0])/c;eps1=arb(M['PETIT'][1])/c+arb('1e-9');assert (de[0]+de[1])/c<arb('1e-10') # margin: the union is not convex, a segment of length delta may leave it near the corner
BOX=[(-eps1,-eta[1]),(-eta[0],y1)]
def ratios(k):
    mu,f=fam[k];n=max(i+j for i,j in f)+230;bf=[]
    for bx in BOX:
        b=bern(f,*bx,top-bx[0]-bx[1],n);bf.append([b[i,j] for i in range(n+1) for j in range(n+1-i)])
    assert all(x>0 for v in bf for x in v),'positivity'
    def rat(P):
        m=arb(0)
        for bx,w in zip(BOX,bf):
            b=bern(P,*bx,top-bx[0]-bx[1],n);t=0
            for i in range(n+1):
                for j in range(n+1-i):
                    v=up(abs(b[i,j])/w[t]);t+=1
                    if v>m: m=v
        return m
    for bx in BOX: # grad f>=0
        for d in(0,1):
            b=bern(der(f,d),*bx,top-bx[0]-bx[1],n);assert all(b[i,j]>=0 for i in range(n+1) for j in range(n+1-i)),'monotonicity'
    lev=[der(f,0),der(f,1)];G=[up(rat(p)/c) for p in lev];U=[arb(1),up(max(G,key=F))]
    for m in(2,3,4): lev=[der(lev[0],0)]+[der(q,1) for q in lev];U.append(up(max((rat(p) for p in lev),key=F)/c**m))
    o=rat(ode(arb(mu),f))/c;lo=-line({k:-v for k,v in f.items()},False)
    S=lambda x:x.str(60);return [S(x) for x in(*G,*U,o,lo)]
if __name__=='__main__':
    with Pool(4) as p: Z=[[arb(x) for x in z] for z in p.map(ratios,range(len(fam)))]
    print('sigma=%s c=%s'%(sys.argv[2],sys.argv[1]))
    for n in NN:
        best=None
        for (mu,f),z in zip(fam,Z):
            G,U,o,lo=z[:2],z[2:7],z[7],z[8];mu=arb(mu)/c;hh=((G[0]+G[1])*shell*c).exp();e1,eo,chi=assemble(U,G,o,mu,hh);x=s2*chi;assert x<H and lo>0
            e=eo/(1-x);q=(-mu*s2).exp()+e;P=up(f[(0,0)]*(1+x)*(q.log()*n).exp()*hh/(lo*(1-x))+arb(n)*arb('4e-30'))
            if best is None or P<best[0]: best=(P,f,e,n*e,mu)
        print('  n=%.0e  LOSS <= %.3e   [z=%.1f, cumulated relative error %.3f, %.0fs]'%(n,F(best[0]),float((-2*best[4]*c).sqrt().mid()),F(best[3]),time.time()-t0),flush=True)
