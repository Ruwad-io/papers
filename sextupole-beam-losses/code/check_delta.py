# Separate check of delta1, delta2 (theorem 3): DUMP=1 verify_invariants writes the coefficients of I o F (r1.bin, r2.bin). This polynomial is compared, at random
# complex points where zeta and zeta-bar are independent, with I(F(z)) computed directly with 240 bits; then the norm is recomputed without using verify_invariants.
# usage: python3 check_delta.py 1|2 [any: falsify one coefficient]
import sys,random,numpy as np
from flint import arb,acb,ctx
ctx.prec=240;R=.0669;k=int(sys.argv[1]);FALSIFY=len(sys.argv)>2
T=np.dtype([('e','<i4',4),('t','<f8',6)]);d=np.fromfile('r%d.bin'%k,dtype=T);d=d[(d['t'][:,0]!=0)|(d['t'][:,3]!=0)];I=[]
if FALSIFY: i=next(j for j in range(len(d)) if d['e'][j].sum()==12 and abs(d['t'][j,0])>1e-3);d['t'][i,0]*=1+1e-9;print('coefficient falsified by 1e-9:',d['e'][i],d['t'][i,0])
for l in open('inv.txt'):
    n,*e,r,i=l.split()
    if n=='I%d'%k:
        e=tuple(map(int,e));z=acb(arb(r).mid(),arb(i).mid());I.append((e,z))
        if e[0]!=e[1] or e[2]!=e[3]: I.append(((e[1],e[0],e[3],e[2]),z.conjugate()))
def ev(L,z):
    pw=[]
    for u in z:
        p=[acb(1)]
        for _ in range(90): p.append(acb((p[-1]*u).real.mid(),(p[-1]*u).imag.mid()))
        pw.append(p)
    A={}
    for e,c in L: q=(e[0],e[1]);A[q]=A.get(q,acb(0))+c*pw[2][e[2]]*pw[3][e[3]]
    return sum((c*pw[0][q[0]]*pw[1][q[1]] for q,c in A.items()),acb(0))
L=[(e,acb(arb(a)+arb(b)+arb(c),arb(p)+arb(q)+arb(r))) for e,(a,b,c,p,q,r) in zip(d['e'].tolist(),d['t'].tolist())]
rng=random.Random(7+k);w=lambda nu:acb(0,2*arb.pi()*arb(nu)).exp();w1,w2=w('0.31'),w('0.32')
for t in range(2):
    z=[acb(rng.uniform(-1,1),rng.uniform(-1,1))*R*.7 for _ in range(4)] # z1,b1,z2,b2 independent
    x,y=(z[0]+z[1])/2,(z[2]+z[3])/2;p=x*x-y*y;q=-2*x*y;j=acb(0,1)
    # P=p+x^2-y^2, zeta1=x-iP
    f=[(z[0]-j*p)*w1,(z[1]+j*p)/w1,(z[2]-j*q)*w2,(z[3]+j*q)/w2]
    a,b=ev(L,z),ev(I,f);print('I%d point %d: I(F) %.6e, gap %.1e'%(k,t,float(abs(b).mid()),float(abs(a-b).upper())),flush=True)
g={e:c for e,c in I};s=arb(0);n=0
from functools import lru_cache
@lru_cache(None)
def pd(p,q):
    t=p+q;v=arb(R)**t
    if p: v*=(arb(p)/t)**(arb(p)/2)
    if q: v*=(arb(q)/t)**(arb(q)/2)
    return v
seen=set()
for e,c in L:
    e=tuple(e);u=g.get(e)
    if u is not None: seen.add(e);c=c-u
    s+=abs(c)*pd(e[0]+e[1],e[2]+e[3]);n+=1
assert len(seen)==len(g)
print('delta%d recomputed = %s, %d terms'%(k,s.str(10),n))
