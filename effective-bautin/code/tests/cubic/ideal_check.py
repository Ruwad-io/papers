"""C-real frame (C = c1 real): Groebner basis of (v1..v5), membership of v6..v12,
and radicality: (v1..v5) == I_R0 ∩ I_R ∩ I_H ∩ I_X  (intersection of prime ideals)."""
import sympy as sp, time
from focal import *
S=sp.symbols(VARS)
a1_,a2_,b1_,b2_,c1_,c2_,d1_,d2_=S
def tosym(p):
    return sp.Add(*[sp.Rational(int(c.p),int(c.q))*sp.Mul(*[S[i]**int(e) for i,e in enumerate(m)]) for m,c in zip(p.monoms(),p.coeffs())])
K=12
v=focal(K,(a1,a2),(b1,b2),(c1,Z),(d1,d2))
V=[sp.expand(tosym(v[k])) for k in range(1,K+1)]
gens=[a1_,a2_,b1_,b2_,c1_,d1_,d2_]
G=sp.groebner(V[:5],*gens,order='grevlex',domain='QQ')
print('reduced GB of (v1..v5):'); [print('  ',sp.factor(g)) for g in G.exprs]
for k in range(6,K+1):
    print('v_%d in (v1..v5):'%k, G.reduce(V[k-1])[1]==0)
# primes
IR0=[b1_,c1_,a1_**2*d1_-2*a1_*a2_*d2_-a2_**2*d1_]
IR=[b1_,a2_,d1_]
IH=[b1_,a2_,3*a1_+c1_]
IX=[b1_,b2_,a2_,a1_-3*c1_,d1_**2+d2_**2-4*c1_**2]
t=sp.Symbol('t')
def intersect(I,J):
    Gt=sp.groebner([t*f for f in I]+[(1-t)*g for g in J],t,*gens,order='lex')
    return [g for g in Gt.exprs if not g.has(t)]
t0=time.time()
J=intersect(IR,IH); J=intersect(J,IX); J=intersect(J,IR0)
GJ=sp.groebner(J,*gens,order='grevlex',domain='QQ')
print('intersection computed in %.1fs'%(time.time()-t0))
print('intersection generators:',[sp.factor(g) for g in GJ.exprs])
print('intersection ⊂ (v1..v5):', all(G.reduce(g)[1]==0 for g in GJ.exprs))
print('(v1..v5) ⊂ intersection:', all(GJ.reduce(g)[1]==0 for g in G.exprs))
print('each prime contains v1..v12:', all(sp.groebner(P,*gens,order='grevlex',domain='QQ').reduce(f)[1]==0 for P in (IR0,IR,IH,IX) for f in V))
