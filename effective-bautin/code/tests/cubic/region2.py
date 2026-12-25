"""Region II division (A = a >= 0 real, C = a*gamma, |gamma|<=1):
 p = b1 T1 + a^2 ga2 T2 + G3 T3 + G4 T4 + G5 T5 with
 G3 = a^2 d1 (3+ga1)(1-3ga1), G4 = a^2 b2 d1 ga1 (3+ga1), G5 = a^2 d1 ga1 (3+ga1)(4a^2ga1^2 - d1^2 - d2^2)."""
import flint, sys, json, time
from alg import *
from region1 import norm
N=['a','ga1','ga2','b1','b2','d1','d2']
ctx=mkctx(N); a,ga1,ga2,b1,b2,d1,d2=ctx.gens(); Z=ctx.from_dict({})
def S(p,**kw): return p.subs({k:Q(v) for k,v in kw.items()})
G3=a**2*d1*(3+ga1)*(1-3*ga1)
G4=a**2*b2*d1*ga1*(3+ga1)
G5=a**2*d1*ga1*(3+ga1)*(4*a**2*ga1**2-d1**2-d2**2)
third=Q(1,3)
def divide(p):
    p1=S(p,b1=0); T1,r=divmod(p-p1,b1); assert r==0
    pt,r=divmod(p1,a**2); assert r==0, "a^2 does not divide"
    q=S(pt,ga2=0); T2,r=divmod(pt-q,ga2); assert r==0
    U,r=divmod(q,d1*(3+ga1)); assert r==0, "q not divisible by d1(3+ga1)"
    U0=S(U,ga1=third); Up,r=divmod(U-U0,ga1-third); assert r==0
    W=S(U0,b2=0); V,r=divmod(U0-W,b2); assert r==0
    Y,r=divmod(W,4*a**2*Q(1,9)-d1**2-d2**2); assert r==0, "quadric"
    T3=-third*Up+b2*V+(4*a**2*Q(1,9)*(1+3*ga1+9*ga1**2)-d1**2-d2**2)*Y
    T4=3*V; T5=3*Y
    assert b1*T1+a**2*ga2*T2+G3*T3+G4*T4+G5*T5==p
    return T1,T2,T3,T4,T5
if __name__=='__main__':
    K=int(sys.argv[1]) if len(sys.argv)>1 else 10
    w=[1]*7
    v=focal_ctx(ctx,(a,Z),(b1,b2),(a*ga1,a*ga2),(d1,d2),K)
    res={}
    for k in range(1,K+1):
        T=divide(v[k]); ns=[norm(t,w) for t in T]
        res[k]=dict(v=str(norm(v[k],w)),T=[str(x) for x in ns])
        print(k,'|v|=%.4g'%norm(v[k],w),' '.join('%.4g'%x for x in ns), [str(t) for t in T] if k<=5 else '')
    json.dump(res,open('region2_norms_K%d.json'%K,'w'),indent=1)
