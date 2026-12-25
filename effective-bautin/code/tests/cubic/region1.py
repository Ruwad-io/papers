"""Region I division:  p = b1*T1 + c^2*al2*T2 + G3*T3,  G3 = c^2*d1*(3al1+1)*(al1-3)/3,
T3 = 3U/(al1-3) (power series in al1), where p|_{b1=0} = c^2 pt, pt|_{al2=0} = d1(3al1+1)U."""
import flint, sys, json, time
from alg import *
N=['al1','al2','b1','b2','c','d1','d2']
ctx=mkctx(N); al1,al2,b1,b2,c,d1,d2=ctx.gens(); Z=ctx.from_dict({})
def S(p,**kw): return p.subs({k:Q(v) for k,v in kw.items()})
G3=c**2*d1*(3*al1+1)*(al1-3)*Q(1,3)

def divide(p):
    p1=S(p,b1=0); T1=(p-p1)/b1; assert T1*b1==p-p1
    pt,r=divmod(p1,c**2); assert r==0, "c^2 does not divide"
    q=S(pt,al2=0); T2,r=divmod(pt-q,al2); assert r==0
    U,r=divmod(q,d1*(3*al1+1)); assert r==0, "q not divisible by d1(3al1+1)"
    return T1,T2,3*U      # T3 = (3U)/(al1-3)

def norm(p, w=None):
    s=Fr(0)
    for m,co in zip(p.monoms(),p.coeffs()):
        x=abs(Fr(int(co.p),int(co.q)))
        if w:
            for i,e in enumerate(m): x*=Fr(w[i])**int(e)
        s+=x
    return s

def norm_series(Nm, w):
    """Wiener norm of Nm/(al1-3) (expanded at al1=0), weights w (w[0] for al1, must be <3)."""
    # group by other monomials
    groups={}
    for m,co in zip(Nm.monoms(),Nm.coeffs()):
        groups.setdefault(tuple(int(x) for x in m[1:]),{})[int(m[0])]=Fr(int(co.p),int(co.q))
    w1=Fr(w[0]); tot=Fr(0)
    for rest,cs in groups.items():
        wr=Fr(1)
        for i,e in enumerate(rest): wr*=Fr(w[i+1])**int(e)
        dg=max(cs)
        # coefficient of al1^n of -sum_j al1^j 3^{-j-1} * N : t_n = -sum_{m<=n} c_m 3^{-(n-m+1)}
        s=Fr(0)
        for n in range(dg):
            t=-sum(cs.get(m,0)*Fr(1,3**(n-m+1)) for m in range(n+1)); s+=abs(t)*w1**n
        N3=sum(cm*Fr(3)**m for m,cm in cs.items())
        # n>=dg: t_n = -3^{-(n+1)} N3 ; sum_{n>=dg} |N3| 3^{-(n+1)} w1^n = |N3| w1^dg 3^{-dg-1}/(1-w1/3)
        s+=abs(N3)*w1**dg*Fr(1,3**(dg+1))/(1-w1/3)
        tot+=s*wr
    return tot

if __name__=='__main__':
    K=int(sys.argv[1]) if len(sys.argv)>1 else 10
    w=[1]*7
    t0=time.time()
    v=focal_ctx(ctx,(c*al1,c*al2),(b1,b2),(c,Z),(d1,d2),K)
    print('focal values computed',time.time()-t0)
    res={}
    for k in range(1,K+1):
        T1,T2,N3=divide(v[k])
        # exact check of identity  v = b1 T1 + c^2 al2 T2 + c^2 d1(3al1+1) U
        assert b1*T1+c**2*al2*T2+c**2*d1*(3*al1+1)*N3*Q(1,3)==v[k]
        n1,n2,n3=norm(T1,w),norm(T2,w),norm_series(N3,w)
        res[k]=dict(v=str(norm(v[k],w)),T1=str(n1),T2=str(n2),T3=str(n3))
        print(k,'|v|=%.4g |T1|=%.4g |T2|=%.4g |T3|=%.4g'%(norm(v[k],w),n1,n2,n3), (str(T1),str(T2),str(N3)) if k<=3 else '')
    json.dump(res,open('region1_norms_K%d.json'%K,'w'),indent=1)
