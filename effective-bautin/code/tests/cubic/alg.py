"""Exact algebra: focal values in region coordinates and division operators T_i.
Region I  (|A|<=|C|): C = c >= 0 real, A = c*alpha.      vars al1 al2 b1 b2 c d1 d2
Region II (|C|<=|A|): A = a >= 0 real, C = a*gamma.      vars a ga1 ga2 b1 b2 d1 d2
"""
import flint
from fractions import Fraction as Fr
Q=flint.fmpq

def mkctx(names): return flint.fmpq_mpoly_ctx.get(names,'lex')

def focal_ctx(ctx, A,B,C,D, kmax, keepH=False):
    Z=ctx.from_dict({})
    one=ctx.from_dict({(0,)*ctx.nvars():1})
    def cadd(x,y): return (x[0]+y[0], x[1]+y[1])
    def cmul(x,y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])
    def conj(x): return (x[0],-x[1])
    zdot={(3,0):A,(2,1):B,(1,2):C,(0,3):D}
    wdot={(0,3):conj(A),(1,2):conj(B),(2,1):conj(C),(3,0):conj(D)}
    H={(1,1):(one,Z)}; v={}; Hs={2:H}; QHs={}
    for k in range(1,kmax+1):
        out={}
        for (l,m),h in H.items():
            if l:
                for (p,q),co in zdot.items():
                    kk=(l-1+p,m+q); t=cmul(co,h); out[kk]=cadd(out.get(kk,(Z,Z)),(l*t[0],l*t[1]))
            if m:
                for (p,q),co in wdot.items():
                    kk=(l+p,m-1+q); t=cmul(co,h); out[kk]=cadd(out.get(kk,(Z,Z)),(m*t[0],m*t[1]))
        d=out.get((k+1,k+1),(Z,Z)); assert d[1]==0
        v[k]=d[0]
        if keepH: QHs[2*k+2]=out
        H={}
        for (l,m),co in out.items():
            if l==m: continue
            H[(l,m)]=(-co[1]*Q(1,l-m), co[0]*Q(1,l-m))
        if keepH: Hs[2*k+2]=H
    return (v,Hs,QHs) if keepH else v

def subs(p, ctx, idx, val):
    """substitute variable idx by rational val"""
    vals=[None]*ctx.nvars(); 
    return p.subs({ctx.names()[idx]:val}) if hasattr(p,'subs') else None
