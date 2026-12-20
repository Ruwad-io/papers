"""Formal Lyapunov recursion for z' = i z + A z^3 + B z^2 w + C z w^2 + D w^3 (w = zbar).
Complex numbers are pairs (re, im) of fmpq_mpoly in the real parameters.
v_k = coefficient of (zw)^{k+1} in Q H_{2k};  (J+Q)H = sum v_k (zw)^{k+1} + Q H_N.
"""
import flint, sys, pickle
VARS = ['a1','a2','b1','b2','c1','c2','d1','d2']
ctx = flint.fmpq_mpoly_ctx.get(VARS, 'degrevlex')
X = ctx.gens()
a1,a2,b1,b2,c1,c2,d1,d2 = X
Z = ctx.from_dict({})
def cadd(x,y): return (x[0]+y[0], x[1]+y[1])
def cmul(x,y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])
def cscal(s,x): return (s*x[0], s*x[1])
def conj(x): return (x[0], -x[1])

def make_field(A,B,C,D):
    zdot = {(3,0):A,(2,1):B,(1,2):C,(0,3):D}
    wdot = {(0,3):conj(A),(1,2):conj(B),(2,1):conj(C),(3,0):conj(D)}
    return zdot, wdot

def lie(H, zdot, wdot):
    out = {}
    for (l,m),h in H.items():
        if l:
            for (p,q),co in zdot.items():
                k=(l-1+p,m+q); out[k]=cadd(out.get(k,(Z,Z)), cscal(l, cmul(co,h)))
        if m:
            for (p,q),co in wdot.items():
                k=(l+p,m-1+q); out[k]=cadd(out.get(k,(Z,Z)), cscal(m, cmul(co,h)))
    return out

def focal(kmax, A,B,C,D, keepH=False):
    zdot,wdot = make_field(A,B,C,D)
    one = ctx.from_dict({(0,)*8:1})
    H = {(1,1):(one,Z)}
    v = {}; Hs={2:H}
    for k in range(1,kmax+1):
        QH = lie(H, zdot, wdot)       # degree 2k+2
        d = QH.get((k+1,k+1),(Z,Z))
        assert d[1]==0, "non-real focal value"
        v[k] = d[0]
        newH = {}
        for (l,m),co in QH.items():
            if l==m: continue
            # J h = i(l-m) h = -co  => h = -co/(i(l-m)) = i co/(l-m)
            newH[(l,m)] = cscal(flint.fmpq(1,l-m), (-co[1], co[0]))
        H = newH
        if keepH: Hs[2*k+2]=H
    return (v,Hs) if keepH else v

if __name__=='__main__':
    K = int(sys.argv[1]) if len(sys.argv)>1 else 7
    v = focal(K,(a1,a2),(b1,b2),(c1,c2),(d1,d2))
    for k in range(1,K+1):
        print(k, len(v[k]), str(v[k])[:300] if k<=3 else '')
