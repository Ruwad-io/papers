# exact: number of real x with F^n(x,y)=(x,y), Henon a=7/5,b=3/10, n=3,5
import sympy as sp, sys
x,y=sp.symbols('x y');a,b=sp.Rational(7,5),sp.Rational(3,10)
def fw(p): return sp.expand(1-a*p[0]**2+p[1]),sp.expand(b*p[0])
def bw(p): return sp.expand(p[1]/b),sp.expand(p[0]-1+a*(p[1]/b)**2)
def go(n):
    P=(x,y)
    for _ in range((n+1)//2):P=fw(P)
    R=(x,y)
    for _ in range(n//2):R=bw(R)
    e1=sp.Poly(P[0]-R[0],x,y);e2=sp.Poly(P[1]-R[1],x,y)
    r=sp.Poly(sp.resultant(e1,e2,y),x)
    sf=sp.Poly(sp.prod([f for f,_ in r.factor_list()[1]]),x)
    print('n',n,'deg',r.degree(),'factors',[(f.degree(),m) for f,m in r.factor_list()[1]],'real roots (Sturm)',sf.count_roots(),flush=True)
for n in map(int,sys.argv[1:] or (3,5)):go(n)
