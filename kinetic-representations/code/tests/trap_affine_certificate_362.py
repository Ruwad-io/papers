"""§362. Vérificateur exact des transformations, des taux et du cône positif.

Sans trajectoires numériques. Les DAG à coefficients positifs ci-dessous
représentent des polynômes en les 16 écarts aux faces.
"""
from functools import lru_cache
from itertools import product
from math import prod
import sympy as sp

R = sp.Rational
e = R(1,64)
delta = 75*e**2
v = sp.Symbol("v")
q = sp.symbols("q:3")
d = sp.symbols("d:3")
B = sp.Symbol("B")
X = sp.Matrix([v,*q,*d,B])
signs = list(product((-1,1), repeat=4))
directions = [c for c in product((1,-1),repeat=3) if prod(c)==1]
W = delta*(1-v)
base = (R(5,4)*e,)*3 + (R(7,2),)
cap = (R(7,4)*e,)*3 + (R(9,2),)
Y = [v,1-v]
for a in q:
    Y += [a,2*e-a]
for a,l,u in zip((*d,B),base,cap):
    Y += [a-l+W,u-a+W]
Y = sp.Matrix(Y)
Jy = Y.jacobian(X)
assert Jy.rank()==8 and Y.shape==(16,1)
norm = sp.Matrix([1+8*delta]+[1]*15)
assert (norm.T*Jy).is_zero_matrix

def equal(a,b=0):
    assert sp.expand(a-b)==0,sp.expand(a-b)

def avg(z):
    return sum(z,sp.S(0))/4

def raw_field():
    """Gradient d'origine, évalué indépendamment du développement par signes."""
    y = [v*t for t in q]
    H = [v*(a+b) for a,b in zip(d,y)]
    b = [B-sum(a*h for a,h in zip(c,H)) for c in directions]
    P = [prod(1+a*t for a,t in zip(c,y)) for c in directions]
    Bp = v*avg(u*(p-1) for u,p in zip(b,P))
    qp, dp = [], []
    for i in range(3):
        F = avg(u*c[i]*p*prod(1+c[j]*y[j] for j in range(3) if i!=j)
                for c,p,u in zip(directions,P,b))
        J = avg(u*c[i]*p for c,p,u in zip(directions,P,b))
        qp.append(sp.cancel(y[i]-F/v))
        dp.append(sp.expand(F-J))
    return (qp,dp+[sp.expand(Bp)])

# Pour 0 <= f <= M, mémoriser deux circuits donnant f et M-f.
# Toutes les entrées sont soit un écart Y_i, soit une constante non négative.
nodes = []
@lru_cache(None)
def gate(op,*args):
    if op=='c':
        assert len(args)==1 and args[0].is_Rational and args[0]>=0
    elif op=='y':
        assert 0<=args[0]<16
    else:
        assert op in ('+','*') and len(args)==2
        assert all(0<=i<len(nodes) for i in args)
    nodes.append((op,args))
    return len(nodes)-1

def c(x):return gate('c',sp.Rational(x))
def leaf(i):return gate('y',i)
def add(a,b):return gate('+',a,b)
def mul(a,b):return gate('*',a,b)
def form(a,b,scale):return add(a,mul(c(scale),b))

def reduce_circuit():
    # Valeur exacte du circuit sur le plan affine Y=g(X).
    values=[]
    for op,args in nodes:
        if op=='c': z=args[0]
        elif op=='y': z=Y[args[0]]
        elif op=='+': z=values[args[0]]+values[args[1]]
        else: z=values[args[0]]*values[args[1]]
        values.append(sp.expand(z))
    return values

class Pair:
    def __init__(self,pos,neg,bound):
        self.p,self.n,self.u=pos,neg,sp.Rational(bound)
    def __add__(self,y):
        if not isinstance(y,Pair):y=constant(y)
        return Pair(add(self.p,y.p),add(self.n,y.n),self.u+y.u)
    def __mul__(self,y):
        if not isinstance(y,Pair):y=constant(y)
        return Pair(mul(self.p,y.p),form(mul(self.p,y.n),self.n,y.u),self.u*y.u)
    __radd__=__add__
    __rmul__=__mul__
    def square(self):return self*self

def constant(t):return Pair(c(t),c(0),t)

def check_rates():
    qp,dp = raw_field()
    V = Pair(leaf(0),leaf(1),1)
    Q = [Pair(leaf(2+2*i),leaf(3+2*i),2*e) for i in range(3)]
    def positive_bound(i,u):
        # z=(borne basse - delta)+delta*v+Y_bas
        # u-z=(u-borne haute-delta)+delta*v+Y_haut
        return Pair(add(c(base[i]-delta),form(leaf(8+2*i),V.p,delta)),
                    add(c(u-cap[i]-delta),form(leaf(9+2*i),V.p,delta)),u)
    D = [positive_bound(i,cap[i]+delta) for i in range(3)]
    BB = positive_bound(3,R(452,100))
    bsmall=add(c(base[3]-delta-R(348,100)),form(leaf(14),V.p,delta))
    y = [V*u for u in Q]
    H0 = [u+w for u,w in zip(D,y)]
    for i,h in enumerate(H0):
        assert h.u<=5*e
    def T(i,g):
        j,k=(i+1)%3,(i+2)%3
        P0=Q[j].square()+Q[k].square()+V.square()*Q[j].square()*Q[k].square()
        Pj=Q[j]*(2-g+2*y[k].square())
        Pk=Q[k]*(2-g+2*y[j].square())
        Pi=(4-g)*Q[j]*Q[k]
        yes=BB*(y[i]*P0+Pi)
        no=V*H0[i]*(P0+y[i]*Pi)+(H0[k]+y[i]*H0[j])*Pj+(H0[j]+y[i]*H0[k])*Pk
        return yes,no
    def shifted(pos,neg,r):
        # Deux circuits explicites pour delta ± (pos-neg).
        assert pos.u<r*e**2 and neg.u<r*e**2
        return (add(c(delta-neg.u),add(pos.p,neg.n)),
                add(c(delta-pos.u),add(neg.p,pos.n)))
    pairs=[]
    for i in range(3):
        P,N=T(i,0)
        assert P.u<74*e**2 and N.u<42*e**2
        tp,tm=shifted(P,N,74)
        low=add(c(base[i]-delta),add(leaf(8+2*i),mul(V.p,tm)))
        high=add(c(2*e*(R(348,100)-2)-cap[i]-delta),
                 add(form(leaf(9+2*i),bsmall,2*e),form(mul(V.p,tp),V.n,4*e)))
        pairs.append((mul(c(1/(2*e)),low),mul(c(1/(2*e)),high)))
    walls=[shifted(*T(i,1),74) for i in range(3)]
    yes=V*V*BB*prod(Q)
    no=V*sum(H0[i]*(Q[i]+V*Q[(i+1)%3]*Q[(i+2)%3]) for i in range(3))
    walls.append(shifted(yes,no,32))
    values=reduce_circuit()
    for i,(l,h) in enumerate(pairs):
        plus,minus=values[l],values[h]
        equal(plus+minus,B-2*v)
        equal(plus*(2*e-q[i])-minus*q[i],qp[i])
    for i,(l,h) in enumerate(walls):
        equal(values[l]+values[h],2*delta)
        equal(v*v*(values[l]-delta),dp[i])
    # Vérifier les moments du produit S des quatre signes sans le développer
    # en 16 écarts, puis construire ses 16 circuits à coefficients positifs.
    r=sp.symbols('r:4')
    S={s:prod((1+a*t)/2 for a,t in zip(s,r)) for s in signs}
    equal(sum(S.values()),1)
    for i in range(4):
        equal(sum(a[i]*S[a] for a in signs),r[i])
    for a in signs:
        t=V.p
        for sign,(l,h) in zip(a,walls):
            t=mul(t,mul(c(1/(2*delta)),l if sign==1 else h))
    assert 3*(cap[3]+delta)<14
    print("22 taux vérifiés. Circuit positif partagé de",len(nodes),"nœuds, constante de majoration 14.")
    print("Masse affine conservée",sp.expand((norm.T*Y)[0]))
    return pairs,walls

def check_matrices():
    e0=sp.eye(16)
    def verify(Rm,target):
        assert min(Rm)>=0 and Rm*Rm==Rm and norm.T*Rm==norm.T
        assert (Y.xreplace(dict(zip(X,target)))-Rm*Y).applyfunc(sp.expand).is_zero_matrix
        # Préservation des huit formes linéaires qui fixent le plan Y.
        for h in Jy.T.nullspace():
            assert h.T*Rm==h.T
    MR={}
    for s in signs:
        target=[0,*q]+[z+delta*v*a for z,a in zip((*d,B),s)]
        M=e0.copy()
        M[0,0]=0
        M[1,0]=1
        for i,k in enumerate(s):
            M[8+2*i,0]=delta*(1+k)
            M[9+2*i,0]=delta*(1-k)
        verify(M,target)
        MR[s]=M
    MQ={}
    for i in range(3):
        for k in (0,1):
            M=e0.copy()
            a=2+2*i+(1-k)
            b=2+2*i+k
            M[a,b]=1
            M[b,b]=0
            target=list(X)
            target[i+1]=2*e*k
            verify(M,target)
            MQ[i,k]=M
    for A in MR.values():
        for C in MR.values():assert A*C==C
        for C in MQ.values():assert A*C==C*A
    for (i,k),A in MQ.items():
        for (j,m),C in MQ.items():assert A*C==(A if i==j else C*A)
    transforms=set()
    initial=Y.xreplace(dict(zip(X,(1,e,e,e,R(3,128),R(3,128),R(3,128),4))))
    orbit=set()
    for M in [e0,*MR.values()]:
        for sel in product((None,0,1),repeat=3):
            T=M
            for i,k in enumerate(sel):
                if k is not None:T=MQ[i,k]*T
            transforms.add(tuple(T))
            orbit.add(tuple(T*initial))
    assert len(orbit)==len(transforms)==459
    print("22 matrices positives au sens large. 8 relations conservées. 459 produits avec l’identité.")
    print("459 points distincts depuis le centre choisi. 8 + 128 = 136 sommets pour leur enveloppe.")

if __name__=="__main__":
    check_rates()
    check_matrices()
