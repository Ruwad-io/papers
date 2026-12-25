"""§367. Certificat d'un degré exact pour la dynamique du trapèze.

Contrôle les exemples par développement, les formules de concaténation par
récurrence finie et le système quadratique prolongé par identité symbolique.
La minoration pour tout N est la preuve sur la face y=0 dans la note.
"""
from functools import lru_cache
import sympy as sp

x,X,y,z=sp.symbols('x X y z')
P=sp.symbols('P')
vec=(x,X,y,z)

def four(a,b):
    return sp.Matrix((a,-a,b,a-b))

def check_kinetic(rates,vars):
    for amount,col in rates:
        poly=sp.Poly(amount,*vars)
        for exp,c in poly.terms():
            assert c>=0
            if c:
                for i,a in enumerate(col):
                    if a<0:assert exp[i]>0

def check(N):
    d=sp.Rational(1,N)
    t=1/(1+d)
    A=N*X**N+t*x*x
    B=t+sum((j+1)*X**(j-1) for j in range(1,N))
    C=N-t+sum((N-j-1)*X**j for j in range(1,N))
    terms=[(z*A,four(0,1)),(x*x*X*B,four(1,1)),(d*x*X*B,four(1,0)),
           (x*X*z*B,four(-1,0)),(x*X*y*B,four(-1,-1)),(x*y*C,four(0,-1))]
    check_kinetic(terms,vec)
    drift=sum((rate*u for rate,u in terms),sp.zeros(4,1))
    assert max(sp.Poly(c,*vec).total_degree() for c in drift)==N+1
    assert (drift.xreplace({X:1-x,z:d+x-y})-four(0,1-N*y)).applyfunc(sp.expand).is_zero_matrix
    # À l'origine, la borne inférieure est atteinte par z*N*X**N.
    surviving=[(m,c) for m,c in sp.Poly(drift[2],*vec).terms() if m[0]==m[2]==0]
    assert surviving==[((0,N,0,1),N)]
    assert sp.expand((d+x)*A+x*x*X*B-1).subs(X,1-x).expand()==0
    assert sp.expand(A+x*(C+X*B)-N).subs(X,1-x).expand()==0

def binary(k,T,mod=None):
    """x^k, somme, somme de coefficients croissants et décroissants."""
    def reduce(n):
        return n%mod if mod else n
    def merge(m,n,first,second):
        a,b,c,d=first
        A,B,C,D=second
        return tuple(map(reduce,(a*A,b+a*B,c+a*(C+m*B),d+n*b+a*D)))
    @lru_cache(None)
    def f(j):
        if j==0:return (1,0,0,0)
        if j==1:return (T,1,1,1)
        if j%2:return merge(j-1,1,f(j-1),f(1))
        return merge(j//2,j//2,f(j//2),f(j//2))
    t=f(k)
    return t,f.cache_info().currsize

def auxiliary():
    N=sp.symbols('N',positive=True)
    U,V=sp.symbols('U V')
    terms=[(N*z*U,four(0,1)),(N*y*V,four(0,-1))]
    # Positivité de N avant appel au vérificateur de termes.
    check_kinetic(terms,(x,X,y,z,U,V))
    drift=sum((rate*u for rate,u in terms),sp.zeros(4,1))
    use={U:1/(1+N*x),V:N*x/(1+N*x),z:1/N+x-y}
    assert (drift.xreplace(use)-four(0,1-N*y)).applyfunc(sp.cancel).is_zero_matrix
    # Coût local. Les deux variables peuvent être initialisées au bord x=0,1.
    assert sp.cancel(use[U]+use[V])==1
    assert sp.cancel(use[U]*(1/N+x)-1/N)==0

def doubled():
    for k in range(50):
        (p,s,f,g),count=binary(k,P)
        ref=(P**k,sum(P**i for i in range(k)),sum((i+1)*P**i for i in range(k)),
             sum((k-i)*P**i for i in range(k)))
        assert all(sp.expand(a-b)==0 for a,b in zip((p,s,f,g),ref))
    # Contrôles de circuit pour un degré immense, sans déployer de monômes.
    runs=0
    for bit in (1,2,7,32,63,128):
        N=2**bit
        for t in (0,1,7,984):
            for m in (1000000007,1000000009):
                if (N+1)%m==0:continue
                x=(1-t)%m
                tau=(N*pow(N+1,-1,m))%m
                d=pow(N,-1,m)
                (p,_,_,_),n0=binary(N,t,m)
                (_,s,f,_),n1=binary(N-1,t,m)
                (_,_,_,g),n2=binary(N-2,t,m)
                assert max(n0,n1,n2)<=2*bit+2
                A=N*p+tau*x*x
                B=tau+f+s
                C=N-tau+t*g
                assert ((d+x)*A+x*x*t*B-1)%m==0
                assert (A+x*(C+t*B)-N)%m==0
                runs+=1
    print("Concaténation des quatre polynômes contrôlée de 0 à 49.")
    print("Vérifications modulaires de la représentation compacte",runs,"jusqu’à N = 2^128.")

if __name__=="__main__":
    for N in list(range(2,26))+[32,64,100]:
        check(N)
    print("27 champs contrôlés par développement. Chaque degré est N+1.")
    doubled()
    auxiliary()
    print("Deux coordonnées rationnelles supplémentaires. Identité quadratique pour N symbolique.")
