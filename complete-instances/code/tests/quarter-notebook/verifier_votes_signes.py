"""Tests indépendants du vote, de la marge et du remplissage sous le quart."""
from fractions import Fraction
from itertools import product
from random import Random
from collections import Counter
import decider_par_votes_signes as v
import verifier_signatures_projectives as p


def fabriquer(k,S,Y,brouiller=False):
    """Toutes les coordonnées de Y sont libres, les autres peuvent valoir 1."""
    N=1<<k
    def signe(a,b,c):
        if a in S:return a
        if b in S and c in S:
            if a==2 and (b not in Y or c not in Y):return -a
            return a
        if 2 in (a,b,c):
            if {a,b,c}=={2,4,6}:return a if a==2 else -a
            if a==2:return -a
        return a
    F=[(signe(a,b,c),signe(b,a,c),signe(c,a,b)) for a,b,c in p.lignes(k)]
    alea=Random(892)
    if brouiller:
        L=list(range(1,N))
        alea.shuffle(L)
        L=[0]+L
        F=[tuple(L[abs(i)]*(1 if i>0 else -1) for i in c) for c in F]
        alea.shuffle(F)
        Y={L[i] for i in Y}
        S={L[i] for i in S}
    assert all(any(a>0 and a not in Y for a in c) for c in F)
    return F,S,Y


def grandes():
    k=9
    N=1<<k
    S=set(range(1,N,2))
    Z=set(range(1,353,4))
    Y=S-Z
    assert len(Y)*16>5*N
    F,_,_=fabriquer(k,S,Y)
    assert v.coordonnees(N-1,F)==list(range(N))
    assert v.majorite(N-1,F) is None
    x,st=v.trouver(N-1,F)
    assert x is not None and v.lire(F,x)
    assert st['voie']=='perceptron' and st['profondeur']>0
    print('Majorité fausse, témoin retrouvé',N-1,len(F),len(Y),st,flush=True)
    from decider_par_sections_affines import resoudre
    z,voie=resoudre(N-1,F,Fraction(1,16))
    assert z==x and voie['voie']=='votes'
    # Un support maximal de quotient 16 qui ne loge dans aucun hyperplan affine propre.
    Q={1,2,4,8,15}
    k=7
    N=1<<k
    S={x for x in range(N) if x%16 in Q}
    Y=S-set(sorted(S)[:6])
    assert len(Y)>N*(Fraction(1,4)+Fraction(1,128))
    F,_,_=fabriquer(k,S,Y)
    L=v.coordonnees(N-1,F)
    assert any(set(A)==S for A in v.candidats(L,Fraction(1,128)))
    assert not any(all((j&i).bit_count()%2 for j in S) for i in range(1,N))
    st={'essais':0,'profondeur':0}
    z=v.essayer(N-1,F,sorted(S),256,st)
    assert z is not None and v.lire(F,z)
    print('Quotient 16 trouvé par le générateur',N-1,len(S),len(Y),st,flush=True)


def marges():
    alea=Random(931)
    nb=0
    for k,Q,r in [(6,{1},2),(7,{1,2,4,8,15},16)]:
        N=1<<k
        S={i for i in range(N) if i%r in Q}
        for _ in range(30):
            Y=set(alea.sample(sorted(S),alea.randint(N//4+1,len(S))))
            for i in range(1,N):
                if i in S:continue
                P=[(a,a^i) for a in S if a^i in S and a<a^i]
                # Valeurs délibérément défavorables aux extrémités hors de Y.
                w={a:1 if a in Y else -1 for a in S}
                t=sum((w[a]+w[b])*(1 if a in Y and b in Y else alea.choice((-1,1)))
                      for a,b in P)
                assert t>=2*(len(Y)-N//4)
                nb+=1
    print(nb,'marges vérifiées en arithmétique entière')


def petits():
    alea=Random(322)
    k=4
    N=1<<k
    total=0
    for _ in range(16):
        S=set(range(1,N,2))
        Y=set(alea.sample(sorted(S),6))
        F,S,Y=fabriquer(k,S,Y,True)
        L=v.coordonnees(N-1,F)
        assert any(set(A)==S for A in v.candidats(L,Fraction(1,16)))
        # Vérifier les 64 choix indépendants directement.
        for w in product((0,1),repeat=len(Y)):
            x={i:1 for i in range(1,N)}
            x.update(zip(sorted(Y),w))
            assert v.lire(F,x)
            total+=1
        z=v.essayer(N-1,F,sorted(S),15,dict(essais=0,profondeur=0))
        assert z is not None and v.lire(F,z)
    print(total,'extensions vérifiées sur des points renumérotés')


def padding(F,extra=0):
    """Réduire toute 3-SAT stricte en laissant presque un quart du support libre."""
    deg=Counter(abs(a) for c in F for a in c)
    C=F if min(deg.values())>=3 else F*3
    k0,M0,copies0=p.codage(F)
    shift=extra+5
    k=k0+extra
    def agrandir(i):
        # Espace supplémentaire placé entre les deux indices et les cinq bits finaux.
        return ((i>>5)<<shift)+(i%32)
    copies={a:[agrandir(i) for i in T] for a,T in copies0.items()}
    actifs={i for T in copies.values() for i in T}
    A=1<<(k-2)
    B={i for i in actifs if 2*A<=i<3*A}
    D={i for i in actifs if i>=3*A}
    bloques={x^y for x in B for y in D}
    assert {i for i in actifs if A<=i<2*A}<=bloques
    # Toutes les classes non réservées du type 01 sont libres.
    libres={i for i in range(A,2*A) if i//32*32 not in bloques}
    marques={}
    def ecrire(c):
        I=p.support(c)
        assert I not in marques and I[0]^I[1]==I[2] and libres.isdisjoint(I)
        marques[I]=c
    for I,c in M0.items():
        if I[-1]<32 or not actifs.isdisjoint(agrandir(i) for i in I):
            ecrire(tuple(agrandir(abs(i))*(1 if i>0 else -1) for i in c))
    for debut in range(32,1<<k,32):
        if debut in libres:continue
        L=[i for i in range(debut,debut+32) if i not in actifs]
        for x,y in zip(L,L[1:]+L[:1]):ecrire((-x,y,x^y))
        ecrire((-L[0],-L[2],L[0]^L[2]))
    return k,marques,copies,libres


def verifier_padding():
    for C,e in [([(1,2,-3)]*3,0),(list(product((1,-1),(2,-2),(3,-3))),2),
                ([(1,2,-3)]*3,3)]:
        k,M,copies,libres=padding(C,e)
        ok=0
        for w in product((0,1),repeat=3):
            y=[0,*w]
            x=p.relever(k,copies,y)
            for i in libres:x[i]=1
            if all(p.evaluer(c,y) for c in C):
                assert all(p.evaluer(c,x) for c in M.values())
                if e==0:
                    assert all(p.evaluer(c,x) for c in p.generer(k,M))
                ok+=1
            else:assert any(not p.evaluer(c,x) for c in M.values())
        assert len(libres)==(1<<(k-2))-32*len(C)**2
        print('Remplissage',k,(1<<k)-1,len(libres),'libres, mots source',ok,flush=True)


def exceptions():
    # Les 31 bits pairs sont forcés au zéro. Le point 2 a un vote contraire
    # sur toutes les paires impaires qui le concernent. Il reste 16 binaires.
    F=[tuple(a*2 for a in c) for c in p.coeur()]
    for L in p.lignes(6):
        A=[i for i in L if i%2]
        if not A:continue
        j=A[0]^A[1]
        F.append((j if j==2 else -j,*A))
    assert len(F)==651 and v.majorite(63,F) is None
    S=list(range(1,64,2))
    st=dict(essais=0,profondeur=0)
    assert v.essayer(63,F,S,0,st) is None
    x=v.essayer(63,F,S,0,st,1)
    assert x is not None and all(x[i]==0 for i in range(2,64,2)) and v.lire(F,x)
    z,voie=v.trouver_nombre(63,F,Fraction(1,16))
    assert z is not None and v.lire(F,z) and voie['voie']=='petite taille'
    assert 3**16>2**20
    print('63 bits, 3^16 modèles, un vote exceptionnel traité',st,flush=True)


if __name__=='__main__':
    marges()
    petits()
    grandes()
    exceptions()
    verifier_padding()
