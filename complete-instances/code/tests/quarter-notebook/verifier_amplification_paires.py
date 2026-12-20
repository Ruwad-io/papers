"""Contrôles structurels, comptage des choix externes et vérification de l'arrondi."""
from itertools import combinations,product
from fractions import Fraction
from random import Random
from math import log2
import verifier_signatures_projectives as base
from amplification_par_paires import Amplification,parametres


def facteur_independant(d,A):
    # Énumérer tous les mots du côté B, puis compter les bits encore permis de C.
    voisins=[sum(1<<(i^j) for j in range(d) if j not in A) for i in range(d)]
    interdit=[0]*(1<<d)
    nb=0
    for p in range(1<<d):
        j=p.bit_length()-1
        if j>=0:interdit[p]=interdit[p^(1<<j)]|voisins[j]
        nb+=1<<(d-interdit[p].bit_count())
    return nb


def controles_facteurs():
    F=Amplification([(1,-2,3)]*3,1)
    for mot in product((0,1),repeat=F.m):
        A={j for j,t in enumerate(mot) if t}
        nb=F.facteur(A)
        assert nb==facteur_independant(F.d,A)
        assert 2**(F.d+1)-1<=nb<2**(F.d+2)
    print('Huit masques, 524 288 mots du premier côté, facteurs exacts',flush=True)


def classes_et_copies():
    alea=Random(708)
    exemples=[[(1,2,-3)]*3,list(product((1,-1),(2,-2),(3,-3)))]
    for m in (1,2,4,5,7):
        exemples.append([tuple(j*alea.choice((1,-1)) for j in alea.sample(range(1,6),3)) for _ in range(m)])
    nb=0
    for C in exemples:
        F=Amplification(C,1)
        S=F.signaux
        assert len(S)==3*F.m
        assert {frozenset((a,b,a^b)) for a,b in combinations(S,2) if a^b in S}=={
            frozenset(I) for I in F.speciales if S.issuperset(I)}
        assert sum(1 for _ in F.classes())==F.r
        assert F.r*F.d==F.q-F.q0
        for B,D in F.classes():
            for a in [0,F.d-1]:
                for b in [0,F.d-1]:
                    x=B[a]^D[b]
                    assert x==F.q+(a^b)*F.pas
                    assert F.clause((x,B[a],D[b]))==(x,-B[a],-D[b])
        actives=[c for I,c in F.speciales.items() if not S.isdisjoint(I)]
        for mot in product((0,1),repeat=len(F.copies)):
            x=dict(zip(F.copies,mot))
            z=F.relever(x)
            assert all(base.evaluer(c,z) for c in actives)==all(base.evaluer(c,x) for c in C)
            nb+=1
    print(len(exemples),'sources, copies et classes,',nb,'mots sources',flush=True)


def lignes_completes():
    # Version d=8 pour réduire la taille du passage complet.
    F=Amplification([(1,2,-3)]*3,1,2)
    x={1:1,2:0,3:1}
    choix=[([0,1],[0,1]),(list(range(F.d)),[]),([],list(range(F.d)))]
    z=F.relever(x,[choix[i%3] for i in range(F.r)])
    n=F.N-1
    compte=0
    for c in F.lignes():
        assert any(z[abs(a)]==(a>0) for a in c)
        compte+=1
    assert compte==n*(n-1)//6
    print('Vérification complète',n,'bits,',compte,'clauses',flush=True)


def comptes():
    for C in [[(1,2,-3)]*3,[(1,2,3),(-1,-2,3),(1,-2,-3)],list(product((1,-1),(2,-2),(3,-3)))]:
        F=Amplification(C,6,8)
        nb=Z=0
        for w in product((0,1),repeat=3):
            x=[0,*w]
            if all(base.evaluer(c,x) for c in C):
                nb+=1
                Z+=F.facteur(F.actifs(x))**F.r
        assert F.retrouver_compte(Z)==nb
        if Z:assert Z.bit_length()-1>F.q
        print('N',F.N,'sources',nb,'arrondi',F.retrouver_compte(Z),
              'excès entier',Z.bit_length()-1-F.q if Z else 'sans objet',flush=True)
    F=Amplification([(1,2,-3)]*3,5)
    Z=sum(F.facteur(F.actifs([0,*w]))**F.r for w in product((0,1),repeat=3) if w!=(0,0,1))
    assert Z.bit_length()-1>F.q+512 and F.N==262144
    print('N',F.N,'d',F.d,'classes',F.r,'log2 Z',log2(Z),'quart',F.q,flush=True)
    for m in range(3,60):
        for alpha in (Fraction(1,3),Fraction(3,4),Fraction(99,100)):
            t,N=parametres(m,alpha)
            u=1<<(m-1).bit_length()
            d=4*u
            E=N//4//d-32*u
            assert E%2==0 and E//2>32*u*d
            assert (E//2-32*u*d)**alpha.denominator>N**alpha.numerator
    print('171 contrôles des tailles et inégalités en entiers')


if __name__=='__main__':
    assert base.compter(base.coeur(),set(range(1,32)))==1
    controles_facteurs()
    classes_et_copies()
    lignes_completes()
    comptes()
