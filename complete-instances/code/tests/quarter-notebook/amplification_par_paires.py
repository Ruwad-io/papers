"""Amplification au-dessus du quart, avec N-1 points étiquetés 1..N-1.
Le constructeur est compact. lignes() produit la formule entièrement explicite.
"""
from collections import Counter, defaultdict
from itertools import product
import verifier_signatures_projectives as base


class Amplification:
    def __init__(self,F,t,largeur=4):
        F=[tuple(c) for c in F]
        if (not F or any(len(c)!=3 or len(set(map(abs,c)))!=3 or 0 in c for c in F)
                or t<0 or largeur<2 or largeur&(largeur-1)):
            raise ValueError('3-CNF stricte requise, t>=0, largeur puissance de 2 >=2')
        deg=Counter(abs(a) for c in F for a in c)
        self.C=F if min(deg.values())>=3 else F*3
        self.m=len(self.C)
        self.u=1<<(self.m-1).bit_length()
        self.d=largeur*self.u
        self.t=t
        self.pas=self.u<<(t+5)
        self.q0=32*self.d*self.u
        self.q=self.d*self.pas
        self.N=4*self.q
        self.k=self.N.bit_length()-1
        self.r=self.u*32*((1<<t)-1)
        self.copies=defaultdict(list)
        self.speciales={}
        q=self.q
        for c in base.coeur():self.ajouter(c)
        for i,c in enumerate(self.C):
            a=q+i*self.pas
            b=2*q+(i<<(t+5))
            I=(a,b,a^b)
            for x,v in zip(c,I):self.copies[abs(x)].append(v)
            self.ajouter(tuple(v if x>0 else -v for x,v in zip(c,I)))
        self.signaux={v for L in self.copies.values() for v in L}
        for L in self.copies.values():
            assert len(L)>=3
            for a,b in zip(L,L[1:]+L[:1]):
                assert a^b not in self.signaux and a^b>=32
                self.ajouter((-a,b,a^b))
        # La grille W est le dernier champ. Le seul signal éventuel est à l'indice 0.
        self.motifs={}
        for premier in (0,1):
            R=list(range(premier,32))
            for a,b in zip(R,R[1:]+R[:1]):
                self.motifs[premier,min(a,b),max(a,b)]=(-1,1) if a<b else (1,-1)
            self.motifs[premier,premier,premier+2]=(-1,-1)

    def externe(self,i):
        return i>=2*self.q and ((i>>5)&((1<<self.t)-1))!=0

    def ajouter(self,c):
        I=base.support(c)
        a,b,d=I
        assert a>0 and a^b==d and I not in self.speciales
        assert not any(self.externe(i) for i in I)
        self.speciales[I]=tuple(sorted(c,key=abs))

    def clause(self,I):
        if I in self.speciales:return self.speciales[I]
        a,b,c=I
        if a<32<=b and not self.externe(b):
            debut=b&~31
            v=self.motifs.get((int(debut in self.signaux),b-debut,c-debut))
            if v:return a,b*v[0],c*v[1]
        if (a//self.q==1 and b//self.q==2 and c//self.q==3
                and self.externe(b) and a%self.pas==0):
            return a,-b,-c
        return -a,-b,-c

    def lignes(self):
        for I in base.lignes(self.k):yield self.clause(I)

    def classes(self):
        for j,e,w in product(range(self.u),range(1,1<<self.t),range(32)):
            reste=(j<<(self.t+5))+(e<<5)+w
            yield tuple(tuple(a*self.q+i*self.pas+reste for i in range(self.d))
                        for a in (2,3))

    def relever(self,x,choix=None):
        """Un motif (P,Q) de sous-ensembles de 0..d-1 par classe, facultatif."""
        z=[0]*self.N
        for i,L in self.copies.items():
            for j in L:z[j]=int(x[i])
        if choix is not None:
            for (B,C),(P,Q) in zip(self.classes(),choix,strict=True):
                for i in P:z[B[i]]=1
                for i in Q:z[C[i]]=1
        return z

    def actifs(self,x):
        return {i for i,c in enumerate(self.C) if x[abs(c[0])]}

    def facteur(self,A):
        """Nombre exact de mots du bloc. Exponentiel en |A|, uniquement pour contrôle."""
        # Parties non vides P,Q. Dès que b=min P est connu, Q est dans b+A.
        nb=0
        for b in range(self.d):
            L=sorted(b^a for a in A)
            for choix in range(1,1<<len(L)):
                commun=set(range(b+1,self.d))
                for j,v in enumerate(L):
                    if choix>>j&1:commun.intersection_update(v^a for a in A)
                nb+=1<<len(commun)
        return (1<<(self.d+1))-1+nb

    def retrouver_compte(self,Z):
        """Arrondi exact du nombre de mots sources à partir de Z, si le test suffit."""
        d=self.d
        r=self.r
        if 2*r*(1+d*d*(1<<(2*self.m-2)))*(1<<len(self.copies)) >= (1<<d):
            raise ValueError('Le test suffisant pour un arrondi exact échoue')
        b=r*(d+1)
        return (Z+(1<<(b-1)))>>b if b else Z


def parametres(m,alpha,largeur=4):
    """m après répétition éventuelle. alpha est une Fraction dans ]0,1[."""
    if not 0<alpha<1:raise ValueError('Exposant incorrect')
    u=1<<(m-1).bit_length()
    d=u*largeur
    q0=32*u*d
    t=0
    N=4*q0
    while N<32*d*q0 or N**(alpha.denominator-alpha.numerator)<=(16*d)**alpha.denominator:
        N*=2
        t+=1
    return t,N
