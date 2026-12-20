"""Trois procédures structurelles puis des projections de paires sur des totaux.
Une réponse INCONNU n'est jamais un rejet.
Format de mesure (module impair, liste de (indice, signe), second membre).
"""
from collections import Counter
from itertools import product
from math import isqrt
from random import Random
from projeter_paires_de_totaux import projeter,fano
from verifier_totaux_et_couplage import resoudre as coupler,correct
from verifier_etoiles_cachees import decider as etoiles,melange
from verifier_recouvrement_structure import resoudre as courtes,long_cycles
from lire_blocs_modulaires import lire_blocs,construire_blocs
from verifier_totaux_depuis_les_triplets import naeval


def structures(n,B):
    for p,a,b in B:
        if p<3 or not p%2 or not a or len(dict(a))!=len(a) or any(
                s not in (-1,1) or i<0 or i>=n for i,s in a):
            raise ValueError('ligne hors format')
    x=coupler(n,B)
    if x!='INCONNU':
        if x=='NON':return 'NON',None,'degrés'
        assert correct(x,B)
        return 'OUI',x,'degrés'
    # Pour les grandes valeurs en binaire, éviter un coût en racine du module.
    limite=max(7,n,sum(len(a) for p,a,b in B))
    if any(p>limite**2 or any(p%i==0 for i in range(2,isqrt(p)+1)) for p in set(p for p,a,b in B)):
        return 'INCONNU',None,'corps non vérifié'
    x,stats=etoiles(n,B)
    if x!='INCONNU':
        if x=='NON':return 'NON',None,'étoiles'
        assert correct(x,B)
        return 'OUI',x,'étoiles'
    verdict,x,stats=courtes(n,B,h=3)
    if verdict=='OUI':assert correct(x,B)
    return verdict,x,'lignes courtes' if verdict!='INCONNU' else 'abstention'


def totaux(n,B):
    v,x,nom=structures(n,B)
    if v!='INCONNU':return v,x,nom
    return projeter(n,B)


def triplets(t):
    """Entrée issue des blocs de lire_blocs_modulaires, sans liste des sélecteurs."""
    if not __debug__:raise RuntimeError('Assertions nécessaires pour le lecteur')
    if not t or any(len(c)!=3 or len(set(map(abs,c)))!=3 or 0 in c for c in t):
        return 'INCONNU',None,'format'
    try:
        n,B,relever=lire_blocs(t)
    except (AssertionError, KeyError, ValueError, IndexError, StopIteration):
        return 'INCONNU',None,'forme de blocs absente'
    v,x,nom=totaux(n,B)
    if v!='OUI':return v,None,nom
    y=relever(x)
    assert all(naeval(c,y) for c in t)
    return v,y,nom


def petits():
    r=Random(51963)
    compte=Counter()
    details=Counter()
    for _ in range(300):
        n=r.randrange(4,10)
        B=[]
        mot=[r.randrange(2) for _ in range(n)]
        for j in range(r.randrange(2,10)):
            p=r.choice((3,5,7))
            row=[(i,r.choice((-1,1))) for i in r.sample(range(n),r.randrange(3,n+1))]
            b=sum(mot[i]*a for i,a in row)+int(r.random()<.3)
            B.append((p,row,b%p))
        vrai=any(correct(x,B) for x in product((0,1),repeat=n))
        v,x,nom=totaux(n,B)
        assert v=='INCONNU' or (v=='OUI')==vrai
        compte[vrai,v]+=1
        details[nom,v]+=1
    print("300 essais sur les totaux",compte)
    print(details)
    assert totaux(14,fano())[0]=="INCONNU"
    # Trois sommes exactes du contre-exemple à une base totalement unimodulaire.
    B=[(p,[(i,1),(j,1),(k,1)],1) for i,j,k in ((0,1,3),(1,2,4),(0,2,5)) for p in (3,5)]
    assert courtes(6,B)[0]=='INCONNU' and totaux(6,B)[0]=='OUI'
    t=construire_blocs(6,B,r)
    v,x,nom=triplets(t)
    assert v=='OUI'
    print("Triangle et privés",len(t),v,nom)
    from itertools import combinations
    for m in (9,10):
        E=list(combinations(range(m),2))
        B=melange(m,E,(3,5),[1]*m,r)
        t=construire_blocs(len(E),B,r)
        v,x,nom=triplets(t)
        assert nom=='étoiles' and v==('OUI' if m==10 else 'NON')
        print("Étoiles",m,len(t),v,nom)
    for non in (False,True):
        n,B=long_cycles(6,non)
        t=construire_blocs(n,B,r)
        v,x,nom=triplets(t)
        assert v==('NON' if non else 'OUI') and nom=='lignes courtes'
        print("Cycles",len(t),v,nom)


if __name__=='__main__':petits()
