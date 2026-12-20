"""Lignes courtes communes à plusieurs corps. Dynamique exacte dans la boîte.
Les index des sélecteurs partent de 0. Une contrainte est (premier, [(index,signe)], demande).
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod
from fractions import Fraction
from random import Random
import sys


def ajouter(v,w,a,p=None):
    """Mettre v à v+a w en place."""
    if not a:return
    for i,c in w.items():
        u=v.get(i,0)+a*c
        if p:u%=p
        if u:v[i]=u
        else:v.pop(i,None)


def echelon(eqs,p=None):
    """Équations creuses, sur un corps premier ou sur les rationnels."""
    base={}
    for lhs,b in eqs:
        row=dict(lhs)
        if p:b%=p
        while row:
            i=min(row)
            if i not in base:
                k=row[i]
                if p:
                    a=pow(k,-1,p)
                    row={j:v*a%p for j,v in row.items()}
                    b=b*a%p
                elif k==-1:
                    row={j:-v for j,v in row.items()}
                    b=-b
                elif k!=1:
                    row={j:Fraction(v,k) for j,v in row.items()}
                    b=Fraction(b,k)
                base[i]=row,b
                break
            v,c=base[i]
            a=-row[i]
            ajouter(row,v,a,p)
            b+=a*c
            if p:b%=p
        else:
            if b:return None
    # Substitution arrière, les lignes déjà traitées n'ont plus de pivot extérieur.
    for i in sorted(base,reverse=True):
        row,b=base[i]
        for j in list(row):
            if j!=i and j in base:
                v,c=base[j]
                a=-row[j]
                ajouter(row,v,a,p)
                b+=a*c
                if p:b%=p
        base[i]=row,b
    return base


def courtes(n,blocs,h,stats,cap):
    """Empreintes des colonnes libres, pour éviter de tester tous les derniers signes."""
    par=defaultdict(list)
    for p,lhs,b in blocs:
        assert len(dict(lhs))==len(lhs) and all(0<=i<n and abs(a)==1 for i,a in lhs)
        par[p].append((lhs,b))
    ps=sorted(par)
    M=prod(ps)
    if M<=h:raise ValueError('Le produit des modules doit dépasser h.')
    mod=[]
    V=[[] for i in range(n)]
    constante=[0]*n
    stats['rangs']={}
    for p in ps:
        base=echelon(par[p],p)
        if base is None:
            stats['rejet']='contradiction modulaire'
            return None
        stats['rangs'][p]=len(base)
        libres=[i for i in range(n) if i not in base]
        mod.extend([p]*len(libres))
        poids=(M//p)*pow(M//p,-1,p)
        for i in range(n):
            if i in base:
                row,b=base[i]
                constante[i]+=poids*b
                V[i].extend((-row.get(k,0))%p for k in libres)
            else:
                V[i].extend(int(i==k) for k in libres)
    annule=defaultdict(list)
    for i in range(n):
        for s in (1,-1):
            annule[tuple((-s*a)%p for a,p in zip(V[i],mod))].append((i,s))
    lignes=[]
    for k in range(1,h+1):
        for prefixe in combinations(range(n),k-1):
            for signes in product((1,-1),repeat=max(k-2,0)):
                debut=tuple(zip(prefixe,(1,)+signes))
                if not debut:e=(0,)*len(mod)
                elif len(debut)==1:e=tuple(V[debut[0][0]])
                elif len(debut)==2:
                    (i,_),(j,s)=debut
                    e=tuple((a+s*b)%p for a,b,p in zip(V[i],V[j],mod))
                else:
                    e=tuple(sum(s*V[i][j] for i,s in debut)%p for j,p in enumerate(mod))
                for i,s in annule.get(e,()):
                    if (not debut and s<0) or (debut and i<=prefixe[-1]):continue
                    lhs=debut+((i,s),)
                    amplitude=sum(cap[j] for j,a in lhs)
                    if amplitude>=M:continue
                    lo=-sum(cap[j] for j,a in lhs if a<0)
                    b=lo+(sum(a*constante[j] for j,a in lhs)-lo)%M
                    if b>lo+amplitude:
                        stats['rejet']='intervalle court vide'
                        return None
                    lignes.append((lhs,b))
    stats['lignes']=len(lignes)
    return lignes


def dynamique(rows,b,n,stats,cap):
    """Décide la faisabilité pour une matrice TU. Le rejet est inconditionnel."""
    r=len(rows)
    borne=1+r*sum(max(abs(sum(cap[i]*min(0,a) for i,a in row)-c),
                      abs(sum(cap[i]*max(0,a) for i,a in row)-c))**2 for row,c in zip(rows,b))
    R=[0]*r
    for t in range(1,borne+1):
        stats['pas']+=1
        g=[0]*n
        for rk,row in zip(R,rows):
            if rk:
                for i,a in row:g[i]+=rk*a
        x=[v*int(u<0) for v,u in zip(cap,g)]
        if sum(v*min(0,u) for v,u in zip(cap,g))>sum(u*v for u,v in zip(R,b)):
            return False,None
        residu=[sum(a*x[i] for i,a in row)-c for row,c in zip(rows,b)]
        if not any(residu):return True,x
        R=[u+v for u,v in zip(R,residu)]
        if sum(map(abs,R))<t:return True,None
    raise ArithmeticError('Borne de la somme des résidus violée.')


def noyau(n,blocs,h,cap):
    """Modules premiers distincts entre couches, éventuellement répétés entre contraintes."""
    from sympy import isprime
    stats={'pas':0,'groupes':n}
    ps=sorted({p for p,_,_ in blocs})
    if not ps or any(not isprime(p) for p in ps):
        return 'INCONNU',None,stats
    h=min(h,n,prod(ps)-1)
    lignes=courtes(n,blocs,h,stats,cap)
    if lignes is None:return 'NON',None,stats
    base=echelon(lignes)
    if base is None:
        stats['rejet']='équations courtes incompatibles'
        return 'NON',None,stats
    stats['rang_exact']=len(base)
    stats['saturation']=all(len(echelon(lignes,p))==stats['rangs'][p] for p in ps)
    if any(v not in (-1,1) for row,b in base.values() for v in row.values()):
        stats['abstention']='pivot non unitaire'
        return 'INCONNU',None,stats
    if any(b!=int(b) for row,b in base.values()):
        stats['rejet']='second membre non entier'
        return 'NON',None,stats
    rows=[[(i,int(v)) for i,v in row.items()] for row,b in base.values()]
    b=[int(c) for _,c in base.values()]
    if any(not sum(min(0,a)*cap[i] for i,a in row)<=c<=sum(max(0,a)*cap[i] for i,a in row)
           for row,c in zip(rows,b)):
        stats['rejet']='ligne réduite hors intervalle'
        return 'NON',None,stats
    def verifier(x):
        if all(0<=v<=k for v,k in zip(x,cap)) and all(
                (sum(x[i]*s for i,s in lhs)-c)%p==0 for p,lhs,c in blocs):
            return 'OUI',x,stats
        return 'INCONNU',None,stats

    possible,x=dynamique(rows,b,n,stats,cap)
    if not possible:
        stats['rejet']='séparation entière'
        return 'NON',None,stats
    if x is not None:return verifier(x)
    fixe=[0]*n
    # Les variables hors pivots déterminent les autres coordonnées.
    for i in range(n):
        if i in base:continue
        suivant=[[(j,a) for j,a in row if j!=i] for row in rows]
        for val in range(cap[i]+1):
            essai=[c-val*sum(a for j,a in row if j==i) for c,row in zip(b,rows)]
            ok,z=dynamique(suivant,essai,n,stats,cap)
            if ok:
                fixe[i]=val
                b=essai
                if z is not None:
                    return verifier([a+u for a,u in zip(z,fixe)])
                break
        else:return 'INCONNU',None,stats
        rows=suivant
    for i,c in zip(base,b):fixe[i]=c
    return verifier(fixe)


def resoudre(n,blocs,h=3):
    """Colonnes de sélecteurs identiques à un signe près regroupées avant le calcul."""
    cols=[[] for i in range(n)]
    for j,(p,lhs,b) in enumerate(blocs):
        for i,s in lhs:cols[i].append((j,s))
    numero={}
    occ=defaultdict(list)
    for i,c in enumerate(cols):
        if not c:continue
        eps=c[0][1]
        typ=tuple((j,s*eps) for j,s in c)
        occ[numero.setdefault(typ,len(numero))].append((i,eps))
    cap=[len(occ[i]) for i in range(len(numero))]
    rows=[[] for _ in blocs]
    dec=[0]*len(blocs)
    for typ,k in numero.items():
        neg=sum(s<0 for i,s in occ[k])
        for j,s in typ:
            rows[j].append((k,s))
            dec[j]+=s*neg
    regroupe=[(p,rows[j],b+dec[j]) for j,(p,lhs,b) in enumerate(blocs)]
    verdict,z,stats=noyau(len(numero),regroupe,h,cap)
    if verdict!='OUI':return verdict,None,stats
    x=[0]*n
    for k,g in occ.items():
        for r,(i,s) in enumerate(g):x[i]=int(r<z[k])^(s<0)
    assert all((sum(x[i]*a for i,a in lhs)-b)%p==0 for p,lhs,b in blocs)
    return verdict,x,stats


def long_cycles(m,non=False,d=3):
    """Deux cycles longs par triangle choisi et par premier. Les détours diffèrent."""
    pos={e:k for k,e in enumerate(combinations(range(m),2))}
    rng=Random(1705)
    x=[5 if non else rng.randrange(d+1) for e in pos]
    blocs=[]
    for i,j,k in combinations(range(m),3):
        if i>=3:continue
        for p in (3,5):
            detour=[v for v in range(m) if v not in (i,j,k)]
            if p==5:detour.sort(key=lambda i:(i%2,i))
            for chemin in ([i,j,k]+detour,[i,k]+detour):
                row=[(pos[min(a,b),max(a,b)],1 if a<b else -1)
                     for a,b in zip(chemin,chemin[1:]+chemin[:1])]
                blocs.append((p,[(l*d+h,a) for l,a in row for h in range(d)],
                              sum(a*x[l] for l,a in row)%p))
    return len(pos)*d,blocs


def essai(m):
    from time import monotonic
    for non in (False,True):
        n,B=long_cycles(m,non)
        if m>=10:
            supports=[{tuple(sorted(i for i,s in row)) for p,row,b in B if p==q}
                      for q in (3,5)]
            assert not supports[0]&supports[1]
            assert sum(map(len,supports))==len(B)
            assert min(Counter(i for e in supports[0]|supports[1] for i in e).values())>=3
        if non:
            # Deux modèles séparés. En modulo 3 employer deux bits actifs sur trois.
            # En modulo 5 les mettre tous à zéro.
            assert all((sum(s*int(i%3<2 and p==3) for i,s in row)-b)%p==0
                       for p,row,b in B)
        t=monotonic()
        v,z,stat=resoudre(n,B)
        print('K',m,n,len(B),non,v,stat,round(monotonic()-t,3),flush=True)
        assert v==('NON' if non else 'OUI')
        assert stat['saturation'] and stat['lignes']==m*(m-1)*(m-2)//6


def triplets(m):
    from lire_blocs_modulaires import construire_blocs,lire_blocs
    for non in (False,True):
        n,B=long_cycles(m,non)
        t=construire_blocs(n,B,Random(53))
        N,blocs,relever=lire_blocs(t)
        v,x,stats=resoudre(N,blocs)
        bits=max(abs(i) for c in t for i in c)
        print('NAE',m,bits,len(t),v,stats,flush=True)
        assert N==n and v==('NON' if non else 'OUI')
        if x:assert len(relever(x))==bits
        del t,relever


def contre_exemple():
    B=[(p,[(i,1),(j,1),(k,1)],1) for i,j,k in ((0,1,3),(1,2,4),(0,2,5))
       for p in (3,5)]
    x=(0,0,0,1,1,1)
    assert all((sum(x[i]*s for i,s in row)-b)%p==0 for p,row,b in B)
    v,_,stats=resoudre(6,B)
    assert v=='INCONNU' and stats['saturation']
    print('Hors hypothèse',v,stats,flush=True)


def petits():
    rng=Random(51963)
    compte=Counter()
    for _ in range(300):
        n=rng.randrange(4,10)
        B=[]
        mot=[rng.randrange(2) for _ in range(n)]
        for j in range(rng.randrange(2,10)):
            p=rng.choice((3,5,7))
            row=[(i,rng.choice((-1,1))) for i in rng.sample(range(n),rng.randrange(3,n+1))]
            b=sum(mot[i]*a for i,a in row)+int(rng.random()<.3)
            B.append((p,row,b%p))
        vrai=any(all((sum(x[i]*s for i,s in row)-b)%p==0 for p,row,b in B)
                 for x in product((0,1),repeat=n))
        v,x,stats=resoudre(n,B)
        assert v=='INCONNU' or (v=='OUI')==vrai
        compte[vrai,v]+=1
    print('300 contrôles exhaustifs',compte,flush=True)


if __name__=='__main__':
    petits()
    contre_exemple()
    for m in (5,10,17):essai(m)
    triplets(6)
    if '--rapide' not in sys.argv:
        essai(32)
        triplets(10)
