"""Lecture sur deux corps, agrégation des coûts, puis décision par cubes si nécessaire.
Dans resoudre(n,F), F explicite est réitérable et promise projective complète
avec noms 1..n. Une liste d'itérateurs de clauses n'est pas réitérable.
"""
from collections import defaultdict
from itertools import product
from verifier_changer_representation import brut, gauss, lire, dot, Forme
from decision_par_cubes_additifs import decider


def normes(q, d):
    return [v for v in product(range(q), repeat=d) if next((a for a in v if a), 0)==1]


def somme(a,b,c,q):
    return tuple((x+c*y)%q for x,y in zip(a,b))


def enveloppe(n,q,tables):
    """Chaque variable est une constante plus une ligne sur les paramètres libres."""
    piv={}
    mots=set(product(range(q),repeat=3))
    directions=normes(q,3)
    for I,interdits in tables.items():
        admis=mots-interdits
        if not admis:
            return None
        u=next(iter(admis))
        for a in directions:
            t=dot(a,u,q)
            if any(dot(a,w,q)!=t for w in admis):
                continue
            ligne=[0]*(n+1)
            for i,v in zip(I,a):
                ligne[i]=v
            ligne[n]=(-t)%q
            for j in range(n):
                b=ligne[j]
                if not b:
                    continue
                if j not in piv:
                    piv[j]=tuple((v*pow(b,-1,q))%q for v in ligne)
                    break
                ligne=somme(ligne,piv[j],-b,q)
            else:
                if ligne[n]:
                    return None
    d=n-len(piv)
    zero=(0,)*d
    libres=iter(range(d))
    X=[None]*n
    for i in reversed(range(n)):
        if i not in piv:
            j=next(libres)
            X[i]=(0,)+zero[:j]+(1,)+zero[j+1:]
        else:
            r=piv[i]
            v=((-r[n])%q,)+zero
            for j in range(i+1,n):
                if r[j]:
                    v=somme(v,X[j],-r[j],q)
            X[i]=v
    return X


def couts(q,X,tables):
    """Retourne q**3 fois le nombre de tables violées en potentiels de somme nulle."""
    d=len(X[0])-1
    directions=normes(q,3)
    poids=defaultdict(lambda:[0]*q)
    c=0
    for I,interdits in tables.items():
        c+=len(interdits)
        for a in directions:
            f=(0,)*(d+1)
            for i,v in zip(I,a):
                f=somme(f,X[i],v,q)
            b=next((v for v in f[1:] if v),0)
            if not b:
                c+=sum(q*(dot(a,w,q)==f[0])-1 for w in interdits)
                continue
            inv=pow(b,-1,q)
            L=tuple((v*inv)%q for v in f[1:])
            p=poids[L]
            for w in interdits:
                t=((dot(a,w,q)-f[0])*inv)%q
                for j in range(q):
                    p[j]+=q*(j==t)-1
    return c,{i:t for i,t in poids.items() if any(t)}


def base(q,L):
    """Réduire les directions. Chaque dépendance est portée par une ligne indépendante."""
    m=len(L)
    P={}
    B=[]
    H=[]
    for i,v in enumerate(L):
        e=(0,)*i+(1,)+(0,)*(m-i-1)
        for j in range(len(v)):
            b=v[j]
            if not b:
                continue
            if j not in P:
                a=pow(b,-1,q)
                P[j]=(tuple(x*a%q for x in v),tuple(x*a%q for x in e))
                B.append(i)
                break
            u,f=P[j]
            v=somme(v,u,-b,q)
            e=somme(e,f,-b,q)
        else:
            H.append(e)
    return B,H


def optimiser(q,d,poids,limite,stats):
    L=list(poids)
    m=len(L)
    B,H=base(q,L)
    stats.update(dimension=d,directions=m,rang=len(B),relations=len(H))
    if q**min(len(B),len(H))>limite:
        raise Forme
    def preimage(indices,valeurs):
        return gauss(q,[(dict(enumerate(L[i])),v) for i,v in zip(indices,valeurs)],d)
    if len(B)<=len(H):
        stats['voie']='base'
        def candidats():
            for vals in product(range(q),repeat=len(B)):
                x=preimage(B,vals)
                yield sum(poids[u][dot(u,x,q)] for u in L),x
        return min(candidats())
    stats['voie']='syndrome'
    zero=(0,)*len(H)
    T={zero:(0,())}
    for i,u in enumerate(L):
        suiv={}
        col=tuple(row[i] for row in H)
        for s,(val,w) in T.items():
            for a in range(q):
                t=somme(s,col,a,q)
                y=val+poids[u][a]
                if t not in suiv or suiv[t][0]>y:
                    suiv[t]=(y,w+(a,))
        T=suiv
    val,vals=T[zero]
    x=preimage(range(m),vals)
    assert x is not None
    return val,x


def table(q,n,tables,limite,stats):
    X=enveloppe(n,q,tables)
    if X is None:
        stats['voie']='incompatible'
        return None
    c,p=couts(q,X,tables)
    v,z=optimiser(q,len(X[0])-1,p,limite,stats)
    x=[(f[0]+dot(f[1:],z,q))%q for f in X]
    score=sum(tuple(x[i] for i in I) in interdits for I,interdits in tables.items())
    assert c+v==q**3*score
    stats['minimum']=score
    return x if score==0 else None


def lecteur(limite,stats):
    def calcul(q,groupes,T):
        t={I:w for (p,I),w in T.items() if p==q}
        stats[q]={}
        return table(q,len(groupes[q]),t,limite,stats[q])
    return calcul


def resoudre(n,F):
    """Retourne (modèle ou None, statistiques). Les petits cas passent directement aux cubes."""
    if n<3 or n&(n+1):
        raise ValueError('Attendu n=2^k-1, k au moins 2')
    if iter(F) is F:
        F=[tuple(c) for c in F]
    stats={}
    if n>=1023:
        v,x,_=brut(n,F,lecteur(n,stats))
        if v!='INCONNU':
            if x is not None:
                assert lire(F,x)
            return x,{'voie':'tables','branches':stats}
    x,d=decider(F)
    return x,{'voie':'cubes','recherche':d}
