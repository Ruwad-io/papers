"""Restrictions de tables sur F2 et F3, avec sections de petit rang et recalcul des enveloppes.

Les formes sont codées par deux masques, coefficients 1 et 2. Une ligne du système
est ((masque1,masque2), second_membre). Les bits sont numérotés depuis 0.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from verifier_changer_representation import Forme, Vide, brut, lire
from resoudre_signatures import enveloppe, couts, optimiser
from decision_par_cubes_additifs import decider

ZERO=(0,0)


def plus(q,u,v,a=1):
    """u+a*v avec a réduit modulo q."""
    if a==0:return u
    if q==2:return (u[0]^v[0],0)
    x,y=u
    z,t=v if a==1 else v[::-1]
    return (x&~(z|t))|(z&~(x|y))|(y&t),(y&~(z|t))|(t&~(x|y))|(x&z)


def combinaison(q,F,c):
    v=ZERO
    for u,a in zip(F,c):
        if a:v=plus(q,v,u,a)
    return v


def axe(u):
    i=(u[0]|u[1]).bit_length()-1
    return i,1 if u[0]>>i&1 else 2


def normal(u):
    return u if axe(u)[1]==1 else u[::-1]


def reduire(q,G,u,t=0):
    """Renvoie la forme résiduelle et la valeur ajustée dans u(x)=t."""
    rest=ZERO
    while u!=ZERO:
        i,a=axe(u)
        if i not in G:
            v=(1<<i,0)
            rest=plus(q,rest,v,a)
            u=plus(q,u,v,q-a)
        else:
            v,b=G[i]
            u=plus(q,u,v,q-a)
            t=(t-a*b)%q
    return rest,t


def ajouter(q,G,u,t=0):
    u,t=reduire(q,G,u,t)
    if u==ZERO:
        if t:raise Vide
        return False
    i,a=axe(u)
    G[i]=normal(u),a*t%q
    return True


def evaluer(q,u,z):
    return ((u[0]&z[0]).bit_count()+(u[1]&z[1]).bit_count()
            +2*((u[1]&z[0]).bit_count()+(u[0]&z[1]).bit_count()))%q


def remonter(q,G):
    z=ZERO
    for i in sorted(G):
        u,b=G[i]
        z=plus(q,z,(1<<i,0),(b-evaluer(q,u,z))%q)
    return z


def valeurs(q,n,z):
    return [evaluer(q,(1<<i,0),z) for i in range(n)]


@lru_cache(None)
def geometrie(q,r):
    U=tuple(product(range(q),repeat=r))
    D={a:tuple(sum(x*y for x,y in zip(a,b))%q for b in U) for a in U
       if next((x for x in a if x),0)==1}
    return U,D


@lru_cache(maxsize=16384)
def structure(q,r,I):
    """Équations de l'enveloppe des mots I, et critère d'affinité."""
    if not I:raise Vide
    U,D=geometrie(q,r)
    eq=tuple((a,B[I[0]]) for a,B in D.items() if all(B[j]==B[I[0]] for j in I))
    # Les normales constantes sur I forment un espace vectoriel.
    return eq,len(I)*(1+(q-1)*len(eq))==len(U)


@lru_cache(maxsize=16384)
def coordonnees_utiles(q,r,I,R):
    """Directions non constantes sur I annulant les périodes des mots R dans I."""
    U,D=geometrie(q,r)
    A={U[i] for i in R}
    y=U[R[0]]
    periodes=[]
    for j in R:
        t=tuple((x-b)%q for x,b in zip(U[j],y))
        if all(tuple((x+b)%q for x,b in zip(w,t)) in A for w in A):
            periodes.append(t)
    return tuple(a for a,B in D.items()
                 if any(B[j]!=B[I[0]] for j in I)
                 and all(not sum(x*b for x,b in zip(a,t))%q for t in periodes))


def preparer(q,n,tables):
    out=[]
    for I,interdits in tables.items():
        assert 1<=len(I)<=3 and all(0<=i<n for i in I) and len(set(I))==len(I)
        U,_=geometrie(q,len(I))
        admis=tuple(j for j,w in enumerate(U) if w not in interdits)
        if len(admis)<len(U):out.append((tuple((1<<i,0) for i in I),admis))
    return out


def image_locale(q,G,F):
    """Projection exacte des solutions des équations G sur une portée F."""
    U,D=geometrie(q,len(F))
    B=[reduire(q,G,f) for f in F]
    L=[u for u,b in B]
    equations=[]
    for a,P in D.items():
        if combinaison(q,L,a)==ZERO:
            equations.append((P,-sum(x*b for x,(u,b) in zip(a,B))%q))
    return tuple(i for i in range(len(U)) if all(P[i]==t for P,t in equations)),L


def fermer(q,G,contraintes):
    """Ajouter les équations qui valent sur tous les mots encore possibles."""
    while True:
        avant=len(G)
        reste=[]
        for F,A in contraintes:
            I,L=image_locale(q,G,F)
            R=tuple(i for i in I if i in A)
            if I==R:continue
            eq,affine=structure(q,len(F),R)
            for a,t in eq:ajouter(q,G,combinaison(q,F,a),t)
            if not affine:reste.append((F,R))
        contraintes=reste
        if not reste or len(G)==avant:break
    demandes=[]
    for F,R in reste:
        I,L=image_locale(q,G,F)
        C=coordonnees_utiles(q,len(F),I,R)
        D={normal(combinaison(q,L,a)) for a in C}
        assert D
        demandes.append((F,R,tuple(sorted(D))))
    return demandes


def tranche_affine(q,W,F,R):
    """Les mots admis se regroupent selon les combinaisons de F appartenant à W."""
    _,B=geometrie(q,len(F))
    test=[p for a,p in B.items() if reduire(q,W,combinaison(q,F,a))[0]==ZERO]
    tranches={}
    for i in R:tranches.setdefault(tuple(p[i] for p in test),[]).append(i)
    return all(structure(q,len(F),tuple(v))[1] for v in tranches.values())


def statique(q,G,demandes,plafond=None):
    """Un sous-espace commun à toutes les valeurs. G est déjà saturé."""
    W={i:(u,0) for i,(u,b) in G.items()}
    select=[]
    for F,R,D in demandes:
        if tranche_affine(q,W,F,R):continue
        for v in D:
            if ajouter(q,W,v):select.append(v)
        if plafond is not None and len(select)>plafond:raise Forme
    return select


def minimum_commun(q,G,demandes,plafond):
    """Rang minimum exact jusqu'au plafond. Au plus 7 ou 13 fils par sommet."""
    essai=statique(q,G,demandes,3*plafond)
    def cherche(W,reste,k):
        while reste<len(demandes):
            F,R,D=demandes[reste]
            if not tranche_affine(q,W,F,R):break
            reste+=1
        else:return []
        if not k:return None
        vus=set()
        for u in D:
            a,_=reduire(q,W,u)
            if a==ZERO or normal(a) in vus:continue
            vus.add(normal(a))
            Y=W.copy()
            ajouter(q,Y,u)
            suite=cherche(Y,reste,k-1)
            if suite is not None:return [u]+suite
        return None
    W={i:(u,0) for i,(u,b) in G.items()}
    for k in range((len(essai)+2)//3,min(plafond+1,len(essai))):
        resultat=cherche(W,0,k)
        if resultat is not None:return resultat
    if len(essai)<=plafond:return essai
    raise Forme


def pivots(q,G,demandes):
    """Toutes les droites pouvant changer l'image d'au moins une table."""
    c=Counter(v for F,R,D in demandes for v in D)
    for F,R,D in demandes:
        B=[reduire(q,G,f)[0] for f in F]
        for a in geometrie(q,len(F))[1]:
            u=combinaison(q,B,a)
            if u!=ZERO:c.setdefault(normal(u),0)
    return c


def profondeur(q,N):
    h=0
    while q**(h+1)<=N:h+=1
    return h


def sections(q,n,tables,budget,stats):
    """OUI avec témoin, NON via None, ou exception Forme hors garantie."""
    C=preparer(q,n,tables)
    G={}
    try:dem=fermer(q,G,C)
    except Vide:
        stats['voie']='gauss-non'
        return None
    h=profondeur(q,budget)
    stats.update(equations=len(G),tables=len(dem),profondeur=0,noeuds=0)
    def sortie(z):
        if z is None:return None
        x=valeurs(q,n,z)
        assert all(tuple(x[i] for i in I) not in A for I,A in tables.items())
        return x
    if not dem:
        stats['voie']='gauss'
        return sortie(remonter(q,G))
    def visite(G,D,niveau,pivot=None):
        stats['noeuds']+=1
        stats['profondeur']=max(stats['profondeur'],niveau)
        if not D:return remonter(q,G)
        if niveau==h:raise Forme
        # Occurrences dans les espaces intrinsèques, après retrait des périodes.
        if pivot is None:
            c=Counter(v for F,R,L in D for v in L)
            p=max(c,key=c.get)
        else:p=pivot
        attentes=[(F,R) for F,R,L in D]
        manque=False
        for b in range(q):
            Y=G.copy()
            try:
                ajouter(q,Y,p,b)
                d=fermer(q,Y,attentes)
                z=visite(Y,d,niveau+1)
                if z is not None:return z
            except Vide:
                stats['noeuds']+=1
                stats['profondeur']=max(stats['profondeur'],niveau+1)
                continue
            except Forme:manque=True
        if manque:raise Forme
        return None
    # Même sans connaître la bonne direction, toute section unique qui suffit
    # après fermeture peut être trouvée en essayant une liste linéaire de pivots.
    def essai():
        nonlocal h
        ancien=h
        h=1
        try:
            for i,(v,c) in enumerate(pivots(q,G,dem).most_common(),1):
                stats.update(sondes=i,couverture=c)
                try:return visite(G,dem,0,v)
                except Forme:pass
            raise Forme
        finally:h=ancien
    if h:
        try:
            z=essai()
            stats['voie']='une section'
            return sortie(z)
        except Forme:pass
    try:W=minimum_commun(q,G,dem,h)
    except Forme:
        stats['voie']='adaptatif'
        if h<=1:raise
        return sortie(visite(G,dem,0))
    stats.update(voie='commun',rang_commun=len(W))
    for b in product(range(q),repeat=len(W)):
        stats['noeuds']+=1
        Y=G.copy()
        try:
            for v,t in zip(W,b):ajouter(q,Y,v,t)
            D=fermer(q,Y,[(F,R) for F,R,_ in dem])
            assert not D
            return sortie(remonter(q,Y))
        except Vide:pass
    return None


def sections_cnf(n,clauses,budget,stats):
    """3-CNF stricte explicite, indices 1..n. Témoins dans l'ordre des n variables."""
    T={}
    for c in clauses:
        C=sorted(c,key=abs)
        I=tuple(abs(x)-1 for x in C)
        if len(set(I))!=3 or len(I)!=3 or I[0]<0 or I[-1]>=n:
            raise ValueError('Trois indices distincts de 1 à n requis')
        T.setdefault(I,set()).add(tuple(int(x<0) for x in C))
    return sections(2,n,T,budget,stats)


def hybride(q,n,tables,budget,stats):
    """Agrégation, sections et reconnaissance du champ moyen."""
    from verifier_orbites_cout_projete import optimiser_orbites
    X=enveloppe(n,q,tables)
    if X is None:
        stats['voie']='incompatible'
        return None
    c,p=couts(q,X,tables)
    d=len(X[0])-1
    try:
        val,z=optimiser(q,d,p,budget,stats)
    except Forme:
        try:
            st={}
            val,z=optimiser_orbites(q,d,p,st)
            stats.update(voie='collectif',collectif=st)
        except Forme:
            return sections(q,n,tables,budget,stats)
    x=[(f[0]+sum(a*b for a,b in zip(f[1:],z)))%q for f in X]
    score=sum(tuple(x[i] for i in I) in A for I,A in tables.items())
    assert q**3*score==c+val
    return x if not score else None


def lecteur(budget,stats):
    def calcul(q,groupes,T):
        t={I:w for (p,I),w in T.items() if p==q}
        stats[q]={}
        return hybride(q,len(groupes[q]),t,budget,stats[q])
    return calcul


def resoudre(n,F,ecart=None):
    """Formule promise projective complète. Si besoin, repartir des clauses d'origine."""
    if n<3 or n&(n+1):raise ValueError('Attendu n=2^k-1, k au moins 2')
    if iter(F) is F:F=[tuple(c) for c in F]
    stats={}
    if ecart is not None:
        from decider_par_votes_signes import trouver
        x,d=trouver(n,F,ecart)
        if x is not None:return x,{'voie':'votes','recherche':d}
    if n>=1023:
        v,x,_=brut(n,F,lecteur(n,stats))
        if v!='INCONNU':
            if x is not None:assert lire(F,x)
            return x,{'voie':'tables','branches':stats}
    x,d=decider(F)
    return x,{'voie':'cubes','recherche':d}
