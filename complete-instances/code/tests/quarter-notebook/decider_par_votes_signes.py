"""Recherche de témoins sur les lignes projectives complètes, même renumérotées.
Un résultat None signifie que le test s'abstient. Voir sat-seuil-du-quart.md.
"""
from fractions import Fraction
from itertools import combinations
from verifier_decision_projective import binaire
from verifier_changer_representation import lire


def majorite(n,F):
    voix=[0]*(n+1)
    for c in F:
        for a in c:voix[abs(a)]+=1 if a>0 else -1
    x={i:int(voix[i]>0) for i in range(1,n+1)}
    return x if lire(F,x) else None


def coordonnees(n,F):
    """Chaque solution des parités sur les lignes est une forme sur les points."""
    G={}
    for c in F:
        a,b,d=map(abs,c)
        z=(1<<a)^(1<<b)^(1<<d)
        while z:
            p=z.bit_length()-1
            if p not in G:
                G[p]=z^(1<<p)
                break
            z^=(1<<p)^G[p]
    k=n.bit_length()
    if (1<<k)!=n+1 or n-len(G)!=k:raise ValueError('Dimension projective incorrecte')
    L=[0]*(n+1)
    j=0
    for i in range(1,n+1):
        if i not in G:
            L[i]=1<<j
            j+=1
        else:
            z=G[i]
            while z:
                p=z.bit_length()-1
                L[i]^=L[p]
                z^=1<<p
    if len(set(L))!=n+1:raise ValueError('Points non distincts')
    return L


def candidats(L,ecart):
    """Images réciproques de parties sans somme. Le cas d'indice deux passe en premier."""
    N=len(L)
    k=(N-1).bit_length()
    for b in range(1,k+1):
        r=1<<b
        if b>1 and (r*ecart>=1 or ecart>=Fraction(1,16)):break
        if b in (2,3):continue  # Aucun maximal apériodique à ces indices.
        for axes in combinations(range(1,N),b):
            labels=[sum(((x&a).bit_count()%2)<<j for j,a in enumerate(axes)) for x in L]
            if len(set(labels))!=r:continue
            if b==1:
                yield [i for i,v in enumerate(labels) if v]
                continue
            # Pour b>=4, le quotient apériodique maximal cherché a exactement r/4+1 points.
            for K in combinations(range(1,r),r//4+1):
                Q=set(K)
                if {x^y for x in Q for y in Q}!=set(range(r))-Q:continue
                yield [i for i,v in enumerate(labels) if v in Q]


def essayer(n,F,S,limite,st,exceptions=0):
    """S sans somme, identifiants 1..n. Aucune valeur des bits libres n'est fournie."""
    U=set(S)
    T=sorted(set(range(1,n+1))-U)
    indices={v:i for i,v in enumerate(S)}
    D={i:[0]*len(S) for i in T}
    for c in F:
        A=[abs(a) for a in c if abs(a) in U]
        if len(A)==2:
            a=next(j for j in c if abs(j) not in U)
            for x in A:D[abs(a)][indices[x]]=1 if a>0 else -1
        elif len(A)==3:raise ValueError('Partie contenant une ligne')
    def etape(w,p,fixes):
        st['essais']+=1
        st['profondeur']=max(st['profondeur'],p)
        signes={}
        for i in T:
            s=sum(a*b for a,b in zip(w,D[i]))
            if not s:s=sum(D[i])
            signes[i]=1 if s>=0 else -1
        signes.update(fixes)
        restant=[]
        correction=T
        for c in F:
            if any(signes.get(abs(a),0)*a>0 for a in c):continue
            R=tuple(a for a in c if abs(a) in U)
            if not R:
                correction=list(map(abs,c))
                break
            restant.append(R if len(R)==2 else (R[0],R[0]))
        else:
            y=binaire(restant)
            if y is not None:
                z={i:(int(signes[i]>0) if i in signes else y.get(i,0)) for i in range(1,n+1)}
                assert lire(F,z)
                return z,()
        return None,((i,signes[i],mode) for i in correction if i not in fixes
                     for mode in (0,1))
    for borne in range(min(limite+exceptions,len(T))+1):
        pile=[([0]*len(S),None,{},0)]
        while pile:
            w,choix,fixes,bad=pile[-1]
            if choix is None:
                z,choix=etape(w,len(pile)-1,fixes)
                if z is not None:return z
                if len(pile)>borne:
                    pile.pop()
                    continue
                pile[-1]=(w,choix,fixes,bad)
            suivant=next(choix,None)
            if suivant is None:
                pile.pop()
                continue
            i,s,mode=suivant
            if mode and bad>=exceptions:continue
            if not mode and len(fixes)-bad>=limite:continue
            nouveau=w if mode else [a-s*b for a,b in zip(w,D[i])]
            pile.append((nouveau,None,{**fixes,i:-s},bad+mode))
    return None


def trouver(n,F,ecart=Fraction(1,16)):
    """Garantie pour VC(modèles) > (1/4 + ecart)(n+1) et ecart rationnel fixe.
    Aucune prétention de reconnaître cette promesse. Les branches peuvent être très coûteuses.
    """
    if not isinstance(ecart,Fraction) or not 0<ecart<Fraction(1,4):
        raise ValueError('Écart attendu comme Fraction dans ]0,1/4[')
    F=[tuple(c) for c in F]
    st=dict(essais=0,profondeur=0,parties=0)
    x=majorite(n,F)
    if x is not None:return x,dict(st,voie='majorité')
    N=n+1
    # Si l'union des événements d'échec n'est pas encore contrôlée,
    # n est borné en fonction du seul écart. Résoudre directement.
    m=int(ecart*N)+1
    if n*3**m>=4**m or N<16:
        from decision_par_cubes_additifs import decider
        x,_=decider(F)
        return x,dict(st,voie='petite taille')
    L=coordonnees(n,F)
    # Nombre strictement inférieur à 1/(16*ecart**2).
    limite=(ecart.denominator**2-1)//(16*ecart.numerator**2)
    for S in candidats(L,ecart):
        st['parties']+=1
        x=essayer(n,F,S,limite,st)
        if x is not None:return x,dict(st,voie='perceptron')
    return None,dict(st,voie='abstention')


def trouver_nombre(n,F,delta=Fraction(1,16)):
    """Garantie pour plus de 2^((1/4 + delta)(n+1)) modèles, delta rationnel fixé.
    Les seuils de la preuve peuvent entraîner un repli exact très coûteux en pratique.
    """
    from math import ceil
    if not isinstance(delta,Fraction) or not 0<delta<Fraction(1,4):
        raise ValueError('Marge attendue comme Fraction dans ]0,1/4[')
    F=[tuple(c) for c in F]
    st=dict(essais=0,profondeur=0,parties=0)
    x=majorite(n,F)
    if x is not None:return x,dict(st,voie='majorité')
    N=n+1
    h=ceil(64/delta**2)
    if N*delta<24*h*h:
        from decision_par_cubes_additifs import decider
        x,_=decider(F)
        return x,dict(st,voie='petite taille')
    L=coordonnees(n,F)
    for S in candidats(L,delta/2):
        st['parties']+=1
        x=essayer(n,F,S,ceil(1/delta**2)-1,st,ceil(8*h/delta))
        if x is not None:return x,dict(st,voie='perceptron et exceptions')
    return None,dict(st,voie='abstention')
