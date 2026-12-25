"""Coûts de directions. Lire les axes, reconstruire le fond collectif, optimiser le résidu."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import lcm, isqrt
from random import Random
from verifier_changer_representation import Forme, dot, gauss


def exige(ok):
    if not ok:raise Forme


def norme(v,q):
    t=next((x for x in v if x),0)
    exige(t)
    return tuple((x*t)%q for x in v),t  # t est son propre inverse pour q=2,3.


def combine(a,b,s,q):
    return norme(tuple((x+s*y)%q for x,y in zip(a,b)),q)[0]


def axes(q,L):
    """Propositions vérifiées de repères de formes linéaires, sans noms de coordonnées."""
    m=len(L)
    if not m:return
    rac=isqrt(m)
    u=next(iter(L))
    if q==3 and rac>=3 and rac**2==m:
        # Plan plein si ses quatre directions figurent toutes au dictionnaire.
        def tous(a,b):
            return a!=b and combine(a,b,1,q) in L and combine(a,b,-1,q) in L
        v=next((a for a in L if tous(u,a)),None)
        if v:
            P={u,v,combine(u,v,1,q),combine(u,v,-1,q)}
            A=[a for a in P if any(tous(a,b) for b in L if b not in P)]
            if len(A)==2:
                A+= [a for a in L if a not in P and tous(A[0],a) and tous(A[1],a)]
                if len(A)==rac:yield 'axes',A
    b=(isqrt(8*m+1)-1)//2
    if b<2 or b*(b+1)!=2*m:return
    def adj(a,v):
        return a!=v and any(combine(a,v,s,q) in L for s in range(1,q))
    v=next((a for a in L if adj(u,a)),None)
    if v is None:return
    triangle={combine(u,v,s,q) for s in range(1,q)}
    A=[u,v]+[a for a in L if a not in triangle and adj(u,a) and adj(v,a)]
    if len(A)!=b:return
    if q==3:
        for i in range(1,b):
            if combine(u,A[i],-1,q) not in L:
                A[i]=tuple((-t)%q for t in A[i])
    yield 'clique',A
    # Changer le sommet fixé à zéro peut faire apparaître un fond de rang inférieur.
    for i,a in enumerate(A):
        yield 'clique',[tuple((-t)%q for t in a)]+[
            tuple((x-y)%q for x,y in zip(v,a)) for j,v in enumerate(A) if j!=i]


def matrices(q,d,poids,mode,A):
    b=len(A)
    # Tester l'indépendance par une élimination sur les formes candidates.
    P={}
    for v in A:
        for j in range(len(v)):
            t=v[j]
            if t:
                if j not in P:
                    P[j]=tuple((a*t)%q for a in v)
                    break
                v=tuple((a-t*x)%q for a,x in zip(v,P[j]))
        else:raise Forme
    utilises=set()
    def prendre(v):
        a,t=norme(v,q)
        exige(a in poids and a not in utilises)
        utilises.add(a)
        return tuple(poids[a][t*i%q] for i in range(q))
    H=[prendre(a) for a in A]
    W=[[0]*(q*b) for i in range(q*b)]
    for i,j in combinations(range(b),2):
        for s in (range(1,q) if mode=='axes' else (q-1,)):
            f=prendre(tuple((a+s*t)%q for a,t in zip(A[i],A[j])))
            for a,c in product(range(q),repeat=2):
                x,y=i*q+a,j*q+c
                W[x][y]=W[y][x]=W[x][y]+f[(a+s*c)%q]
    exige(len(utilises)==len(poids))
    return H,W


def rang_un(W,q):
    # Le rapport de deux lignes du fond se voit sur une majorité de colonnes.
    r=max(range(len(W)),key=lambda i:sum(bool(t) for t in W[i]))
    if not any(W[r]):return
    colonnes=[j for j,t in enumerate(W[r]) if t]
    def mode(it):return Counter(it).most_common(1)[0][0]
    a=[mode(Fraction(W[i][j],W[r][j]) for j in colonnes) for i in range(len(W))]
    l=lcm(*(x.denominator for x in a))
    u=[int(l*x) for x in a]
    B=max(abs(t) for row in W for t in row)
    if max(map(abs,u))>B**2:return
    choix=[Fraction(W[r][j],u[r]*u[j]) for j in colonnes if u[j]]
    if not choix:return
    t=mode(choix)
    yield [(x,) for x in u],t.denominator,((t.numerator,),),set(),'majorité'


def squelettes(W,q,kmax):
    import sympy as sp
    # Les pivots sont choisis parmi des états appartenant à des sites disjoints.
    for k in range(1,kmax+1):
        for I in combinations(range(len(W)),k):
            S={i//q for i in I}
            for J in combinations([j for j in range(len(W)) if j//q not in S],k):
                if k==1:
                    a=W[I[0]][J[0]]
                    if not a:continue
                    B=abs(a)
                    D=((1 if a>0 else -1,),)
                else:
                    M=sp.Matrix([[W[i][j] for j in J] for i in I])
                    t=int(M.det())
                    if not t:continue
                    B=abs(t)
                    D=[[int(z)*(1 if t>0 else -1) for z in row] for row in M.adjugate().tolist()]
                G=[[0]*(2*k) for _ in range(2*k)]
                for i,j in product(range(k),repeat=2):
                    G[i][k+j]=G[k+j][i]=D[i][j]
                U=[tuple(row[j] for j in J+I) for row in W]
                yield U,2*B,G,S|{j//q for j in J},'mineur'


def bil(a,G,b):
    if len(a)==1:return a[0]*b[0]*G[0][0]
    return sum(x*sum(y*t for t,y in zip(row,b)) for row,x in zip(G,a))


def chemin(H):
    # Chercher les seules composantes de degré ≤2 en excluant les sommets fixés.
    libre=set(H)
    while libre:
        t=min(libre,key=lambda j:(len(H[j]),j))
        L=[]
        while t is not None:
            L.append(t);libre.remove(t)
            t=next((x for x in H[t] if x in libre),None)
        yield L


def effacer(H,reste):
    i=max(H,key=lambda j:len(H[j]),default=None)
    if i is None or len(H[i])<=2:return set()
    if reste==0:return None
    for v in [i]+sorted(H[i])[:3]:
        S=effacer({j:B-{v} for j,B in H.items() if j!=v},reste-1)
        if S is not None:return S|{v}
    return None


def calcul(q,H,W,U,D,G,fixes,voie,stats):
    b=len(H)
    libre=[i for i in range(b) if i not in fixes]
    R={i:set() for i in libre}
    for i,j in combinations(libre,2):
        if any(D*W[i*q+a][j*q+c]!=bil(U[i*q+a],G,U[j*q+c])
               for a,c in product(range(q),repeat=2)):
            R[i].add(j);R[j].add(i)
    extra=effacer(R,0 if voie!='mineur' else 2*len(U[0]))
    if extra is None:raise Forme
    fixes=sorted(fixes|extra)
    R={i:N-extra for i,N in R.items() if i not in extra}
    chemins=list(chemin(R))
    def corr(x,y):return 2*(D*W[x][y]-bil(U[x],G,U[y]))
    def records(T,t,v,s):
        if t not in T or v<T[t][0]:T[t]=(v,s)
    ordre=fixes+[j for L in chemins for j in L]
    zero=(0,)*len(U[0])
    opt=None;pic=0
    for aff in product(range(q),repeat=len(fixes)):
        pos=[q*i+t for i,t in zip(fixes,aff)]
        ec=2*D*(sum(H[i][t] for i,t in zip(fixes,aff))+sum(W[x][y] for x,y in combinations(pos,2)))
        coût={i*q+a:2*D*(H[i][a]+sum(W[i*q+a][x] for x in pos))-bil(U[i*q+a],G,U[i*q+a])
              for i in R for a in range(q)}
        T={zero:(ec,aff)}
        for L in chemins:
            P={(tot,-1,-1):z for tot,z in T.items()}
            for i in L:
                Q={}
                for (tot,x,f),(v,s) in P.items():
                    for a in range(q):
                        y=i*q+a
                        valeur=v+coût[y]+(0 if x<0 else corr(x,y))
                        h=tuple(c+j for c,j in zip(tot,U[y]))
                        records(Q,(h,y,y if x<0 else f),valeur,s+(a,))
                P=Q;pic=max(pic,len(P))
            T={}
            cycle=len(L)>2 and L[-1] in R[L[0]]
            for (tot,x,f),(v,s) in P.items():
                records(T,tot,v+(corr(x,f) if cycle else 0),s)
        for tot,(v,s) in T.items():
            val=v+bil(tot,G,tot)
            if opt is None or val<opt[0]:opt=(val,s)
    val,s=opt
    assert val%(2*D)==0
    stats.update(fond=voie,fixes=len(fixes),totaux=len(zero),composantes=len(chemins),
                 pic=pic,residu=sum(map(len,R.values()))//2)
    d=dict(zip(ordre,s))
    return val//(2*D),[d[i] for i in range(b)]


def optimiser_orbites(q,d,poids,stats,kmax=1):
    """Renvoie le minimum exact de la partie variable et un témoin, ou lève Forme."""
    exige(q in (2,3))
    if not poids:return 0,[0]*d
    for mode,A in axes(q,poids):
        try:H,W=matrices(q,d,poids,mode,A)
        except Forme:continue
        def modeles():
            if kmax:yield from rang_un(W,q)
            yield from squelettes(W,q,kmax)
        for U,D,G,fixes,voie in modeles():
            try:v,x=calcul(q,H,W,U,D,G,fixes,voie,stats)
            except Forme:continue
            z=gauss(q,[(dict(enumerate(a)),j) for a,j in zip(A,x)],d)
            assert z is not None and v==sum(f[dot(a,z,q)] for a,f in poids.items())
            stats.update(voie='orbites',repere=mode,rang=len(A),directions=len(poids),
                         relations=len(poids)-len(A))
            return v,z
    raise Forme


def cycles(tailles,rigide=True):
    """Deux cycles ou davantage sur des variables mélangées par Gauss."""
    n=sum(tailles)
    R={}
    h=2*n+1
    for i in range(n):
        j=i+1 if i+1<n else 2*n
        # x_i = x_{i+1} + z_i + i, sauf la dernière référence libre
        R[i,j,i+n]={(a,b,c) for a,b,c in product(range(3),repeat=3) if (a-b-c-i)%3}
    for i,j in combinations(range(n),2):
        R[i,j,h]={(0,0,t) for t in range(3)}
    s=0
    for longueur in tailles:
        assert longueur>=3
        if rigide:R[s,h,h+1]={(2,i,j) for i,j in product(range(3),repeat=2)}
        for j in range(longueur):
            i,k=sorted((s+j,s+(j+1)%longueur))
            for w in range(1+s+j if rigide else 1):
                R[i,k,h+1+w]={(t,t,u) for t,u in product(range(3),repeat=2)}
        s+=longueur
    return h+n+1,R


def reference(q,d,p):
    return min(sum(f[dot(a,z,q)] for a,f in p.items()) for z in product(range(q),repeat=d))


def caché(q,d,mode,r,deg=1):
    # Inversion de coordonnées par cisaillements, et décalage indépendant par site.
    L=[tuple(int(i==j) for j in range(d)) for i in range(d)]
    for _ in range(4*d):
        i,j=r.sample(range(d),2)
        t=r.randrange(1,q)
        L[i]=tuple((a+t*b)%q for a,b in zip(L[i],L[j]))
    c=[r.randrange(q) for i in range(d)]
    P={}
    def put(v,f):
        a,b=norme(v,q)
        assert a not in P and sum(f)==0 and any(f)
        P[a]=tuple(f[b*t%q] for t in range(q))
    for a in L:
        if q==2:put(a,(1,-1))
        else:put(a,(-1,-1,2))
    for i,j in combinations(range(d),2):
        for s in (range(1,q) if mode=='axes' else (q-1,)):
            if deg==1 and mode!='racine':
                f=tuple((q*int((t+c[i]+s*c[j])%q==0)-1)*(i+1)*(j+1) for t in range(q))
                if j==i+1:
                    f=tuple(2*x for x in f)
            elif deg==2 and q==2:
                m=(i+1)*(j+1)+int(i%2==0)*int(j%2==0)
                f=(m,-m)
            else:
                f=tuple(r.randint(1,10) for _ in range(q-1))
                f=f+(-sum(f),)
            put(tuple((a+s*b)%q for a,b in zip(L[i],L[j])),f)
    U=list(P)
    r.shuffle(U)
    return {i:P[i] for i in U}


def verification():
    from resoudre_signatures import enveloppe, couts
    for tailles in ((17,19),(17,18),(18,18)):
        n,R=cycles(tailles)
        X=enveloppe(n,3,R)
        c,p=couts(3,X,R)
        st={}
        val,z=optimiser_orbites(3,len(X[0])-1,p,st)
        s=sum(tailles)
        x=[(f[0]+dot(f[1:],z,3))%3 for f in X]
        score=sum(tuple(x[i] for i in J) in I for J,I in R.items())
        assert c+val==27*score and score==int(all(t%2 for t in tailles))
        assert st['rang']==s and st['relations']==s*s-s and st['totaux']==1
        print('Cycles',tailles,'groupes',n,'tables',len(R),'minimum',score,st,flush=True)
    r=Random(603)
    compte=Counter()
    for q,mode in ((2,'racine'),(3,'racine'),(3,'axes')):
        for d in (3,4,5,6):
            for i in range(6):
                p=caché(q,d,mode,r,1 if i%2 else 0)
                st={}
                a,z=optimiser_orbites(q,d,p,st)
                assert a==reference(q,d,p)
                compte[st['repere'],st['fond']]+=1
    print('72 coûts transformés contre énumération',compte,flush=True)
    for d in (9,13):
        p=caché(2,d,'axes',Random(83),2)
        st={}
        v,z=optimiser_orbites(2,d,p,st,2)
        assert v==reference(2,d,p)
        if d==13:assert st['totaux']==4
        print('Fond à deux facteurs',d,st,flush=True)
    # Le support amputé ne correspond plus à une famille reconnue.
    for q in (2,3):
        p=caché(q,7,'axes',r)
        p.pop(next(iter(p)))
        try:optimiser_orbites(q,7,p,{})
        except Forme:continue
        raise AssertionError('Support inconnu accepté')
    # Un support complet peut lui aussi échapper au filtre de rang un.
    p=caché(3,12,'axes',r,0)
    try:optimiser_orbites(3,12,p,{})
    except Forme:pass
    else:raise AssertionError('Pas de certificat attendu sur cette instance')
    print('Trois abstentions vérifiées dont une à support complet.',flush=True)
    gardes()


def gardes():
    from resoudre_signatures import enveloppe, couts
    from verifier_signatures_projectives import lignes
    r=Random(87)
    for ferme in (False,True):
        # Paire (2i,2i+1). Les premières positions sont une copie du plan de Fano.
        R={}
        def ajouter(i,j,k):
            I=tuple(sorted((i,j,k)))
            assert I not in R
            R[I]={(0,0,0),(1,1,1)}
        for a,b,c in list(lignes(3))[int(not ferme):]:
            ajouter(2*(a-1),2*(b-1),2*(c-1))
        # Deux côtés, trois groupes de huit paires chacun.
        gauche=[range(i,i+8) for i in (7,15,23)]
        droite=[range(i,i+8) for i in (31,39,47)]
        for i,j in combinations(range(55),2):
            for h in (0,1):ajouter(2*i,2*i+1,2*j+h)
            if not any(i in X and j in Y and a!=b for a,X in enumerate(gauche)
                       for b,Y in enumerate(droite)):
                for h in (0,1):ajouter(2*j,2*j+1,2*i+h)
        X=enveloppe(110,2,R)
        c,P=couts(2,X,R)
        assert len(P)==110*109//2
        # Gauss numérote les positions en ordre inverse sur les variables libres.
        def coeff(i,j):
            return P[tuple(int(t in (109-2*i,109-2*j)) for t in range(110))][0]
        for a,G in enumerate(gauche):
            for b,D in enumerate(droite):assert all(coeff(i,j)==2*(1+(a==b)) for i in G for j in D)
        possible=0
        for v in product(range(2),repeat=7):
            if all(len({v[i-1] for i in row})==2 for row in list(lignes(3))[int(not ferme):]):
                x=[y for i in list(v)+[0]*48 for y in (i,1-i)]
                assert not any(tuple(x[i] for i in I) in S for I,S in R.items())
                possible+=1
        assert bool(possible)==(not ferme)
        print('Gardes, directions',len(P),'mots sources',possible,flush=True)


if __name__=='__main__':verification()
