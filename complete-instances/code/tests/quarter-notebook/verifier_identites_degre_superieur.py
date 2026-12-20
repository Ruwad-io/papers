"""Recherche bornée et vérification indépendante des identités sur le cube binaire."""
from collections import defaultdict, Counter
from functools import reduce
from itertools import combinations
from random import Random
import sys


class Preuve:
    def __init__(self,C):
        self.origine=len(C)
        self.clauses=[frozenset(c) for c in C]
        self.numero={c:i for i,c in enumerate(self.clauses)}
        self.etapes=[]

    def resoudre(self,a,b,i):
        A,B=self.clauses[a],self.clauses[b]
        assert i in A and -i in B
        c=(A-{i})|(B-{-i})
        if c in self.numero:return self.numero[c]
        assert not any(-j in c for j in c)
        h=len(self.clauses)
        self.clauses.append(c)
        self.numero[c]=h
        self.etapes.append((a,b,i))
        return h

    def extraire(self,fin):
        utiles={fin}
        for j in reversed(range(len(self.etapes))):
            if self.origine+j in utiles:utiles.update(self.etapes[j][:2])
        indices=sorted(i for i in utiles if i<self.origine)
        place={i:k for k,i in enumerate(indices)}
        suite=[]
        for j,(a,b,p) in enumerate(self.etapes):
            if self.origine+j in utiles:
                place[self.origine+j]=len(place)
                suite.append((place[a],place[b],p))
        return indices,suite


def chercher(C,profondeur=3,largeur=None):
    """Propagation unitaire avec au plus trois hypothèses actives, sans exploration libre."""
    D=defaultdict(lambda:defaultdict(list))
    for j,c in enumerate(C):
        assert len(c)==3 and len(set(map(abs,c)))==3
        x,y,z=c
        for a,b,r in ((x,y,z),(y,z,x),(z,x,y)):
            D[-a][-b].append((r,j))
            D[-b][-a].append((r,j))
    preuve=Preuve(C)
    ordre=sorted(set(abs(i) for c in C for i in c))
    appels=Counter()
    def propager(aff,v,raison):
        q=[(v,raison)]
        for a,origine in q:
            if a in aff:continue
            if -a in aff:
                if origine is None:return aff[-a]
                if aff[-a] is None:return origine
                return preuve.resoudre(origine,aff[-a],a)
            d=D[a]
            for b,rb in aff.items():
                for lit,no in d.get(b,()):
                    if lit in aff:continue
                    if origine is not None and rb is not None and largeur:
                        ra=preuve.clauses[origine]
                        ab=preuve.clauses[rb]
                        if len(ab)<len(ra):
                            if len((ab-{b})|{-a,lit})>largeur:continue
                            no=preuve.resoudre(rb,no,b)
                            no=preuve.resoudre(origine,no,a)
                        else:
                            if len((ra-{a})|{-b,lit})>largeur:continue
                            no=preuve.resoudre(origine,no,a)
                            no=preuve.resoudre(rb,no,b)
                    else:
                        if origine is not None:no=preuve.resoudre(origine,no,a)
                        if rb is not None:no=preuve.resoudre(rb,no,b)
                    q.append((lit,no))
            aff[a]=origine
        return None

    def essai(aff,h):
        appels[h]+=1
        if not h:return None
        while True:
            change=False
            for i in ordre:
                if i in aff or -i in aff:continue
                for a in (i,-i):
                    tmp=aff.copy()
                    pr=propager(tmp,a,None)
                    if pr is None:pr=essai(tmp,h-1)
                    if pr is not None:
                        if -a not in preuve.clauses[pr]:return pr
                        conflit=propager(aff,-a,pr)
                        if conflit is not None:return conflit
                        change=True
                        break
            if not change:return None
    pr=essai({},profondeur)
    if pr is None:return None,dict(appels)
    assert not preuve.clauses[pr]
    return preuve.extraire(pr),dict(appels)


def facteur(P,i):
    """Multiplier par x_i si le littéral à annuler est négatif, par 1+x_i sinon."""
    z=1<<(abs(i)-1)
    Q=set(P) if i>0 else set()
    for m in P:Q.symmetric_difference_update([m|z])
    return Q


def poly(c):
    P={0}
    for i in c:P=facteur(P,i)
    return P


def verifier(C,cert):
    indices,etapes=cert
    assert len(set(indices))==len(indices) and all(0<=i<len(C) for i in indices)
    clauses=[frozenset(C[i]) for i in indices]
    polynomes=list(map(poly,clauses))
    tailles=Counter(map(len,clauses))
    degres=Counter()
    cout=0
    for j,(a,b,p) in enumerate(etapes):
        assert 0<=a<len(clauses) and 0<=b<len(clauses)
        A,B=clauses[a],clauses[b]
        assert p in A and -p in B
        S=(A|B)-{p,-p}
        assert not any(-v in S for v in S)
        U,V=polynomes[a],polynomes[b]
        for i in sorted(S-A):U=facteur(U,i)
        for i in sorted(S-B):V=facteur(V,i)
        W=U^V
        assert W==poly(S) and W
        cout+=len(U)+len(V)+len(W)
        degres[max(m.bit_count() for m in U|V|W)]+=1
        clauses.append(S)
        polynomes.append(W)
        tailles[len(S)]+=1
    assert not clauses[-1] and polynomes[-1]=={0}
    return {'sources':len(indices),'identites':len(etapes),'largeurs':dict(tailles),
            'degres':dict(degres),'termes':cout}


def statique(C):
    """Contrôle des collisions de monômes, sans grande matrice de Macaulay."""
    from math import comb
    points=sorted({abs(i) for c in C for i in c})
    indices={frozenset(map(abs,c)) for c in C}
    assert len(indices)==len(C)
    paires=set()
    inc=defaultdict(list)
    for c in C:
        a,b,d=map(abs,c)
        assert not (a^b^d)
        for t in combinations(sorted(map(abs,c)),2):
            assert t not in paires
            paires.add(t)
        for i in c:inc[abs(i)].append(frozenset(c))
    quarts=defaultdict(set)
    quintes=set()
    divergents=0
    for i,voisins in inc.items():
        for A,B in combinations(voisins,2):
            quint=frozenset(map(abs,A|B))
            assert len(quint)==5 and quint not in quintes
            quintes.add(quint)
            R=(A|B)-{i,-i}
            u,v=poly(A),poly(B)
            for x in R-A:u=facteur(u,x)
            for x in R-B:v=facteur(v,x)
            if (i in A)==(i in B):
                assert u==v
                continue
            assert u^v==poly(R)
            divergents+=1
            q=quint-{i}
            assert len(q)==4 and not reduce(int.__xor__,q)
            quarts[q].add(R)
    voisins={}
    for q,R in quarts.items():
        assert len(R)<=3
        for t in combinations(q,3):
            s=frozenset(t)
            assert s not in indices and voisins.setdefault(s,q)==q
        for u,v in combinations(R,2):
            assert max(m.bit_count() for m in poly(u)^poly(v))==3
    n=len(points)
    D=sum(comb(n,j) for j in range(6))
    lignes=len(C)*(1+(n-3)+comb(n-3,2))
    rang=lignes-len(quintes)+sum(map(len,quarts.values()))
    return dict(colonnes=D,lignes=lignes,collisions=len(quintes),oppositions=divergents,
                quadruplets=dict(Counter(map(len,quarts.values()))),rang=rang)


def depuis_mesures(n,B):
    """Lecture inverse du codage direct. Le système est seul à l'entrée."""
    deg=Counter(i for p,row,c in B for i,a in row)
    groupes=defaultdict(list)
    prives=[]
    for p,row,b in B:
        V=[i for i,a in row if deg[i]==1]
        Z=[i for i,a in row if deg[i]==2]
        if (len(row)!=4 or len(dict(row))!=4 or p<5
            or any(not 0<=i<n or a not in (-1,1) for i,a in row)
            or (b+sum(a<0 for i,a in row)-2)%p or len(V)!=1 or len(Z)!=1):
            return 'INCONNU',None,{}
        prives.append(V[0])
        groupes[Z[0]].append([(i,a) for i,a in row if i!=V[0]])
    quatres=[]
    for z,TT in groupes.items():
        if len(TT)!=2:return 'INCONNU',None,{}
        a,b=TT
        g=-dict(a)[z]*dict(b)[z]
        mot=[(i,s) for i,s in a if i!=z]+[(i,s*g) for i,s in b if i!=z]
        if len(dict(mot))!=4:return 'INCONNU',None,{}
        quatres.append(mot)
    if not quatres:return 'INCONNU',None,{}
    commun=set.intersection(*(set(dict(c)) for c in quatres))
    if len(commun)!=1:return 'INCONNU',None,{}
    r,=commun
    C=[tuple((i+1)*s*dict(c)[r] for i,s in c if i!=r) for c in quatres]
    stats={'clauses':len(C),'variables':len({abs(i) for c in C for i in c})}
    signes={i for c in C for i in c}
    if any(-i in signes for i in signes):
        cert,calls=chercher(C,3,4)
        if cert is None:
            cert,calls=chercher(C,3,5)
        if cert is None:return 'INCONNU',None,stats
        stats.update(verifier(C,cert))
        return 'NON',None,stats
    y=[0]*n
    for i in signes:y[abs(i)-1]=int(i>0)
    for z,TT in groupes.items():
        for a in range(2):
            y[z]=a
            if all(len({y[i]^(s<0) for i,s in c})==2 for c in TT):break
        else:raise ArithmeticError("Témoins de fusion incompatibles.")
    for j,(p,row,b) in zip(prives,B):
        y[j]=((b-sum(y[i]*s for i,s in row if i!=j))*dict(row)[j])%p
        assert y[j] in (0,1)
    assert all((sum(y[i]*s for i,s in row)-b)%p==0 for p,row,b in B)
    return 'OUI',y,stats


def controles():
    from verifier_limite_alternance import geometrique,compiler_direct,melanger
    C=geometrique(6,True)
    cert,calls=chercher(C,3,4)
    if '--certificat' in sys.argv:
        import json
        print(json.dumps(dict(clauses=C,sources=cert[0],etapes=cert[1])))
        return
    for h in (1,2):assert chercher(C,h,4)[0] is None
    info=verifier(C,cert)
    print('63, preuve',info,calls,flush=True)
    assert info['sources']==132 and len(cert[1])==485
    assert len({abs(i) for j in cert[0] for i in C[j]})==46
    assert max(info['degres'])==5 and max(info['largeurs'])==4
    valeurs=statique(C)
    assert valeurs['rang']==1176956
    print('63, matrice statique',valeurs,flush=True)
    for sig in (False,True):
        T=geometrique(6,sig)
        n,B=compiler_direct(T)
        v,x,st=depuis_mesures(n,melanger(n,B,Random(31)))
        print('Mesures',n,len(B),v,st,flush=True)
        assert v==('NON' if sig else 'OUI')
        if sig:assert max(st['degres'])==5
    for k in (5,6):
        compte=Counter()
        for seed in range(32):
            rng=Random(seed)
            T=[tuple(i*(1-2*rng.getrandbits(1)) for i in row) for row in geometrique(k)]
            cert,_=chercher(T,3,4)
            if cert is not None:
                stats=verifier(T,cert)
                assert max(stats['degres'])==5
                compte['preuve']+=1
            else:compte['abstention']+=1
        print('32 signatures pour',2**k-1,dict(compte),flush=True)
    # Une infinité de surformules, la même preuve se transporte par la table des clauses.
    indices,etapes=chercher(C,3,4)[0]
    for k in (6,7,8):
        rng=Random(1706+k)
        T=[c for c in geometrique(k) if max(c)>63]+C
        rng.shuffle(T)
        position={c:i for i,c in enumerate(T)}
        stats=verifier(T,([position[C[i]] for i in indices],etapes))
        assert stats==info
        print('Extension',2**k-1,len(T),'clauses, degré',max(stats['degres']),flush=True)


if __name__=='__main__':controles()
