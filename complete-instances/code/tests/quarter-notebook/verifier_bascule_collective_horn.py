"""§59. Proposer une coupe par fermeture de Horn depuis un conflit.
L'algorithme ne reçoit que les triplets et l'état courant.
"""
from itertools import combinations, product
from random import Random


def fermeture(triplets,s):
    effets=[[] for _ in s]
    mauvais=[]
    for i,j,k in triplets:
        if s[i]==s[j]==s[k]:
            mauvais.append((i,j,k))
            continue
        if s[i]!=s[j]:
            if s[i]==s[k]: j,k=k,j
            else: i,k=k,i
        assert s[i]==s[j]!=s[k]
        effets[k].append((k,i))
        effets[k].append((k,j))
        effets[i].append((j,k))
        effets[j].append((i,k))
    for depart in sorted({i for cl in mauvais for i in cl}):
        pris=bytearray(len(s))
        pris[depart]=1
        file=[depart]
        for x in file:
            for autre,but in effets[x]:
                if pris[autre] and not pris[but]:
                    pris[but]=1
                    file.append(but)
        if any(0<pris[i]+pris[j]+pris[k]<3 for i,j,k in mauvais):
            return pris
    return None


def tester(triplets,s):
    h=lambda t:sum(t[i]==t[j]==t[k] for i,j,k in triplets)
    u=fermeture(triplets,s)
    if not u: return None
    y=tuple(-v if b else v for b,v in zip(u,s))
    cout=sum((1 if s[i]!=s[j] else -1) for cl in triplets for i,j in combinations(cl,2) if u[i]!=u[j])
    assert cout==2*(h(y)-h(s))<0
    return sum(u),cout,h(y)


def deguise(f,s,seed):
    r=Random(seed)
    perm=list(range(len(s)))
    r.shuffle(perm)
    v=[0]*len(s)
    for i,j in enumerate(perm): v[j]=s[i]
    t=[tuple(perm[i] for i in r.sample(cl,3)) for p in f for cl in p]
    r.shuffle(t)
    return t,v


def controle_petit():
    r=Random(235)
    for _ in range(150):
        n=8
        f=r.sample(list(combinations(range(n),3)),r.randrange(3,14))
        s=r.choices((1,-1),k=n)
        def admissible(x):
            baisse=False
            for cl in f:
                if len({s[i] for i in cl})==1:
                    if len({x[i] for i in cl})>1: baisse=True
                else:
                    k=next(i for i in cl if s[i]!=sum(s[j] for j in cl))
                    if x[k]!=all(x[i] for i in cl if i!=k): return False
            return baisse
        possible=any(admissible(x) for x in product((0,1),repeat=n))
        assert possible==(tester(f,s) is not None)
    print('150 tables de fermeture comparées à toutes les affectations.')


if __name__=='__main__':
    from verifier_barriere_un_seul_conflit import construire
    controle_petit()
    sign=list(product((1,-1),(2,-2),(3,-3)))
    for i,cnf in enumerate([sign,sign[:-1],list(combinations(range(1,9),3))[:36],
                       [(j,(-1)**j*(j+1),-(j+2)) for j in range(1,37)]]):
        f,s,_,_,_=construire(cnf)
        t,v=deguise(f,s,93+i)
        g=tester(t,v)
        print('Essai',i+1,'bits',len(s),'triplets',len(t),'taille/coût signé/H final',g)
        if i==0: assert g is None
        if i>=2: assert g and g[1:]==(-2,0)
    # Même taille et même nombre de conflits que l'essai 2. Autre clause omise.
    f,s,y,_,_=construire(sign[1:],{1:-1,2:-1,3:-1})
    assert y and all(len({y[i] for i in cl})==2 for p in f for cl in p)
    t,v=deguise(f,s,712)
    assert tester(t,v) is None
    print('Contre-épreuve',len(s),'bits, modèle contrôlé et abstention de la règle.')
