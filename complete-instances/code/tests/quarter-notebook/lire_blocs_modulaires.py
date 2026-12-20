"""Lecture de totaux modulaires par des réseaux de flots à indicateurs, entrées signées.
Les indices des sélecteurs avant encodage et après lecture sont indépendants.
Le dictionnaire de sortie donne des bits sur les indices positifs de l'entrée NAE.
"""
from collections import defaultdict
from itertools import combinations, product
from verifier_totaux_depuis_les_triplets import dechainer, naeval


def construire_blocs(n,blocs,rng):
    """blocs = [(p, [(i,eps),...],b),...], somme eps*s_i = b (mod p).
    Un circuit orienté par bloc, module impair >=3, au moins trois positions.
    """
    top=n+1
    mots=[]
    couverts=set()
    def neuf():
        nonlocal top
        top+=1
        return top
    def clause(c):
        q=list(c)+[n+1]
        rng.shuffle(q)
        while len(q)>3:
            w=neuf()
            mots.append((q.pop(),q.pop(),w))
            q.append(-w)
        mots.append(tuple(q))
    for p,lhs,b in blocs:
        assert p>=3 and p%2 and len(lhs)>=3
        assert len({i for i,_ in lhs})==len(lhs)
        edges=[[neuf() for _ in range(p)] for _ in lhs]
        for groupe in edges:
            clause(groupe)
            for i,j in combinations(groupe,2):clause((-i,-j))
        for v,(i,s) in enumerate(lhs):
            assert 0<=i<n and abs(s)==1
            couverts.add(i)
            for a,c in product(range(p),repeat=2):
                r=s*(c-a+(b if v==0 else 0))%p
                for bit in (0,1):
                    if bit!=r:clause((-edges[v-1][a],-edges[v][c],(1-2*bit)*(i+1)))
    assert couverts==set(range(n))
    ids=list(range(1,top+1))
    rng.shuffle(ids)
    ids=[rng.choice((-i,i)) for i in ids]
    rng.shuffle(mots)
    return [tuple(ids[abs(i)-1]*(1 if i>0 else -1) for i in rng.sample(c,3)) for c in mots]


def lire_blocs(t):
    """Retourne n, blocs sur 0..n-1 et une fonction de relèvement. Promesse du générateur."""
    cs,pile,ref=dechainer(t)
    voisins=defaultdict(set)
    signe={}
    for c in cs:
        if len(c)!=2:continue
        for i,j in (c,c[::-1]):
            voisins[abs(i)].add(abs(j))
            s=int(i>0)
            if signe.setdefault(abs(i),s)!=s:raise ValueError("orientation d'indicateur")
    grp={a:tuple(sorted(g|{a})) for a,g in voisins.items()}
    for e in set(grp.values()):
        assert len(e)>=3 and len(e)%2 and all(grp[x]==e for x in e)
    tables=defaultdict(lambda:defaultdict(set))
    grandes=set()
    for c in cs:
        if len(c)==2:continue
        pairs=[(grp[abs(i)],abs(i),signe[abs(i)]^(i<0)) for i in c if abs(i) in grp]
        if len(pairs)==len(c):
            e=pairs[0][0]
            assert all(f==e and not j for f,i,j in pairs) and tuple(sorted(i for f,i,j in pairs))==e
            grandes.add(e)
            continue
        u,=[i for i in c if abs(i) not in grp]
        pairs.sort()
        E=tuple(e for e,_,_ in pairs)
        assert len(E)==2 and len(set(E))==2 and len(E[0])==len(E[1]) and all(j for _,_,j in pairs)
        tables[abs(u),E][tuple(i for e,i,j in pairs)].add(int(u<0))
    assert grandes==set(grp.values())
    ids=sorted({i for i,E in tables})
    index={v:i for i,v in enumerate(ids)}
    inc=defaultdict(list)
    local=[]
    for (i,E),m in tables.items():
        p=len(E[0])
        assert len(m)==p*p
        bons={x:1-next(iter(z)) for x,z in m.items() if len(z)==1}
        poids={}
        for h,e in enumerate(E):
            commun=defaultdict(dict)
            for x,z in bons.items():
                assert z not in commun[x[1-h]]
                commun[x[1-h]][z]=x[h]
            assert len(commun)==p and all(len(w)==2 for w in commun.values())
            suiv={w[0]:w[1] for w in commun.values()}
            pos={}
            j=e[0]
            for a in range(p):
                pos[j]=a
                j=suiv[j]
            assert len(pos)==p and j==e[0]
            poids[e]=pos
            inc[e].append(len(local))
        b,={(s-sum(poids[e][j] for e,j in zip(E,x)))%p for x,s in bons.items()}
        for x in product(*E):
            r=(b+sum(poids[e][j] for e,j in zip(E,x)))%p
            assert m[x]=={j for j in (0,1) if j!=r}
        local.append((index[i],b,poids))
    assert set(inc)==grandes and all(len(w)==2 for w in inc.values())
    signes={}
    blocs=[]
    relevements=[]
    for root in range(len(local)):
        if root in signes:continue
        signes[root]=1
        ordre=[root]
        parent={}
        p=len(next(iter(local[root][2])))
        for v in ordre:
            for e,f in local[v][2].items():
                u,=[j for j in inc[e] if j!=v]
                r,=[d for d in (-1,1) if all((d*local[u][2][e][i]+signes[v]*f[i])%p==0 for i in e)]
                if u not in signes:
                    parent[u]=(v,e)
                    ordre.append(u)
                if signes.setdefault(u,r)!=r:raise ValueError('cycle de signes contradictoire')
        assert len({local[v][0] for v in ordre})==len(ordre)
        blocs.append((p,[(local[v][0],signes[v]) for v in ordre],sum(signes[v]*local[v][1] for v in ordre)%p))
        relevements.append((p,ordre,parent))

    def remonter(bits):
        assert len(bits)==len(ids) and all(x in (0,1) for x in bits)
        y={ref:0,**dict(zip(ids,bits))}
        for p,ordre,parent in relevements:
            reste={v:signes[v]*(bits[local[v][0]]-local[v][1])%p for v in ordre}
            choix={e:e[0] for v in ordre for e in local[v][2]}
            for v in ordre[:0:-1]:
                u,e=parent[v]
                choix[e],=[i for i in e if signes[v]*local[v][2][e][i]%p==reste[v]]
                reste[u]=(reste[u]+reste[v])%p
            if reste[ordre[0]]:raise ValueError('total non réalisé')
            for e,i in choix.items():
                for j in e:y[j]=int(j==i)^signe[j]
        for file in pile:
            options={}
            for j,_ in reversed(file):
                c=t[j]
                libres=[abs(i) for i in c if abs(i) not in y]
                ok=[]
                for b in product((0,1),repeat=len(libres)):
                    a=dict(zip(libres,b))
                    if any(i in options and a[i] not in options[i] for i in libres):continue
                    if len({(y[abs(i)] if abs(i) in y else a[abs(i)])^(i<0) for i in c})==2:ok.append(a)
                ext=[i for i in libres if i not in options]
                if ext:
                    i,=ext
                    options[i]={a[i]:a for a in ok}
                else:y.update(ok[0])
            for j,_ in file:
                for i in map(abs,t[j]):
                    if i in options and i in y:y.update(options[i][y[i]])
        assert all(naeval(c,y) for c in t)
        return y
    return len(ids),blocs,remonter


if __name__=="__main__":
    from random import Random
    rng=Random(1706)
    for n in range(3,10):
        for _ in range(4):
            x=[rng.randrange(2) for i in range(n)]
            blocs=[]
            for j in range(4):
                lhs=[(i,rng.choice((-1,1))) for i in rng.sample(range(n),n if not j else rng.randint(3,n))]
                blocs.append((rng.choice((3,5,7,9)),lhs,sum(s*x[i] for i,s in lhs)+int(j==3)))
            t=construire_blocs(n,blocs,rng)
            N,B,relever=lire_blocs(t)
            assert N==n and len(B)==len(blocs)
            def solutions(L):
                return [z for z in product((0,1),repeat=n) if all((sum(z[i]*s for i,s in a)-b)%p==0 for p,a,b in L)]
            m=solutions(B)
            assert len(m)==len(solutions(blocs))
            if m:relever(m[0])
    print("28 lectures exactes avec signes et modules mélangés, modèles relevés pour les cas compatibles")
