"""Lecture de deux réseaux de flots sur les seuls triplets NAE signés, sous la promesse §7.
Les assertions vérifient la forme attendue sur les bancs de test. Python standard.
"""
from collections import defaultdict
from itertools import combinations, product
from random import Random
from math import prod


def construire(n,modules,total,rng):
    # Prisme cubique. Les deux couches sont mélangées.
    h=n//2
    assert n==5 or (h>=3 and n==2*h)
    edges=[(j*h+i,j*h+(i+1)%h) for i in range(h) for j in range(2)]
    edges += [(i,i+h) for i in range(h)]
    if n==5:edges=list(combinations(range(5),2))
    mots=[]
    top=n+1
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
    for p in modules:
        Y=[[neuf() for j in range(p)] for e in edges]
        for groupe in Y:
            clause(groupe)
            for i,j in combinations(groupe,2):clause((-i,-j))
        for v in range(n):
            pos=[i for i,e in enumerate(edges) if v in e]
            for z in product(range(p),repeat=len(pos)):
                r=(sum(j*(1 if edges[i][0]==v else -1) for i,j in zip(pos,z))+(total if v==0 else 0))%p
                m=[-Y[i][j] for i,j in zip(pos,z)]
                for b in (0,1):
                    if b!=r:clause(m+[(1-2*b)*(v+1)])
    tr=list(range(1,top+1))
    rng.shuffle(tr)
    tr=[rng.choice((-i,i)) for i in tr]
    def changer(i):
        return tr[abs(i)-1]*(1 if i>0 else -1)
    rng.shuffle(mots)
    return [tuple(map(changer,rng.sample(c,3))) for c in mots]


def naeval(c,y):
    return len({y[abs(i)]^(i<0) for i in c})==2


def dechainer(t):
    occ=defaultdict(list)
    m=dict(enumerate(t))
    pile=[]
    # Une chaîne de témoins est un arbre. On contracte chaque arbre en bloc.
    for j,c in m.items():
        for i in c:occ[abs(i)].append((j,i))
    voisins=defaultdict(list)
    for i,where in occ.items():
        if len(where)==2:
            (j,a),(k,b)=where
            voisins[j].append((k,i,-1 if a==b else 1))
            voisins[k].append((j,i,-1 if a==b else 1))
    vus=set()
    longs=[]
    for j in m:
        if j in vus:continue
        vus.add(j)
        file=[(j,1)]
        mot=[]
        vus_edges=0
        for v,s in file:
            mot.extend(s*i for i in m[v] if len(occ[abs(i)])!=2)
            for u,i,d in voisins[v]:
                vus_edges+=1
                if u not in vus:
                    vus.add(u)
                    file.append((u,s*d))
        assert vus_edges==2*(len(file)-1)
        longs.append(mot)
        pile.append(file)
    rep=set(map(abs,longs[0]))
    for c in longs:rep.intersection_update(map(abs,c))
    ref,=rep
    cs=[]
    for c in longs:
        sig=1 if ref in c else -1
        cs.append(tuple(sig*i for i in c if abs(i)!=ref))
    return cs,pile,ref


def extraire(t,modele=None):
    cs,pile,ref=dechainer(t)
    voisins=defaultdict(set)
    signe={}
    for c in cs:
        if len(c)!=2:continue
        a,b=c
        for i,j in ((a,b),(b,a)):
            voisins[abs(i)].add(abs(j))
            assert signe.setdefault(abs(i),-1 if i>0 else 1)==(-1 if i>0 else 1)
    grp={}
    for a,g in voisins.items():
        e=tuple(sorted(g|{a}))
        grp[a]=e
    assert all(all(grp[x]==e for x in e) for e in grp.values())
    tables=defaultdict(lambda:defaultdict(set))
    grandes=set()
    for c in cs:
        if len(c)==2:continue
        pairs=[(grp[abs(i)],abs(i),i*signe[abs(i)]) for i in c if abs(i) in grp]
        if len(pairs)==len(c):
            e=pairs[0][0]
            assert all(f==e and j>0 for f,i,j in pairs) and tuple(sorted(i for f,i,j in pairs))==e
            grandes.add(e)
            continue
        u,=[i for i in c if abs(i) not in grp]
        p,={len(e) for e,i,j in pairs}
        assert all(j<0 for e,i,j in pairs)
        nom=tuple(i for e,i,j in sorted(pairs))
        tables[p,abs(u)][nom].add(int(u<0))
    assert grandes==set(grp.values())
    ps=sorted(set(p for p,v in tables))
    assert len(ps)==2
    sommets=sorted(set(v for p,v in tables))
    couches={}
    for p in ps:
        b={}
        poids=defaultdict(dict)
        inc=defaultdict(list)
        for v in sommets:
            t0=tables[p,v]
            E=tuple(grp[i] for i in next(iter(t0)))
            assert len(set(E))==len(E) and len(t0)==p**len(E)
            autorise={x:1-next(iter(z)) for x,z in t0.items() if len(z)==1}
            for h,e in enumerate(E):
                # Si les autres indices sont les mêmes, le passage de s=0 à 1
                # impose une variation de +1 de la coordonnée inconnue.
                commun=defaultdict(dict)
                for x,z in autorise.items():
                    commun[x[:h]+x[h+1:]][z]=x[h]
                suivant={}
                for d in commun.values():
                    assert suivant.setdefault(d[0],d[1])==d[1]
                pos={}
                i=e[0]
                for a in range(p):
                    pos[i]=a
                    i=suivant[i]
                assert len(pos)==p and i==e[0]
                poids[v][e]=pos
                inc[e].append(v)
            b[v],={(s-sum(poids[v][e][i] for e,i in zip(E,x)))%p for x,s in autorise.items()}
            for x in product(*E):
                s=(b[v]+sum(poids[v][e][i] for e,i in zip(E,x)))%p
                assert t0[x]=={j for j in (0,1) if j!=s}
        root=sommets[0]
        ori={root:1}
        ordre=[root]
        parent={}
        for v in ordre:
            for e in poids[v]:
                u,=[j for j in inc[e] if j!=v]
                r,=[d for d in (-1,1) if all((d*poids[u][e][i]+ori[v]*poids[v][e][i])%p==0 for i in e)]
                if u not in ori:
                    parent[u]=(v,e)
                    ordre.append(u)
                assert ori.setdefault(u,r)==r
        assert len(ordre)==len(sommets)
        couches[p]=(ori,b,poids,parent,ordre)
    p,q=ps
    ori=couches[p][0]
    assert ori==couches[q][0]
    r={a:sum(ori[i]*couches[a][1][i] for i in sommets)%a for a in ps}
    nb=sum(v<0 for v in ori.values())
    minimum=-nb
    # Plus petit total admissible au-dessus de la borne inférieure.
    val=r[p]+p*((r[q]-r[p])*pow(p,-1,q)%q)
    z=minimum+(val-minimum)%(p*q)
    info=(ps, len(sommets), r, (minimum,minimum+len(sommets)), z)
    if z>minimum+len(sommets):return 'NON',info
    y={ref:0}
    for j,i in enumerate(sommets):
        y[i]=int(j<z-minimum)^(ori[i]<0)
    for p,(o,b,poids,parent,ordre) in couches.items():
        reste={v:o[v]*(y[v]-b[v])%p for v in sommets}
        choix={e:e[0] for v in poids for e in poids[v]}
        for v in ordre[:0:-1]:
            u,e=parent[v]
            choix[e],=[i for i in e if o[v]*poids[v][e][i]%p==reste[v]]
            reste[u]=(reste[u]+reste[v])%p
        assert reste[ordre[0]]==0
        for e,i in choix.items():
            for j in e:y[j]=int(j==i)^(signe[j]<0)
    # Retourner les témoins d'une chaîne par élimination des feuilles.
    for file in pile:
        options={}
        interne=set()
        for j,_ in reversed(file):
            c=t[j]
            disponibles=[i for i in map(abs,c) if i not in y]
            ok=[]
            for bits in product((0,1),repeat=len(disponibles)):
                a=dict(zip(disponibles,bits))
                if not all(bits[h] in options[i] for h,i in enumerate(disponibles) if i in interne):continue
                if len({(y[abs(i)] if abs(i) in y else a[abs(i)])^(i<0) for i in c})==2:ok.append(a)
            ext=[i for i in disponibles if i not in interne]
            if ext:
                i,=ext
                options[i]={a[i]:a for a in ok}
                interne.add(i)
            else:
                y.update(ok[0])
        for j,_ in file:
            for i in map(abs,t[j]):
                if i in options and i in y:y.update(options[i][y[i]])
    assert all(naeval(c,y) for c in t)
    if modele is not None:modele.update(y)
    return 'OUI',info


def lire_positif(t):
    from verifier_torsion_fisher_sat import detecter_cellules
    from verifier_groupes_par_propagation import forme
    nb,occ,caches,L,blocs=detecter_cellules(t)
    reste=[c for j,c in enumerate(t) if j not in caches]
    for c in reste:
        mots={L.lire(i) for i in c}
        if len(mots)==2:
            (a,s),(b,u)=mots
            L.lier(a,b,-s*u)
    cs=[forme([L.lire(i) for i in c]) for c in reste]
    mots=[tuple((i+1)*s for i,s in c) for c in cs if c is not None]
    modele={}
    v,info=extraire(mots,modele)
    if v=='OUI':
        y=[modele[j+1]^(s<0) if j+1 in modele else 0 for j,s in (L.lire(i) for i in range(nb))]
        for q,a in blocs:
            for i in q:y[i]=1-y[a]
        assert all(len({y[i] for i in c})==2 for c in t)
    return nb,len(t),len(blocs),v,info


if __name__=="__main__":
    rng=Random(2719)
    for n,ps,tests in [(6,(3,5),range(15)),(10,(5,7),(0,5,10,11,34,40))]:
        for T in tests:
            t=construire(n,ps,T,rng)
            v,info=extraire(t)
            assert v==("OUI" if T%prod(ps)<=n else "NON")
            print(n,T,len(t),v,info)

    for T in (5,6):
        t=construire(5,(3,5),T,Random(87+T))
        v,info=extraire(t)
        assert v==("OUI" if T==5 else "NON")
        print("Degré quatre",T,len(t),v,info)
    from verifier_pentagones_et_parites import rendre_positif
    for T in (6,7):
        t=rendre_positif(construire(6,(3,5),T,rng),rng)
        resultat=lire_positif(t)
        assert resultat[3]==("OUI" if T==6 else "NON")
        print('Positif',T,resultat)
