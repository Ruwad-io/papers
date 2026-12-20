"""Lecture de blocs modulaires imbriqués puis couplage parfait, sans oracle SAT."""
from collections import Counter, defaultdict
from itertools import combinations,product
from random import Random
import networkx as nx
from lire_blocs_modulaires import construire_blocs,lire_blocs


def fusion(blocs):
    groupes=defaultdict(list)
    for p,lhs,b in blocs:
        a=sorted(lhs)
        o=a[0][1]
        cle=tuple((i,s*o) for i,s in a)
        groupes[cle].append((p,b*o))
    return [(ligne,[t for t in range(len(ligne)+1)
                    if all((t-sum(s<0 for _,s in ligne)-b)%p==0 for p,b in eq)])
            for ligne,eq in groupes.items()]


def correct(x,blocs):
    return all((sum(x[i]*s for i,s in lhs)-b)%p==0 for p,lhs,b in blocs)


def simplifier(n,lignes):
    deg=Counter(i for lhs,_ in lignes for i,_ in lhs)
    if max(deg.values(),default=0)>2:return None
    donnees=[]
    for lhs,D in lignes:
        pr=[it for it in lhs if deg[it[0]]==1]
        co=[it for it in lhs if deg[it[0]]==2]
        autorise=[j for j in range(len(co)+1) if any(j<=u<=j+len(pr) for u in D)]
        donnees.append((co,pr,D,autorise))
    return donnees


def matching(n,donnees):
    G=nx.Graph()
    libres=[]
    prises=defaultdict(list)
    for h,(co,pr,D,J) in enumerate(donnees):
        if not J:return 'NON'
        if J!=list(range(J[0],J[-1]+1)) and J!=list(range(J[0],J[-1]+1,2)):
            return 'INCONNU'
        cl=[('x',h,i) for i,s in co]
        G.add_nodes_from(cl)
        for i,s in co:prises[i].append((('x',h,i),s))
        requis=[('r',h,j) for j in range(len(co)-J[-1])]
        fac=[('f',h,j) for j in range(J[-1]-J[0])]
        G.add_edges_from(product(cl,requis+fac))
        if len(J)>1 and J[1]-J[0]==2:G.add_edges_from(combinations(fac,2))
        else:libres.extend(fac)
    exterieur={}
    for i,((a,u),(b,v)) in prises.items():
        if u==v:
            G.add_edge(a,b)
            exterieur[i]=(a,b,u)
        else:
            c=('milieu',i)
            G.add_edges_from([(a,c),(c,b)])
            exterieur[i]=(a,c,u)
    if len(G)%2:
        libres.append(('parite',))
        G.add_node(libres[-1])
    G.add_edges_from(combinations(libres,2))
    M=nx.max_weight_matching(G,maxcardinality=True)
    if len(M)*2!=len(G):return 'NON'
    x=[0]*n
    for i,(a,b,s) in exterieur.items():
        x[i]=int((a,b) in M or (b,a) in M)^(s<0)
    for co,pr,D,J in donnees:
        j=sum(x[i]^(s<0) for i,s in co)
        assert j in J
        extra=next(u for u in D if j<=u<=j+len(pr))-j
        for t,(i,s) in enumerate(pr):x[i]=int(t<extra)^(s<0)
    return x


def resoudre(n,blocs):
    lignes=fusion(blocs)
    if any(not t for a,t in lignes):return 'NON'
    donnees=simplifier(n,lignes)
    if donnees is None:return 'INCONNU'
    x=matching(n,donnees)
    if not isinstance(x,str):assert correct(x,blocs)
    return x


def lire(t):
    n,B,remonter=lire_blocs(t)
    v=resoudre(n,B)
    if isinstance(v,str):return v,n,len(B)
    y=remonter(v)
    return 'OUI',n,len(B),len(y)


def graphe(k,paires,rng):
    # Deux contraintes de modules distincts à chaque sommet, six incidences sur K7.
    E=list(combinations(range(k),2))
    choix=[rng.randrange(2) for _ in E]
    L=[]
    for i in range(k):
        a=[(h,1) for h,e in enumerate(E) if i in e]
        t=sum(choix[h] for h,_ in a) if paires else 1
        for p in (3,5):L.append((p,a,t))
    return len(E),L


def bascule(m,original):
    # m=3 réalise Exact-1, m impair >=5 réalise OR. Toutes les lignes de taille m.
    assert m>=3 and m%2
    k=len(original)
    lignes=[]
    nextbit=3*k
    def ajouter(a,b):
        nonlocal nextbit
        lignes.append((m,a+[(i,1) for i in range(nextbit,nextbit+m-3)],b-sum(s<0 for i,s in a)))
        nextbit+=m-3
    occurrences=defaultdict(list)
    for i,c in enumerate(original):
        for j,s in enumerate(c):occurrences[abs(s)].append(3*i+j)
        ajouter([(3*i+j,1 if s>0 else -1) for j,s in enumerate(c)],1 if m==3 else m-2)
    for g in occurrences.values():
        assert len(g)>=3
        while len(g)>3:
            u=nextbit
            nextbit+=1
            ajouter([(g[0],1),(g[1],1),(u,1)],0)
            g=[u]+g[2:]
        ajouter([(j,1) for j in g],0)
    return nextbit,lignes


def essais():
    rng=Random(311)
    # Contrôles sur listes de cardinalité. Les arêtes peuvent porter des signes opposés.
    bilan=Counter()
    for _ in range(600):
        n=rng.randrange(2,11)
        h=rng.randrange(2,7)
        mots=[[] for i in range(h)]
        for i in range(n):
            for j in rng.sample(range(h),rng.choice((1,2,2,2))):
                mots[j].append((i,rng.choice((-1,1))))
        lignes=[]
        for a in mots:
            z=sorted(rng.sample(range(len(a)+1),2)) if a else [0,0]
            lignes.append((a,list(range(z[0],z[1]+1,rng.choice((1,2))))))
        donnees=simplifier(n,lignes)
        v=matching(n,donnees)
        assert v!='INCONNU'
        bon=lambda x:all(sum(x[i]^(s<0) for i,s in a) in D for a,D in lignes)
        verite=any(map(bon,product((0,1),repeat=n)))
        assert (v!='NON')==verite and (not verite or bon(v))
        bilan[verite]+=1
    print("600 tables comparées à tous les mots",bilan)
    for k in (6,7,9,10):
        for possible in (False,True):
            n,blocs=graphe(k,possible,rng)
            t=construire_blocs(n,blocs,rng)
            result=lire(t)
            assert result[0]==("OUI" if possible or k%2==0 else "NON")
            print("Complet",k,"degrés plantés" if possible else "degré 1",len(t),"triplets",result)
    # La clause en module m autorise chaque triplet sauf le mot nul pour m>=5.
    for m in (3,5,7,9):
        val={b for b in product((0,1),repeat=3)
             if any((sum(b)+j-(1 if m==3 else m-2))%m==0 for j in range(m-2))}
        assert all((x in val)==(sum(x)==1 if m==3 else sum(x)>0)
                   for x in product((0,1),repeat=3))
        assert {k for k in range(4) if any((k+j)%m==0 for j in range(m-2))}=={0,3}
        # Test complet de la projection des tables difficiles sur un petit support cubique.
        source=[tuple(j for j in range(1,5) if j!=h) for h in range(1,5)]
        n,L=bascule(m,source)
        data=simplifier(n,fusion(L))
        assert all(len(pr)==m-3 for a,pr,D,J in data)
        assert all(len(a)==3 for a,pr,D,J in data)
        nb=sum(all(sum(x[i]^(s<0) for i,s in a) in J for a,pr,D,J in data)
               for x in product((0,1),repeat=12))
        attendu=sum(all((sum(z[i-1] for i in c)==1 if m==3 else sum(z[i-1] for i in c)>0)
                        for c in source) for z in product((0,1),repeat=4))
        assert nb==attendu
        print("Module",m,"projections",nb)
    # Trois occurrences d'un bit peuvent être copiées, et au-delà utiliser un arbre.
    # Les huit exclusions des huit mots, avec puis sans la dernière.
    for h in (7,8):
        src=[tuple((i+1)*s for i,s in enumerate(sg)) for sg in product((-1,1),repeat=3)][:h]
        for m in (5,7):
            n,B=bascule(m,src)
            data=simplifier(n,fusion(B))
            assert all(len(pr)==m-3 and len(co)==3 for co,pr,_,_ in data)
            for x in product((0,1),repeat=3):
                valeurs={3*i+j:x[abs(r)-1] for i,c in enumerate(src) for j,r in enumerate(c)}
                for co,pr,_,J in data[h:]:
                    a={valeurs[i] for i,_ in co if i in valeurs}
                    assert len(a)==1 and J==[0,3]
                    for i,_ in co:valeurs[i]=next(iter(a))
                assert all(sum(valeurs[i]^(s<0) for i,s in co) in J for co,pr,_,J in data)==all(
                    any(x[abs(r)-1]^(r<0) for r in c) for c in src)
    print("Arbres de copie de sept et huit occurrences vérifiés")


if __name__=="__main__":
    essais()
