"""Section 56. Diffusion de l'erreur et basculement par flot entier.
Les graphes ont des indices de 0 à n-1, les couleurs valent ±1.
Aucune partition ni coloration cible n'est passée à la recherche.
"""
from collections import Counter
from itertools import combinations
from random import Random
import networkx as nx
from verifier_piege_collectif_regulier import BASE


def cout(triplets, s):
    return sum(s[i] == s[j] == s[k] for i,j,k in triplets)


def retourner(s, u):
    return tuple(-v if i in u else v for i,v in enumerate(s))


def graphe(triplets,s):
    c,d=[],[]
    for t in triplets:
        for i,j in combinations(t,2):
            (c if s[i]!=s[j] else d).append((i,j))
    return c,d


def impulsion(triplets,s):
    b=[0]*len(s)
    for i,j,k in triplets:
        if s[i]==s[j]==s[k]:
            for v in (i,j,k):
                b[v]+=1
    return b


def diffuser(triplets,s,u):
    # 12 fois le champ du prochain pas. Pas de division ni d'arrondi.
    y=[12*x for x in u]
    for t in triplets:
        g=sum(s[i]*u[i] for i in t)
        for i in t:
            y[i]-=s[i]*g
    return y


def basculer(c,d,u):
    """Minimiser la borne convexe par flot et choisir la plus grande source."""
    n=len(u)
    b=[0]*n
    for i,j in d:
        v=(u[i]>u[j])-(u[i]<u[j])
        b[i]+=v
        b[j]-=v
    g=nx.DiGraph()
    g.add_nodes_from(range(n+2))
    for i,j in c:
        g.add_edge(i,j,capacity=1)
        g.add_edge(j,i,capacity=1)
    for i,v in enumerate(b):
        if v>0: g.add_edge(n,i,capacity=v)
        if v<0: g.add_edge(i,n+1,capacity=-v)
    r=nx.algorithms.flow.edmonds_karp(g,n,n+1)
    residuel=nx.DiGraph()
    residuel.add_nodes_from(g)
    residuel.add_edges_from((i,j) for i,j,a in r.edges(data=True) if a['flow']<a['capacity'])
    x=set(range(n))-nx.ancestors(residuel,n+1)
    valeur=r.graph['flow_value']-sum(max(0,v) for v in b)
    def traversant(e): return sum((i in x)!=(j in x) for i,j in e)
    assert traversant(c)-sum(b[i] for i in x)==valeur<=0
    return valeur,x,traversant(c)-traversant(d)


def chercher(triplets,s,ancrer=False,temps=None):
    """Un seul mouvement, ou abstention. Le plafond de temps n'est pas un théorème de succès."""
    n=len(s)
    if temps is None: temps=n
    c,d=graphe(triplets,s)
    defaut=impulsion(triplets,s)
    graines=[None]+([i for i in range(n) if defaut[i]] if ancrer else [])
    nb=0
    for r in graines:
        u=defaut if r is None else [int(i==r) for i in range(n)]
        for t in range(temps+1):
            v,x,g=basculer(c,d,u)
            nb+=1
            if g<0:
                y=retourner(s,x)
                assert g==2*(cout(triplets,y)-cout(triplets,s))
                return y, (r,t,v,g,len(x),nb)
            u=diffuser(triplets,s,u)
    return None,(nb,)


def variante():
    a=[list(t) for f in BASE for t in f]
    for i,j,b,c in [(14,13,2,0),(24,30,1,0),(13,15,0,0)]:
        a[i][b],a[j][c]=a[j][c],a[i][b]
    return [tuple(t) for t in a], tuple((-1)**(i%8//4) for i in range(24))


def deguiser(triplets,s,seed):
    r=Random(seed)
    p=list(range(len(s)))
    r.shuffle(p)
    y=[0]*len(s)
    for i,v in enumerate(s): y[p[i]]=v
    a=[tuple(p[i] for i in r.sample(t,3)) for t in triplets]
    r.shuffle(a)
    return a,tuple(y)


def relever(triplets,s,p,voltages):
    ts=[tuple(i*p+(h+v)%p for i,v in zip(t,a)) for t,a in zip(triplets,voltages)
        for h in range(p)]
    return ts,tuple(x for x in s for _ in range(p))


def fano():
    base=[tuple(7*j+(i+r)%7 for r in (0,1,3)) for j in range(3) for i in range(7)]
    base.extend((i,i+7,i+14) for i in range(7))
    s=tuple((-1)**((i//7==2)+(i%7 in (0,1,3))) for i in range(21))
    a=[(3,1,0),(2,1,3),(3,1,2),(2,0,3),(1,0,2),(3,2,0),(1,1,0),
       (1,0,1),(3,2,2),(3,0,1),(3,3,2),(0,3,2),(2,0,1),(3,0,1),
       (2,0,3),(1,0,0),(3,1,0),(0,2,1),(3,1,0),(3,3,2),(0,3,2),
       (0,3,1),(3,2,3),(2,0,1),(3,2,2),(2,1,1),(1,0,2),(0,1,2)]
    t,y=relever(base,s,4,[tuple(-v for v in ligne) for ligne in a])
    assert all(sorted(i for cl in t[h::4] for i in cl)==list(range(84)) for h in range(4))
    assert cout(base,s)==3 and cout(t,y)==12 and cout(t,[(-1)**i for i in range(84)])==0
    return t,y


def rang_mod(t,n,p):
    lignes=[[int(j in a) for j in range(n)] for a in t]
    r=0
    for j in range(n):
        k=next((k for k in range(r,len(lignes)) if lignes[k][j]),None)
        if k is None: continue
        lignes[r],lignes[k]=lignes[k],lignes[r]
        pivot=lignes[r]
        inv=pow(pivot[j],-1,p)
        for k in range(r+1,len(lignes)):
            l=lignes[k]
            if l[j]:
                c=l[j]*inv%p
                lignes[k]=[(x-c*y)%p for x,y in zip(l,pivot)]
        r+=1
    return r


def verifier(t,s):
    n=len(s)
    assert all(len(set(a))==3 for a in t)
    assert Counter(i for a in t for i in a)==Counter({i:4 for i in range(n)})
    c,d=graphe(t,s)
    assert len({tuple(sorted(e)) for e in c+d})==3*len(t)
    C=nx.Graph(c)
    assert len(C)==n and nx.is_connected(C)
    return Counter(dict(C.degree()).values())


def trace(t,s,k):
    c,d=graphe(t,s)
    u=impulsion(t,s)
    for i in range(k+1):
        m,x,g=basculer(c,d,u)
        meilleur=min(cout(t,retourner(s,{j for j,v in enumerate(u) if v>seuil})) for seuil in set(u))
        print(i,'seuil',meilleur,'borne',m,'signe',g,'H',cout(t,retourner(s,x)),'groupe',sorted(x))
        u=diffuser(t,s,u)


if __name__=='__main__':
    a,s=variante()
    assert all(sorted(i for t in a[k:k+8] for i in t)==list(range(24)) for k in range(0,32,8))
    print(verifier(a,s),rang_mod(a,24,101))
    trace(a,s,8)
    for t,x in [(a,s),([v for f in BASE for v in f],s),fano()]:
        print('Taille',len(x),verifier(t,x),rang_mod(t,len(x),101))
        for _ in range(6):
            if not cout(t,x): break
            y,info=chercher(t,x,True)
            print(cout(t,x),info,'puis',cout(t,y) if y else 'abstention')
            if y is None: break
            x=y
