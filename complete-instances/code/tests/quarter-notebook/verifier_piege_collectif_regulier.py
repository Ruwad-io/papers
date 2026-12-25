"""Section 55. Vérification sans solveur du piège et d'un relèvement cyclique."""
from collections import Counter
from itertools import combinations
import networkx as nx

BASE=[
[(0,8,16),(1,10,21),(2,11,23),(3,13,19),(4,12,20),(5,15,18),(6,14,17),(7,9,22)],
[(0,12,18),(1,13,23),(2,9,20),(3,15,17),(4,10,19),(5,14,16),(6,8,22),(7,11,21)],
[(0,15,23),(1,12,19),(2,13,22),(3,14,21),(4,11,16),(5,10,20),(6,9,18),(7,8,17)],
[(0,13,21),(1,11,20),(2,14,18),(3,10,22),(4,8,23),(5,9,17),(6,12,16),(7,15,19)]
]


def verifier(cl,n):
    t=[a for f in cl for a in f]
    assert all(sorted(i for a in f for i in a)==list(range(n)) for f in cl)
    assert all({i%24//8 for i in a}=={0,1,2} for a in t)
    s=lambda i:i%8//4
    def cout(f): return sum(len({f(i) for i in a})==1 for a in t)
    assert cout(lambda i:i%24<8)==0 and cout(s)==n//12
    g=nx.Graph()
    g.add_edges_from(e for a in t for e in combinations(a,2))
    assert g.number_of_edges()==3*len(t)
    C=nx.Graph([(i,j) for i,j in g.edges if s(i)!=s(j)])
    assert set(dict(C.degree()).values())=={5} and nx.is_connected(C)
    inc=nx.Graph([(i,n+r) for r,a in enumerate(t) for i in a])
    print(n,'sommets, conflits',cout(s),'maille incidence',nx.girth(inc),'maille C',nx.girth(C))
    return t,g,C,inc


def relever(p,z):
    return [[tuple(i+24*((h+z[8*r+j][u])%p) for u,i in enumerate(a))
             for j,a in enumerate(cl) for h in range(p)] for r,cl in enumerate(BASE)]


def preparer(t,inc):
    # Une variable de tension par incidence, orientée du triplet au sommet.
    def forme(c):
        coef=Counter()
        for i,j in zip(c,c[1:]+c[:1]):
            u,v=sorted([i,j])
            coef[3*(v-24)+t[v-24].index(u)]+=1 if i==v else -1
        return coef
    simples=[c for c in nx.simple_cycles(inc,length_bound=6)]
    assert all(len(c)==6 for c in simples)
    bons=inc.subgraph(set(inc)-{24,28})
    assert nx.is_connected(bons)
    formes=[forme(c) for c in simples]+[forme(nx.cycle_basis(bons)[0])]
    # Choix déterministe sur un petit corps. À chaque dernière coordonnée
    # éviter les valeurs qui annuleraient les formes en cours d'achèvement.
    for p in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107):
        z=[]
        for i in range(96):
            admissibles=set(range(p))
            for a in formes:
                if max(a)!=i: continue
                total=sum(z[j]*b for j,b in a.items() if j<i)
                admissibles.discard((-total*a[i])%p)
            if not admissibles: break
            z.append(min(admissibles))
        if len(z)==96:
            assert all(sum(z[j]*b for j,b in a.items())%p for a in formes)
            print(len(simples),'cycles courts, module',p)
            return p,[z[i:i+3] for i in range(0,96,3)]
    raise AssertionError('Augmenter la liste de nombres premiers pour cet essai')


def essais():
    t,g,C,inc=verifier(BASE,24)
    vus=Counter()
    for k in range(1,7):
        couts=[]
        for u in combinations(range(24),k):
            gain=k+sum(1 if g.has_edge(i,j) else 0 for i,j in combinations(u,2))-2*sum(
                C.has_edge(i,j) for i,j in combinations(u,2))
            couts.append(gain)
        vus[k]=min(couts)
    print("Minimum d'augmentation selon la taille du groupe",dict(vus))
    p,z=preparer(t,inc)
    t2,g2,c2,b2=verifier(relever(p,z),24*p)
    assert nx.girth(b2)>6 and nx.girth(c2)>=4


if __name__=='__main__': essais()
