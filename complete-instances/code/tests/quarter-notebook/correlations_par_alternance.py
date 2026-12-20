"""Parités globales déduites des paires forcées par deux commandes opposées.
Littéraux entiers signés indexés à partir de 1. Les totaux utilisent les indices à partir de 0.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
import networkx as nx


def signe(i):
    return 1 if i>0 else -1


class Parites:
    """Valeurs ±1 et représentants signés. Les racines portent un signe positif."""
    def __init__(self):
        self.parents={}
        self.taille=Counter()

    def lire(self,i):
        a=abs(i)
        if a not in self.parents:return i
        j=self.lire(self.parents[a])
        self.parents[a]=j
        return signe(i)*j

    def unir(self,i,j):
        """Imposer que les valeurs des littéraux i et j soient égales."""
        x,y=self.lire(i),self.lire(j)
        if abs(x)==abs(y):return x==y
        a,b=abs(x),abs(y)
        if self.taille[a]>self.taille[b]:a,b=b,a
        self.parents[a]=signe(x)*signe(y)*b
        self.taille[b]+=self.taille[a]+1
        return True

    def completer(self,I,val):
        for i in I:
            v=self.lire(i)
            val[i]=signe(v)*val.get(abs(v),1)


def ordre(a,b):
    if abs(a)>abs(b):a,b=b,a
    return abs(a),b*signe(a)


def normaliser(C,uf):
    """Clauses réduites, ou None en cas de contradiction."""
    while True:
        t=len(uf.parents)
        R=set()
        for row in C:
            s={uf.lire(i) for i in row}
            if any(-i in s for i in s):continue
            if len(s)==1:return None
            if len(s)==2:
                x,y=s
                if not uf.unir(x,-y):return None
            else:
                r=tuple(sorted(s,key=abs))
                R.add(tuple(i*signe(r[0]) for i in r))
        if t==len(uf.parents):return sorted(R)
        C=R


def deduire(C,stats):
    """Construire les implications 'si la paire vaut pareil, ces ports coïncident'."""
    liens=defaultdict(list)
    centre=defaultdict(list)
    for row in C:
        for i,t in enumerate(row):
            a,b=(signe(t)*row[j] for j in range(3) if j!=i)
            liens[abs(t)].append((a,b))
            centre[abs(a)].append(abs(t))
            centre[abs(b)].append(abs(t))
    # On ne sonde qu'une paire dont une commande a au moins une arête
    # avec les deux bouts dans le voisinage de l'autre. Suffisant pour les couvertures.
    V={i:set(A) for i,A in centre.items()}
    essais=defaultdict(list)
    for t,J in liens.items():
        for a,b in J:
            for u in V[abs(a)]&V[abs(b)]:
                if t!=u:essais[ordre(t,u)].append((t,a,b))
    entraine=defaultdict(set)
    certain=set()
    for p,q in sorted(essais):
        for s in (1,-1):
            # Hypothèse X_p=+, X_q=-s. Par complémentation ceci couvre X_p != s X_q.
            G=nx.DiGraph()
            arcs=[]
            for t,a,b in essais[p,q]:
                orientation=1 if t==p else -s
                i,j=orientation*a,orientation*b
                # Interdit que les deux soient vrais. Garder la provenance.
                G.add_edge(i,-j)
                G.add_edge(j,-i)
                arcs.append((i,j))
            if not arcs:continue
            stats['graphes']+=1
            numero={a:k for k,S in enumerate(nx.strongly_connected_components(G)) for a in S}
            if any(numero[i]==numero.get(-i) for i in numero):
                certain.add((p,s*q))
            for i,j in arcs:
                if numero[i]==numero[-j]:
                    e=ordre(i,j)
                    entraine[e].add((p,s*q))
    # Si les littéraux de e sont égaux, chaque égalité conditionnelle doit tenir.
    # Pour chaque parité de commandes ainsi obtenue, sa négation force les bouts de e à différer.
    par_hyp=defaultdict(list)
    for (i,j),rel in entraine.items():
        h=Parites()
        ok=all(h.unir(a,b) for a,b in sorted(rel))
        if not ok:
            certain.add(ordre(i,-j))
            continue
        parties=defaultdict(list)
        for a in {abs(t) for paire in rel for t in paire}:
            v=h.lire(a)
            parties[abs(v)].append(signe(v)*a)
        for part in parties.values():
            for a,b in combinations(part,2):
                par_hyp[ordre(a,b)].append((i,-j))
    for (a,b),obligations in par_hyp.items():
        h=Parites()
        if not h.unir(a,-b) or not all(h.unir(i,j) for i,j in obligations):
            certain.add((a,b))
    stats['paires_actives']+=len(entraine)
    stats['implications']+=sum(map(len,par_hyp.values()))
    return sorted(certain)


def reduire(C):
    """Rendre le résidu, les parités certifiées et les statistiques."""
    uf=Parites()
    stats=Counter()
    tours=[]
    while True:
        C=normaliser(C,uf)
        if not C:break
        nouvelles=deduire(C,stats)
        if not nouvelles:break
        t=len(uf.parents)
        if not all(uf.unir(i,j) for i,j in nouvelles):
            C=None
            break
        tours.append(len(uf.parents)-t)
        assert tours[-1]>0
    stats=dict(stats,unions=len(uf.parents),tours=tours)
    return C,uf,stats


def satisfait(C,val):
    return all(len({signe(i)*val[abs(i)] for i in row})==2 for row in C)


def retirer(C):
    """Détacher seulement les composantes dont chaque clause touche le même port.
    Un signe constant opposé au port suffit dans la convention propre à chaque bit.
    """
    if not C:return C,[]
    incident=defaultdict(set)
    for j,row in enumerate(C):
        for i in row:incident[abs(i)].add(j)
    # Un morceau attaché par un seul sommet, ou une composante entière avec une étoile.
    # Les composantes considérées peuvent être détectées à partir des seules clauses du port.
    morts=set()
    retrait=[]
    deg={i:len(v) for i,v in incident.items()}
    for p in sorted(incident,key=lambda i:-deg[i]):
        js=incident[p]-morts
        if not js:continue
        H=nx.Graph()
        for j in js:
            H.add_edge(*(abs(i) for i in C[j] if abs(i)!=p))
        for comp in nx.connected_components(H):
            bloc=set().union(*(incident[i] for i in comp))-morts
            if not bloc or not bloc<=js:continue
            valeurs={}
            for j in bloc:
                row=C[j]
                u=next(i for i in row if abs(i)==p)
                for i in row:
                    if i!=u:valeurs.setdefault(abs(i),set()).add(-signe(u)*signe(i))
            if any(len(s)>1 for s in valeurs.values()):continue
            retrait.append((p,{i:next(iter(v)) for i,v in valeurs.items()}))
            morts.update(bloc)
    return [row for j,row in enumerate(C) if j not in morts],retrait


def resoudre_nae(C,fin=None):
    """fin(R) facultatif rend ('OUI', dictionnaire de spins), ('NON',None) ou ('INCONNU',None)."""
    I={abs(i) for row in C for i in row}
    if any(len(row)!=3 or 0 in row for row in C):raise ValueError('NAE signée, trois littéraux non nuls')
    R,uf,st=reduire(C)
    if R is None:return 'NON',None,st
    R,remonter=retirer(R)
    st.update(retraits=len(remonter),residu=len(R))
    x={}
    if R and fin is not None:
        v,x=fin(R)
        if v=='NON':return v,None,st
        if v=='OUI':assert satisfait(R,x)
    if R and not x:
        V=sorted({abs(i) for row in R for i in row})
        if len(V)>max(8,len(I).bit_length()):return 'INCONNU',None,st
        x=None
        for vals in product((1,-1),repeat=len(V)-1):
            test=dict(zip(V,(1,)+vals))
            if satisfait(R,test):
                x=test
                break
        if x is None:return 'NON',None,st
    for p,M in reversed(remonter):
        xp=x.setdefault(p,1)
        for i,z in M.items():
            assert i not in x
            x[i]=z*xp
    uf.completer(I,x)
    assert satisfait(C,x)
    return 'OUI',x,st


def depuis_mesures(n,B,fin=None):
    """Format du §76, sans port ni indication de convention. Éliminer un bit privé par ligne."""
    deg=Counter(i for m,row,c in B for i,a in row)
    C=[]
    pr=[]
    for m,row,c in B:
        if m<5 or len(row)!=4 or len(dict(row))!=4 or any(
                a not in (-1,1) or i<0 or i>=n for i,a in row):
            return 'INCONNU',None,{'raison':'format'}
        if (c+sum(a<0 for i,a in row)-2)%m:
            return 'INCONNU',None,{'raison':'cible'}
        loc=next((i for i,a in row if deg[i]==1),None)
        if loc is None:return 'INCONNU',None,{'raison':'pas de privé'}
        C.append(tuple(a*(i+1) for i,a in row if i!=loc))
        pr.append(loc)
    verdict,x,st=resoudre_nae(C,fin)
    if verdict!='OUI':return verdict,None,st
    y=[int(x.get(i+1,-1)>0) for i in range(n)]
    for i,(m,row,c) in zip(pr,B):
        a=dict(row)[i]
        y[i]=((c-sum(s*y[j] for j,s in row if j!=i))*a)%m
        assert y[i] in (0,1) and (sum(s*y[j] for j,s in row)-c)%m==0
    return verdict,y,st


def affine(R,voisins=False,stats=None):
    from verifier_fermeture_affine_blocs import nae
    V=sorted({abs(i) for row in R for i in row})
    ids={v:j for j,v in enumerate(V)}
    v,y,st=nae(len(V),[[(ids[abs(i)],signe(i)) for i in row] for row in R],voisins=voisins)
    if stats is not None:stats.update(st)
    if v!='OUI':return v,None
    return v,{i:2*y[j]-1 for i,j in ids.items()}


def combiner(n,B):
    """Méthodes du §78, dont les voisinages par rang, puis essai borné sur un petit résidu."""
    stats={}
    v,x,st=depuis_mesures(n,B,lambda R:affine(R,True,stats))
    return v,x,dict(st,affine=stats)
