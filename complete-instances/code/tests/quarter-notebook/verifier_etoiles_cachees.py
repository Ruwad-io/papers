"""Reconstituer les étoiles d'un graphe par ses circuits de quatre colonnes."""
from collections import Counter, defaultdict
from itertools import combinations
from math import prod
from random import Random
from verifier_recouvrement_structure import echelon
from verifier_totaux_et_couplage import resoudre,correct
from lire_blocs_modulaires import lire_blocs,construire_blocs


def demeler(n,L):
    """Étape conservatrice. Aucune conclusion de décision sans comparaison des espaces augmentés."""
    par=defaultdict(list)
    for p,lhs,b in L:
        if p<3 or any(p%i==0 for i in range(2,int(p**0.5)+1)):return None
        par[p].append((lhs,b))
    bases={p:echelon(eq,p) for p,eq in par.items()}
    if not bases or any(B is None for B in bases.values()):return None
    p=min(par)
    B=bases[p]
    V=[tuple(row.get(i,0)%p for row,c in B.values()) for i in range(n)]
    classes=defaultdict(list)
    for i,j in combinations(range(n),2):
        for s in (-1,1):
            t=tuple((a+s*b)%p for a,b in zip(V[i],V[j]))
            tneg=tuple((-k)%p for k in t)
            if t==tneg:return None
            classes[min(t,tneg)].append((i,j,s))
    voisins=[{} for _ in V]
    for g in classes.values():
        # Dans le modèle, un second couple de la même classe est forcément disjoint.
        if len(g)<4:continue
        vus=set()
        for i,j,s in g:
            if i in vus or j in vus or j in voisins[i]:return None
            vus.update([i,j])
            voisins[i][j]=voisins[j][i]=-s
    # Une classe de taille >=4 correspond à au moins trois 4-cycles
    # faisant intervenir la paire comme arêtes voisines.
    orients={}
    etoiles=set()
    for i in range(n):
        if i not in orients:
            orients[i]=1
            q=[i]
            for j in q:
                for k,s in voisins[j].items():
                    if k not in orients:
                        q.append(k)
                        orients[k]=orients[j]*s
                    if orients[k]!=orients[j]*s:return None
        for j in voisins[i]:
            if j<=i:continue
            commun=set(voisins[i])&set(voisins[j])
            # Le bord du triangle, s'il existe, est isolé dans ce voisinage commun.
            coeur={k for k in commun if any(l in commun for l in voisins[k])}
            if len(coeur)<2:return None
            etoiles.add(tuple(sorted(coeur|{i,j})))
    E=sorted(etoiles)
    deg=Counter(i for e in E for i in e)
    if any(deg[i]!=2 for i in range(n)):return None
    rep=[]
    for p,B in bases.items():
        extrait=[]
        for e in E:
            ligne=[(i,orients[i]) for i in e]
            c=sum(B[i][1]*s for i,s in ligne if i in B)%p
            extrait.append((ligne,c))
        if echelon(extrait,p)!=B:return None
        rep.extend((p,lhs,b) for lhs,b in extrait)
    return rep,E


def decider(n,L):
    resultat=demeler(n,L)
    if resultat is None:return "INCONNU",{}
    L2,E=resultat
    x=resoudre(n,L2)
    if not isinstance(x,str):assert correct(x,L)
    return x,{'etoiles':len(E),'tailles':dict(Counter(map(len,E)))}


def melange(N,edges,modules,cibles,rng):
    # Chaque ligne est la demi-somme des étoiles avec des signes arbitraires.
    # Pour chaque module la matrice des signes est choisie inversible.
    mesures=[]
    deja=set()
    for p in modules:
        lignes=[]
        for attempt in range(10000):
            if len(lignes)==N:break
            s=[rng.choice((-1,1)) for _ in range(N)]
            ligne=[(i,(s[a]+s[b])//2) for i,(a,b) in enumerate(edges) if s[a]==s[b]]
            portee=tuple(i for i,_ in ligne)
            if len(ligne)<3 or portee in deja:continue
            test=lignes+[(list(enumerate(s)),0)]
            if len(echelon(test,p))!=len(test):continue
            lignes=test
            deja.add(portee)
            mesures.append((p,ligne,sum(a*b for a,b in zip(cibles,s))*pow(2,-1,p)%p))
        assert len(lignes)==N
    return mesures


def graphe_barriere(k=6):
    # 4 sommets universels, k cliques privées de cinq.
    N=4+5*k
    return N,[(i,j) for i,j in combinations(range(N),2) if i<4 or (i-4)//5==(j-4)//5]


def controle_barriere():
    N,E=graphe_barriere()
    for p in (3,5,7):
        S=set()
        for h in range(6):
            a=4+5*h
            if p==3:S.update(combinations(range(a,a+5),2))
            else:
                S.update((i,a) for i in range(4))
                if p==5:S.update([(a,a+1),(a,a+2),(a+3,a+4)])
                else:S.update((a,i) for i in range(a+1,a+5))
        if p==3:S.update([(0,1),(2,3)])
        if p==7:S.update([(0,1),(1,2),(2,3),(0,3)])
        assert S<=set(E)
        deg=Counter(i for e in S for i in e)
        assert all(deg[i]%p==1 for i in range(N))
    # Point fractionnaire strict en soixantièmes sur chaque arête.
    assert all(sum(10 if j<4 else 1 if i<4 else 14 for i,j in E if v in (i,j))==60 for v in range(N))
    for k in (4,6):
        N,E=graphe_barriere(k)
        L=melange(N,E,(3,5,7),[1]*N,Random(131+k))
        x,stat=decider(len(E),L)
        assert (x=='NON')==(k==6) and x!='INCONNU'
        print("Barrière",k,len(E),len(L),min(len(a) for p,a,b in L),stat,'NON' if x=='NON' else 'OUI')


def controle_total():
    for k in (9,10):
        E=list(combinations(range(k),2))
        rng=Random(620+k)
        L=melange(k,E,(3,5),[1]*k,rng)
        t=construire_blocs(len(E),L,rng)
        n,l,remonter=lire_blocs(t)
        x,stat=decider(n,l)
        assert (x=='NON')==(k==9) and x!='INCONNU'
        if x!='NON':remonter(x)
        print("Triplets",k,len(t),n,len(l),stat,'NON' if x=='NON' else 'OUI')


if __name__=="__main__":
    controle_barriere()
    controle_total()
