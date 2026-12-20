"""Décision exacte par branchement orienté, appariement et 2-SAT.
L'analyse du coût vaut si les clauses de taille trois viennent de toutes les lignes
sur les points encore libres d'une géométrie projective binaire.
"""
from collections import Counter
import json
from pathlib import Path
from random import Random
import networkx as nx
from verifier_signatures_projectives import lignes
from verifier_limite_alternance import geometrique,controle
from verifier_identites_degre_superieur import verifier

def binaire(F):
    G=nx.DiGraph()
    for a,b in F:
        G.add_edge(-a,b)
        G.add_edge(-b,a)
    rang={v:i for i,S in enumerate(nx.strongly_connected_components(G)) for v in S}
    if any(rang[v]==rang[-v] for v in G):return None
    # Ordre topologique explicite, indépendant de l'ordre donné par la bibliothèque.
    H=nx.DiGraph()
    H.add_nodes_from(set(rang.values()))
    H.add_edges_from((rang[a],rang[b]) for a,b in G.edges if rang[a]!=rang[b])
    ordre={v:i for i,v in enumerate(nx.topological_sort(H))}
    return {i:int(ordre[rang[i]]>ordre[rang[-i]]) for i in G if i>0}

def choisir(F,d):
    occ=Counter(i for c in F if len(c)==d for i in c)
    if not occ:return 0,0
    i=max(occ,key=occ.get)
    return i,occ[i]

def couplage(F):
    A=set()
    for c in F:
        if len(c)==3 and A.isdisjoint(map(abs,c)):
            A.update(map(abs,c))
    return sorted(A)

def diminuer(F,w):
    return [tuple(i for i in c if -i not in w) for c in F if all(i not in w for i in c)]

def decision(C,seuil=None):
    n=max(abs(a) for c in C for a in c)
    if seuil is None:
        # Puissance 7/100 arrondie vers le haut, sans logarithme flottant.
        h=1
        while h**100<(n+1)**7:h+=1
    else:h=seuil
    assert h>0
    paires=[tuple(sorted((abs(a),abs(b)))) for c in C for j,a in enumerate(c) for b in c[:j]]
    assert len(set(paires))==len(paires) and all(1<=len(c)<=3 for c in C)
    st=Counter()
    def visite(F,y,b2,b3,R,cache=None):
        st['noeuds']+=1
        def poser(w,L):
            # L est la formule courante, toutes les variables de w sont encore libres.
            y.update({abs(a):int(a>0) for a in w})
            return diminuer(L,w)
        while True:
            if any(not c for c in F):return None
            U={c[0] for c in F if len(c)==1}
            if not U:break
            if any(-v in U for v in U):return None
            F=poser(U,F)
        assert b2*h<=len(y)
        # Chaque nouvelle arête binaire naît au plus une fois.
        assert b3*h*h<=R<=2*h*n
        st['max_revers2']=max(st['max_revers2'],b2)
        st['max_revers3']=max(st['max_revers3'],b3)
        if not any(len(c)==3 for c in F):
            st['2sat']+=1
            r=binaire(F)
            return None if r is None else {**y,**r}
        if cache is None:
            v2,d2=choisir(F,2)
            v3,d3=choisir(F,3)
            if d2>=h:mode,i='deux',v2
            elif d3>=h*h:mode,i='trois',v3
            else:
                cache=couplage(F)
                st['max_cache']=max(st['max_cache'],len(cache))
                assert all(len(c)<3 or not set(cache).isdisjoint(map(abs,c)) for c in F)
        if cache is not None:
            mode='cache'
            i=next(v for v in cache if v not in y)
        st[mode]+=1
        # Seules comptent les arêtes créées directement par une décision de type trois.
        for j in (i,-i):
            a=0 if mode!="trois" else sum(1 for c in F if len(c)==3 and -j in c)
            if mode=='trois' and j==-i:assert a>=h*h
            if mode=='deux' and j==-i:assert len({abs(t) for c in F if len(c)==2 and i in c for t in c if t!=i})>=h
            r=visite(diminuer(F,{j}),{**y,abs(i):int(j>0)},b2+(mode=='deux' and j==-i),
                     b3+(mode=='trois' and j==-i),R+a,cache)
            if r is not None:return r
        return None
    y=visite(C,{},0,0,0)
    if y is not None:
        y={i:y.get(i,0) for i in range(1,n+1)}
        assert all(any(y[abs(i)]==(i>0) for i in c) for c in C)
    return y,st

def essais():
    cert=json.loads(Path(__file__).with_name('certificat-projectif-63.json').read_text())
    assert cert['clauses']==list(map(list,geometrique(6,True)))
    c=verifier(cert['clauses'],(cert['sources'],cert['etapes']))
    assert c['identites']==485 and max(c['degres'])==5
    print('Certificat JSON contrôlé',c)
    r=Random(1701)
    chiffres=Counter()
    for k in (3,4,5):
        L=list(lignes(k))
        for _ in range(40):
            F=[tuple(i*r.choice((1,-1)) for i in t) for t in L]
            exact,_=controle(F)
            chiffres[exact]+=1
            for h in (1,2,4):
                x,st=decision(F,h)
                assert (x is not None)==exact
                chiffres['2sat']+=st['2sat']
    print('120 signatures, trois seuils chacune',chiffres,flush=True)
    for sig in (False,True):
        y,st=decision(geometrique(6,sig))
        assert (y is None)==sig
        print('63',sig,'modèle',y is not None,dict(st),flush=True)

if __name__=='__main__':essais()
