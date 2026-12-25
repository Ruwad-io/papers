"""Une famille connexe de totaux sur laquelle la combinaison exacte du carnet s'abstient."""
from collections import Counter,defaultdict
from itertools import combinations,product
from projeter_paires_de_totaux import preparer,propager,filtrer,fano
from combiner_totaux import totaux
from verifier_totaux_et_couplage import correct,resoudre
from verifier_etoiles_cachees import demeler
from verifier_recouvrement_structure import resoudre as courtes

L=[tuple((i+k)%7 for k in (0,1,3)) for i in range(1,7)]
def ouvrir(ports,internes):
    m=dict(zip((0,1,3,2,4,5,6),list(ports)+list(internes)))
    return [[m[i] for i in ligne] for ligne in L]

def garde():
    return ouvrir([(0,1),(1,-1),(3,1)],[(i,1) for i in (2,4,5,6)])

def coder(triplets,n):
    return [(5,ligne+[(n+j,-1)],1-sum(t<0 for i,t in ligne)) for j,ligne in enumerate(triplets)]

def compiler(cnf):
    """3-SAT sur trois littéraux par clause, indexés à partir de un, au moins une clause."""
    assert cnf and all(len(row)==3 and all(row) for row in cnf)
    remap={k:7+i for i,k in enumerate(sorted(set(abs(i) for row in cnf for i in row)))}
    n=7+len(remap)
    def neuf():
        nonlocal n
        n+=1
        return n-1,1
    def lire(x):return remap[abs(x)],1 if x>0 else -1
    t=garde()
    for a,b,c in cnf:
        z,_=neuf()
        for row in ((lire(a),lire(b),(z,1)),((z,-1),lire(c),(3,1))):
            copie=[]
            for root,s in row:
                y=neuf()
                copie.append((y[0],s))
                t.extend(ouvrir([(root,1),y,neuf()],[neuf() for _ in range(4)]))
            t.append(copie)
    B=coder(t,n)
    return n+len(B),B

def signatures(B,n):
    V=[tuple(dict(a).get(i,0)%5 for _,a,b in B) for i in range(n)]
    d=defaultdict(list)
    for i,j in combinations(range(n),2):
        for s in (-1,1):
            v=tuple((a+s*b)%5 for a,b in zip(V[i],V[j]))
            d[min(v,tuple(-u%5 for u in v))].append((i,s,j))
    return d

def controler():
    B=coder(garde(),7)
    d=signatures(B,13)
    assert Counter(map(len,d.values()))=={1:132,2:12}
    modeles=[x for x in product((0,1),repeat=13) if correct(x,B)]
    assert {tuple(x[i] for i in (0,1,3)) for x in modeles}=={(0,1,0),(1,0,1)}
    for n,C in ((13,B),(14,fano())):
        p=preparer(C)
        assert filtrer(n,p)=={}
        assert all(propager(p,{i:t})=={i:t} for i in range(n) for t in range(2))
        assert totaux(n,C)[0]=='INCONNU'
    p=preparer(B)
    assert propager(p,{0:0,1:0})=={0:0,1:0}
    assert all(propager(p,{0:0,1:0,2:t}) is None for t in (0,1))
    print(len(modeles),'modèles sur 13 bits. Zéro sur 14. Deux abstentions.')
    for a,b,c,r in product(range(2),repeat=4):
        assert any(len({a,b,z})>1 and len({1-z,c,r})>1 for z in range(2))==(len({a,b,c,r})>1)
    for cnf in [[(1,2,-3)],[(1,1,1),(-1,-1,-1)],list(product((1,-1),repeat=3))]:
        n,C=compiler(cnf)
        deg=Counter(i for p,row,b in C for i,s in row[:-1])
        assert min(deg.values())>=2
        assert all(len(dict(a).keys()&dict(b).keys())<=1 for (_,a,_),(_,b,_) in combinations(C,2))
        assert demeler(n,C) is None and resoudre(n,C)=='INCONNU'
        v,_,st=courtes(n,C)
        assert v=='INCONNU' and st['lignes']==0 and st['groupes']==n
        assert all(propager(preparer(C),{0:0,1:0,2:t}) is None for t in (0,1))
        if len(cnf)==1:assert totaux(n,C)[0]=='INCONNU'
        print(len(cnf),'clauses',n,'bits',len(C),'totaux. Aucune ligne courte.')

if __name__=='__main__':controler()
