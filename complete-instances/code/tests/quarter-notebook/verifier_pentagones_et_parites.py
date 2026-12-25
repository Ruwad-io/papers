"""Lecture sans étiquettes et contrôle du transfert sur des réseaux NAE positifs."""
from collections import defaultdict, Counter
from itertools import product, combinations
from random import Random
from verifier_torsion_fisher_sat import detecter_cellules,MATCH
from verifier_groupes_par_propagation import forme,resoudre,graphe_cubique,equations_vers_cnf


def encoder(eqs,b,rng):
    cnf=equations_vers_cnf(eqs,b)
    ref=1+max(max(e) for e in eqs)
    mots=[]
    for i,(l1,l2,l3) in enumerate(cnf,ref+1):
        mots.extend(((l1,l2,i),(-i,l3,ref)))
    return rendre_positif(mots,rng)


def rendre_positif(t0,rng):
    mots=list(t0)
    for i in range(1,1+max(abs(i) for c in mots for i in c)):
        mots.extend(((i,i,-i),(-i,-i,i)))
    # Chaque occurrence a un port et une cellule indépendants.
    n=0
    def neuf():
        nonlocal n
        n+=1
        return n-1
    t=[]
    dernier=defaultdict(neuf)
    for mot in mots:
        sortie=[]
        for i in mot:
            a,b,c=dernier[i],neuf(),neuf()
            dernier[i]=b
            v=[neuf() for _ in range(4)]
            for j,u in enumerate((a,b,c)):
                t.extend((u,v[l],v[r]) for l,r in MATCH[j])
            sortie.append(c)
        t.append(tuple(sortie))
    p=list(range(n))
    rng.shuffle(p)
    rng.shuffle(t)
    return [tuple(p[i] for i in rng.sample(c,3)) for c in t]


def lire(t):
    lu=detecter_cellules(t)
    if lu is None:return "INCONNU",{}
    nb,occ,caches,L,blocs=lu
    stats={'cellules':len(blocs)}
    reste=[c for j,c in enumerate(t) if j not in caches]
    for c in reste:
        mots={L.lire(i) for i in c}
        if len(mots)==1:return "NON",stats
        if len(mots)==2:
            (a,s),(b,u)=mots
            try:L.lier(a,b,-s*u)
            except ValueError:return "NON",stats
    cs=[forme([L.lire(i) for i in c]) for c in reste]
    cs=[c for c in cs if c is not None]
    if any(len(c)<2 for c in cs):return "NON",stats
    v=resoudre(cs,stats)
    if isinstance(v,str):return v,stats
    y=[s*v.get(j,1) for j,s in (L.lire(i) for i in range(nb))]
    for q,a in blocs:
        for i in q:y[i]=-y[a]
    assert all(len({y[i] for i in c})==2 for c in t)
    return "OUI",stats


def verifier():
    rng=Random(6250)
    # Quatre mots interdits et leurs témoins locaux.
    for charge in (0,1):
        clauses=equations_vers_cnf([(1,2,3)],[charge])
        for bits in product((1,-1),repeat=4):
            def ok(mot):
                a,b,c=[bits[abs(j)-1]*(1 if j>0 else -1) for j in mot]
                return any(len({a,b,w})==len({-w,c,bits[3]})==2 for w in (-1,1))
            assert all(map(ok,clauses))==((sum(b!=bits[3] for b in bits[:3])%2)==charge)
    print("32 projections exactes")
    compt=Counter()
    for _ in range(45):
        n=rng.randrange(3,10)
        e=[tuple(rng.sample(range(1,n+1),3)) for _ in range(rng.randrange(1,2*n))]
        b=[rng.randrange(2) for _ in e]
        t=encoder(e,b,rng)
        vrai=any(all(sum(x[i] for i in c)%2==j for c,j in zip(e,b)) for x in product((0,1),repeat=n+1))
        verdict,_=lire(t)
        assert verdict==("OUI" if vrai else "NON")
        compt[verdict]+=1
    print("Systèmes confrontés à l'exhaustif",compt)
    for h in (3,12,100):
        e=graphe_cubique(h)
        for charge in (0,1):
            t=encoder(e,[charge]+[0]*(len(e)-1),rng)
            assert max(Counter(i for c in t for i in c).values())<=4
            assert len({tuple(sorted(x)) for c in t for x in combinations(c,2)})==3*len(t)
            v,s=lire(t)
            assert v==("NON" if charge else "OUI") and s['cellules']==3*(8*len(e)+2*(3*h+1+4*len(e)))
            print(h,1+max(map(max,t)),"bits",len(t),"triplets",v,s)


if __name__=="__main__":
    verifier()
