"""Contraction de boules et fermeture affine sur F2 depuis les seules mesures.
API totaux(n,B), ou nae(n,triplets) avec des couples (indice, signe +/-1).
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
import sys


class Vide(Exception):
    """Une relation ou une intersection affine est vide."""


def table(row,pred):
    ids=tuple(sorted({i for i,s in row}))
    pos={i:j for j,i in enumerate(ids)}
    mots=frozenset(w for w in product((0,1),repeat=len(ids))
                   if pred([s*w[pos[i]] for i,s in row]))
    return ids,mots


def nettoyer(t):
    fusion={}
    for ids,mots in t:
        if ids in fusion:mots=mots&fusion[ids]
        if not mots:raise Vide
        if len(mots)<1<<len(ids):fusion[ids]=mots
    return list(fusion.items())


def anneau(t,blocs,pile):
    """Projections simultanées de groupes de lignes disjoints. Relever en ordre inverse."""
    usage=Counter(i for ids,mots in t for i in ids)
    pris=set()
    suite=[]
    for B in blocs:
        if not pris.isdisjoint(B):continue
        ici=Counter(i for j in B for i in t[j][0])
        ids=tuple(sorted(ici))
        pos={i:j for j,i in enumerate(ids)}
        ext=tuple(i for i in ids if ici[i]<usage[i])
        if len(ext)==len(ids):continue
        colonnes=[(tuple(pos[i] for i in t[j][0]),t[j][1]) for j in B]
        leve={}
        for w in product((0,1),repeat=len(ids)):
            if all(tuple(w[k] for k in cc) in mots for cc,mots in colonnes):
                cle=tuple(w[pos[i]] for i in ext)
                leve.setdefault(cle,w)
        if not leve:raise Vide
        pile.append((ext,ids,leve))
        pris.update(B)
        suite.append((ext,frozenset(leve)))
    suite.extend(q for j,q in enumerate(t) if j not in pris)
    return nettoyer(suite)


def boules(t,pile):
    vois=defaultdict(set)
    lignes={}
    for j,(ids,mots) in enumerate(t):
        lignes[ids]=j
        for i in ids:
            vois[i].update(ids)
    blocs=set()
    for S in vois.values():
        if len(S)>7:continue
        points=sorted(S)
        B=tuple(sorted(lignes[v] for k in range(1,5)
                       for v in combinations(points,k) if v in lignes))
        if len(B)>=6:blocs.add(B)
    return anneau(t,sorted(blocs,key=lambda b:(-len(b),b)),pile)


def quotient(t):
    g=defaultdict(list)
    for ids,mots in t:
        for i in ids:g[i]
        for j,k in combinations(range(len(ids)),2):
            par={w[j]^w[k] for w in mots}
            if len(par)==1:
                d=next(iter(par))
                g[ids[j]].append((ids[k],d))
                g[ids[k]].append((ids[j],d))
    rep={}
    for i in sorted(g):
        if i in rep:continue
        rep[i]=(i,0)
        q=[i]
        for u in q:
            for v,d in g[u]:
                valeur=(i,rep[u][1]^d)
                if v not in rep:
                    rep[v]=valeur
                    q.append(v)
                elif rep[v]!=valeur:raise Vide
    nouv=[]
    for ids,mots in t:
        vue=tuple(sorted({rep[i][0] for i in ids}))
        nouveau=set()
        for w in mots:
            y={rep[i][0]:a^rep[i][1] for i,a in zip(ids,w)}
            if all(y[rep[i][0]]==a^rep[i][1] for i,a in zip(ids,w)):
                nouveau.add(tuple(y[i] for i in vue))
        nouv.append((vue,frozenset(nouveau)))
    return nettoyer(nouv),rep


def ponts(t,pile):
    occ=defaultdict(list)
    for j,(ids,mots) in enumerate(t):
        for i in ids:occ[i].append(j)
    candidats=[pos for i,pos in sorted(occ.items())
                if len(pos)==2 and all(len(t[j][0])==3 for j in pos)]
    return anneau(t,candidats,pile)


def relever(pile,y):
    for ext,ids,leve in reversed(pile):
        w=leve[tuple(y.get(i,0) for i in ext)]
        for i,a in zip(ids,w):
            if y.setdefault(i,a)!=a:raise ArithmeticError('Relèvement incohérent')


def inserer(base,u,b=0):
    """Table triangulaire de parités. Le masque u représente la somme des bits cochés."""
    while u:
        pivot=u&-u
        if pivot not in base:
            base[pivot]=(u,b)
            return True
        v,c=base[pivot]
        u,b=u^v,b^c
    if b:raise Vide
    return False


def evaluer(base,libres=0):
    x=libres
    for p in sorted(base,reverse=True):
        u,b=base[p]
        if ((x&u).bit_count()&1)^b:x^=p
    return x


def positions(masque):
    while masque:
        i=masque&-masque
        yield i
        masque^=i


def equations(S,mots):
    """Équations de l'enveloppe affine des mots portés par le masque S."""
    if not mots:raise Vide
    w=next(iter(mots))
    span={}
    for v in mots:inserer(span,v^w)
    for p in positions(S):
        if p not in span:
            u=evaluer(span,p)
            yield u,(u&w).bit_count()&1


def formes(n,base):
    """x_i = constante XOR somme des paramètres libres cochés."""
    f={}
    for j in reversed(range(n)):
        p=1<<j
        if p not in base:
            f[p]=(p,0)
            continue
        u,b=base[p]
        v=0
        for k in positions(u^p):
            z,a=f[k]
            v^=z
            b^=a
        f[p]=v,b
    return f


def projeter(S,f):
    """Projection d'un espace affine global sur S, par sa base de colonnes."""
    origine=0
    cols=defaultdict(int)
    for k in positions(S):
        m,d=f[k]
        if d:origine|=k
        for p in positions(m):cols[p]|=k
    indep={}
    for c in cols.values():inserer(indep,c)
    rep={origine}
    for v,_ in indep.values():rep.update([u^v for u in rep])
    return rep


def lire_images(encore,f,n,stats):
    """Seules les translations qui changent au moins une table sont observées.
    Une composante regroupe des valeurs de formes linéaires indépendantes."""
    formes_vues=[]
    base={}
    expressions={}
    def coordonnees(row):
        coeff=0
        while row:
            p=row&-row
            if p not in base:
                # La nouvelle coordonnée représente la forme d'origine.
                # Le pivot triangulaire peut mélanger deux espaces indépendants.
                base[p]=row
                expressions[p]=coeff^p
                return p
            coeff^=expressions[p]
            row^=base[p]
        return coeff
    for S,W,d,v in encore:
        B=projeter(S,f)&W
        origine=next(iter(B))
        sym={a^origine for a in B if all((w^a^origine) in B for w in B)}
        lignes=[]
        for u,_ in equations(S,sym):
            m=0
            for p in positions(u):m^=f[p][0]
            if m:
                lignes.append(coordonnees(m))
        formes_vues.append(lignes)
    stats['rang_vu']=len(base)
    liens=defaultdict(set)
    tables=defaultdict(set)
    for h,lignes in enumerate(formes_vues):
        coord={p for u in lignes for p in positions(u)}
        if not coord:raise ArithmeticError('Une table non constante doit observer un paramètre.')
        for p in coord:
            liens[p].update(coord)
            tables[p].add(h)
    blocs=[]
    fait=set()
    for p in base:
        if p in fait:continue
        groupe={p}
        pile=[p]
        while pile:
            q=pile.pop()
            for w in liens[q]-groupe:
                groupe.add(w)
                pile.append(w)
        fait.update(groupe)
        blocs.append((tuple(sorted(groupe)),set.union(*(tables[u] for u in groupe))))
    stats['composantes']=tuple(sorted(len(g) for g,_ in blocs))
    # Les valeurs des formes originales fixent les seconds membres triangulaires.
    if any((1<<len(g))>max(1,n) for g,_ in blocs):return None
    choix={}
    def mot(bits):
        c=sum(p for p,v in bits.items() if v)
        libres=evaluer({p:(u,(expressions[p]&c).bit_count()&1) for p,u in base.items()})
        return sum(p for p,(u,b) in f.items() if b^((u&libres).bit_count()&1))
    stats['essais']=0
    for groupe,local in blocs:
        for valeurs in product((0,1),repeat=len(groupe)):
            stats['essais']+=1
            essai=dict(zip(groupe,valeurs))
            y=mot(essai)
            if all((y&encore[h][0]) in encore[h][1] for h in local):
                choix.update(essai)
                break
        else:raise Vide
    return mot(choix)


def triplets_lineaires(encore):
    """Trois NAE sur des portées linéaires ont une enveloppe affine pleine."""
    vues=set()
    for S,W,d,v in encore:
        if S.bit_count()!=3 or len(W)!=6 or any((w^S) not in W for w in W):return False
        for p in positions(S):
            paire=S^p
            if paire in vues:return False
            vues.add(paire)
    return True


def voisinages_observables(encore,f,n,base,stats):
    """Intersection exacte sur une portée dès que son espace projeté a peu de directions."""
    portees=defaultdict(int)
    for S,W,d,v in encore:
        for i in positions(S):portees[i]|=S
    cout=max(8,n.bit_length()-1)
    for S in sorted(set(portees.values()),key=lambda s:(s.bit_count(),s)):
        libres={}
        for i in positions(S):
            inserer(libres,f[i][0])
            if len(libres)>cout:break
        if len(libres)>cout:continue
        P=projeter(S,f)
        assert len(P)==1<<len(libres)
        for T,W,d,v in encore:
            if not (T&~S):
                P={w for w in P if (w&T) in W}
                if not P:raise Vide
        avant=len(base)
        for u,b in equations(S,P):inserer(base,u,b)
        if len(base)>avant:
            stats.setdefault('voisinages',[]).append((S.bit_count(),len(libres),len(base)-avant))


def fermeture(t,stats,voisins=False):
    act=sorted({i for ids,mots in t for i in ids})
    n=len(act)
    pos={i:1<<j for j,i in enumerate(act)}
    tables=[(sum(pos[i] for i in ids),
             {sum(pos[i] for i,a in zip(ids,w) if a) for w in mots}) for ids,mots in t]
    stats['actifs']=n
    stats['tables']=len(t)
    tours=stats['rangs']=[]
    base={}
    while True:
        f=formes(n,base)
        r=len(base)
        encore=[]
        for S,W in tables:
            P=projeter(S,f)
            bons=P&W
            if len(bons)==len(P):continue
            for u,b in equations(S,bons):inserer(base,u,b)
            encore.append((S,W,len(P)-len(bons),len(P)))
        if len(base)>r:
            tours.append(len(base))
            continue
        # Si au plus un huitième du sous-espace est perdu par table, les
        # conjonctions de trois en laissent strictement plus de la moitié.
        if voisins:
            voisinages_observables(encore,f,n,base,stats)
            if len(base)>r:
                tours.append(len(base))
                continue
        if encore and not base and triplets_lineaires(encore):
            stats['lineaire']=True
            break
        if any(8*d>v for S,W,d,v in encore):
            for taille in (2,3):
                for B in combinations(encore,taille):
                    S=0
                    for T,W,d,v in B:S|=T
                    if S.bit_count()>9:continue
                    bons={w for w in projeter(S,f) if all((w&T) in W for T,W,d,v in B)}
                    for u,b in equations(S,bons):inserer(base,u,b)
                if len(base)>r:break
        if len(base)==r:break
        tours.append(len(base))
    x=lire_images(encore,f,n,stats)
    if x is None:return None
    assert all((x&S) in W for S,W in tables)
    return {i:int(bool(x&pos[i])) for i in act}


def resoudre(n,t,privés,voisins=False):
    stats={}
    try:
        t=nettoyer(t)
        pile=[]
        if privés:
            t=anneau(t,[(i,) for i in range(len(t))],pile)
        stats['privees']=len(pile)
        t=boules(t,pile)
        stats['boules']=len(pile)-stats['privees']
        t,rep=quotient(t)
        pile2=[]
        t=ponts(t,pile2)
        stats['ponts']=len(pile2)
        y=fermeture(t,stats,voisins)
        if y is None:return 'INCONNU',None,stats
        relever(pile2,y)
        z={i:y.get(j,0)^a for i,(j,a) in rep.items()}
        relever(pile,z)
        return 'OUI',[z.get(i,0) for i in range(n)],stats
    except Vide:
        return 'NON',None,stats


def nae(n,triplets,voisins=False):
    """Entrée signée. Les indices vont de 0 à n-1, les signes sont +1 ou -1."""
    t=list(triplets)
    def litteraux(row,x):
        return {x[i]^(s<0) for i,s in row}
    def fabriquer(row):
        return table(row,lambda vals:len({v+int(s<0) for v,(i,s) in zip(vals,row)})==2)
    if any(len(row)>4 for row in t):return 'INCONNU',None,{}
    v,x,st=resoudre(n,[fabriquer(row) for row in t],False,voisins)
    if x is not None:assert all(len(litteraux(row,x))==2 for row in t)
    return v,x,st


def totaux(n,B,voisins=False):
    from verifier_totaux_et_couplage import correct
    if any(len(row)>4 for p,row,b in B):return 'INCONNU',None,{}
    t=[table(row,lambda vals:(sum(vals)-b)%p==0) for p,row,b in B]
    v,x,st=resoudre(n,t,True,voisins)
    if x is not None:assert correct(x,B)
    return v,x,st


def zeros(debut=1):
    """35 clauses sur les 35 supports de trois variables. Le seul mot est zéro."""
    suite='25523546515174352264575446722627546'
    return [tuple(-i if int(c)>>k&1 else i for k,i in enumerate(t))
            for t,c in zip(combinations(range(debut,debut+7),3),suite)]


def difficile(cnf):
    """Représenter une 3-CNF par des clauses aux portées deux à deux distinctes."""
    racine={j:8+i for i,j in enumerate(sorted({abs(a) for c in cnf for a in c}))}
    fin=7+len(racine)
    resultat=zeros()
    for c in cnf:
        signes=[]
        for a in c:
            fin+=1
            r=racine[abs(a)]
            signes.append(fin if a>0 else -fin)
            resultat.extend([(-r,fin,1),(r,-fin,2),(-r,fin,3),(r,-fin,4)])
        resultat.append(tuple(signes))
    assert len({tuple(sorted(map(abs,c))) for c in resultat})==len(resultat)
    return resultat


def chaine(L,non=False):
    a,b=L+2,L+3
    return ([(x,e*a,f*b) for x in (1,(-1 if non else 1)*(L+1))
             for e,f in product((1,-1),repeat=2)]
           +[(-j,j+1,e*a) for j in range(1,L+1) for e in (-1,1)])


def parites(h,non=False):
    from verifier_groupes_par_propagation import graphe_cubique,equations_vers_cnf
    return equations_vers_cnf(graphe_cubique(h),[1,1]+[0]*(2*h-3)+[int(non)])


def melanger(n,B,seed=3107):
    rng=Random(seed)
    perm=rng.sample(range(n),n)
    flip=[rng.randrange(2) for _ in perm]
    out=[]
    for p,row,b in B:
        t=rng.choice((-1,1))
        z=[(perm[i],a*t*(1-2*flip[i])) for i,a in row]
        rng.shuffle(z)
        out.append((p,z,(t*(b-sum(a*flip[i] for i,a in row)))%p))
    rng.shuffle(out)
    return out


def controles():
    from verifier_obstacle_paires import compiler,coder,garde
    from projeter_paires_de_totaux import fano
    from combiner_totaux import totaux as avant
    from verifier_totaux_et_couplage import correct
    for n,B,v in ((13,coder(garde(),7),'OUI'),(14,fano(),'NON')):
        assert avant(n,B)[0]=='INCONNU'
        for seed in range(10):
            assert totaux(n,melanger(n,B,seed))[0]==v
    option=[x for x in product((0,1),repeat=7)
            if all(any(x[abs(i)-1]^(i<0) for i in c) for c in zeros())]
    assert option==[(0,)*7]
    print('Pièces de 13 et 14 bits, 20 permutations. Table des constantes OK')
    for cnf in ([(1,2,-3)],[(1,1,1),(-1,-1,-1)]):
        n,B=compiler(difficile(cnf))
        v,x,st=totaux(n,melanger(n,B))
        assert v=='INCONNU' and not st['rangs'] and len(st['composantes'])==1
        print('Limite',n,v,st)
    for non in (False,True):
        n,B=compiler(chaine(24,non))
        v,x,st=totaux(n,melanger(n,B))
        assert v==('NON' if non else 'OUI')
        assert len(st['rangs'])>=12
        print('Chaîne',n,v,st)
    rng=Random(51963)
    compte=Counter()
    for _ in range(400):
        n=rng.randrange(4,10)
        B=[]
        for k in range(rng.randrange(1,11)):
            p=rng.choice([3,5,7,9])
            row=[(i,rng.choice((-1,1))) for i in rng.sample(range(n),rng.randrange(1,5))]
            B.append((p,row,rng.randrange(p)))
        vrai=any(correct(x,B) for x in product((0,1),repeat=n))
        v,x,st=totaux(n,B)
        assert v=='INCONNU' or (v=='OUI')==vrai
        compte[vrai,v]+=1
    print('Tables exhaustives de mesures',compte)
    compte=Counter()
    for _ in range(300):
        n=rng.randrange(4,10)
        T=[[(i,rng.choice((-1,1))) for i in rng.sample(range(n),rng.randrange(2,5))]
           for j in range(rng.randrange(1,14))]
        vrai=any(all(len({x[i]^(s<0) for i,s in row})==2 for row in T)
                 for x in product((0,1),repeat=n))
        v,x,st=nae(n,T)
        assert v=='INCONNU' or (v=='OUI')==vrai
        compte[vrai,v]+=1
    print('Tables exhaustives de NAE signées',compte)


def grandes():
    from verifier_obstacle_paires import compiler
    for non in (False,True):
        n,B=compiler(parites(64,non))
        v,x,st=totaux(n,melanger(n,B))
        assert v==('NON' if non else 'OUI')
        assert st['boules']==1+6*512 and st['ponts']==512
        print('Parités',n,len(B),v,st,flush=True)
    test=[c for h in range(19) for c in zeros(1+7*h)]
    n,B=compiler(test)
    v,x,st=totaux(n,melanger(n,B))
    assert v=='OUI' and st['composantes']==(7,)*19
    print('Sous-espaces',n,len(B),v,st,flush=True)


def compiler_triplets():
    from verifier_obstacle_paires import compiler
    from lire_blocs_modulaires import construire_blocs,lire_blocs
    from verifier_totaux_depuis_les_triplets import naeval
    for non in (False,True):
        n,B=compiler(parites(3,non))
        t=construire_blocs(n,B,Random(31))
        N,mesures,lever=lire_blocs(t)
        v,x,st=totaux(N,mesures)
        assert N==n and v==('NON' if non else 'OUI')
        if x is not None:
            y=lever(x)
            assert all(naeval(c,y) for c in t)
        print('Triplets',len(t),max(abs(i) for c in t for i in c),v,st,flush=True)
        del t,lever


if __name__=='__main__':
    controles()
    if '--rapide' not in sys.argv:
        grandes()
        compiler_triplets()
