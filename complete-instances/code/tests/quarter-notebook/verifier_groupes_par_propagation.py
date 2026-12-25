"""Section signée d'un quotient de triplets, élimination, puis fermeture par parités.
Seules les fonctions d'essai construisent des exemples. La recherche ne reçoit que t,s.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
import sys
from verifier_quotient_apres_horn import compacter, reduire, Liens


def forme(mot):
    """Normalise un NAE signé à complément global près. None signifie tautologie."""
    c = {}
    for i, a in mot:
        if c.get(i, a) != a:
            return None
        c[i] = a
    premier = c[min(c)]
    return tuple((i, c[i]*premier) for i in sorted(c))


def section(correspondances):
    """Une ligne d'une table donne un antécédent par variable de la portée."""
    voisins = defaultdict(list)
    candidats = defaultdict(set)
    for cl, lignes in correspondances.items():
        variables = [i for i, _ in cl]
        for j,i in enumerate(variables):
            application = {ligne[j]:ligne for ligne in lignes}
            if len(application) != len(lignes):
                return None
            voisins[i].append((variables, application))
            candidats[i].update(application)
    choix = {}
    for i in voisins:
        if i in choix:
            continue
        for x in sorted(candidats[i]):
            affect = {i:x}
            pile = [i]
            ok = True
            while pile and ok:
                j = pile.pop()
                for variables, application in voisins[j]:
                    ligne = application.get(affect[j])
                    if ligne is None:
                        ok = False
                        break
                    for k,y in zip(variables, ligne):
                        if k in affect:
                            if affect[k] != y:
                                ok = False
                                break
                        else:
                            affect[k] = y
                            pile.append(k)
                    if not ok:
                        break
            if ok:
                choix.update(affect)
                break
        else:
            return None
    return choix


def projeter(triplets, s, stats):
    """Préserve toutes les satisfiabilités. Si la section manque, abstention."""
    try:
        # Le détecteur de blocs du §60 suppose les triplets linéaires.
        def lineaire():
            vus=set()
            for cl in triplets:
                for e in combinations(sorted(cl),2):
                    if e in vus:return False
                    vus.add(e)
            return True
        if lineaire():
            l,cert,brut=compacter(triplets,len(s))
        else:
            l,cert,brut=Liens(len(s)),[],triplets
        # Les sommets privés doivent être réellement privés, même hors degré quatre.
        prives={i for ordre,_ in cert for i in ordre[4:]}
        if (len(prives)!=9*len(cert) or
            any(i in prives for ordre,_ in cert for i in ordre[:4]) or
            any(i in prives for cl in brut for i in cl)):
            return 'INCONNU'
        actifs=reduire(l,brut)
    except ValueError:
        return 'NON'
    stats['blocs']=len(cert)
    # Photographier chaque ancienne classe et ses signes avant le pliage.
    avant={i:l.lire(i) for t in actifs for i in t}
    motifs=defaultdict(list)
    for cl in actifs:
        motifs[tuple(sorted(avant[i][0] for i in cl))].append(cl)
    try:
        for paquet in motifs.values():
            if len(paquet)<2:continue
            for i,j,k in paquet:
                if s[i]==s[j]==s[k]:continue
                l.lier(i,j,s[i]*s[j])
                l.lier(i,k,s[i]*s[k])
    except ValueError:
        return 'INCONNU'
    tables=defaultdict(set)
    for cl in actifs:
        image=forme(l.lire(i) for i in cl)
        if image is None:
            continue
        if len(image)!=3:
            return 'INCONNU'
        projection={l.lire(i)[0]:avant[i][0] for i in cl}
        tables[image].add(tuple(projection[j] for j,_ in image))
    choix=section(tables)
    if choix is None:
        return 'INCONNU'
    stats['section']=(len({r for r,_ in avant.values()}),len(choix),len(tables))
    # Vérification directe, sans réutiliser les propagations.
    assert all(tuple(choix[j] for j,_ in c) in tables[c] for c in tables)
    return l,cert,list(tables)


def eliminer(clauses):
    """Deux occurrences d'un bit peuvent être remplacées par une seule NAE."""
    clauses=list(clauses)
    pile=[]
    while True:
        pres=defaultdict(list)
        for h,c in enumerate(clauses):
            for i,a in c:
                pres[i].append((h,a))
        for i,where in pres.items():
            if len(where)!=2: continue
            (h,a),(k,b)=where
            gauche,droite=clauses[h],clauses[k]
            # Dans le mot de droite, inverser tous les signes si besoin.
            fusion=forme([(j,e) for j,e in gauche if j!=i]+[(j,-a*b*e) for j,e in droite if j!=i])
            if fusion is not None and len(fusion)>4: continue
            pile.append((i,gauche,droite))
            clauses.pop(k); clauses.pop(h)
            if fusion is not None:
                if len(fusion)<2: return None,pile
                clauses.append(fusion)
            break
        else:
            return clauses,pile


def reduit(m,b,base):
    # La base est triangulaire, avec les plus hauts bits comme pivots.
    reste=0
    while m:
        k=m.bit_length()-1
        if k not in base:
            reste |= 1<<k
            m ^= 1<<k
        else:
            a,r=base[k]
            m ^= a
            b ^= r
    return reste,b


def canonique(equations,base):
    """Sous-espace affine interdit dans les coordonnées libres, ou ensemble vide."""
    p={}
    for m,b in equations:
        m,b=reduit(m,b,base)
        m,b=reduit(m,b,p)
        if not m:
            if b: return None
            continue
        k=m.bit_length()-1
        for j,(u,v) in p.items():
            if (u>>k)&1:p[j]=(u^m,v^b)
        p[k]=m,b
    cle=tuple(p[k][0] for k in sorted(p))
    mot=sum(p[k][1]<<j for j,k in enumerate(sorted(p)))
    return cle,mot


def parites(clauses,stats):
    """Fermeture de Gauss des contraintes dont les directions coïncident."""
    ids=sorted({i for c in clauses for i,_ in c})
    pos={i:1<<j for j,i in enumerate(ids)}
    exclusions=[]
    for c in clauses:
        (j,b)=c[0]
        exclusions.append([(pos[i]^pos[j],int(a!=b)) for i,a in c[1:]])
    base={}
    stats['tours']=[]
    while True:
        paquets=defaultdict(set)
        for eqs in exclusions:
            reponse=canonique(eqs,base)
            if reponse is None:continue
            cle,mot=reponse
            paquets[cle].add(mot)
        rang=len(base)
        stats['tours'].append((rang,len(paquets)))
        for cle,interdits in paquets.items():
            libres=[i for i in range(1<<len(cle)) if i not in interdits]
            if not libres:return 'NON'
            for combinaison in range(1,1<<len(cle)):
                bits={(v&combinaison).bit_count()%2 for v in libres}
                if len(bits)>1:continue
                u=0
                for j,w in enumerate(cle):
                    if (combinaison>>j)&1:u^=w
                u,b=reduit(u,bits.pop(),base)
                if not u:
                    if b:return 'NON'
                else:base[u.bit_length()-1]=(u,b)
        if len(base)==rang:
            break
    if paquets:
        return 'INCONNU'
    valeur=0
    for i,(u,b) in sorted(base.items()):
        if (valeur&u).bit_count()%2!=b: valeur |= 1<<i
    return {i:1-2*int(bool(valeur&pos[i])) for i in ids}


def bon(cl,y):
    return len({a*y[i] for i,a in cl})==2


def sondage(clauses,stats):
    """Un ancrage commun, détection des valeurs impossibles dans les implications binaires."""
    import networkx as nx
    if not clauses:return {}
    commun=set.intersection(*({i for i,a in cl} for cl in clauses))
    if not commun:return "INCONNU"
    ancre=min(commun)
    ids=sorted({i for cl in clauses for i,a in cl})
    place={i:j for j,i in enumerate(ids)}
    mots=[]
    for cl in clauses:
        d=dict(cl)
        # Avec y_ancre=1, il faut au moins un terme de signe opposé.
        mots.append(tuple((i,-d[ancre]*a) for i,a in cl if i!=ancre))

    def restreindre(mots,fixes):
        resultat=[]
        for cl in mots:
            if any(fixes.get(i)==a for i,a in cl):continue
            r=tuple((i,a) for i,a in cl if i not in fixes)
            if not r:return None
            resultat.append(r)
        return resultat

    def composantes(mots):
        if mots is None:return None
        g=nx.DiGraph()
        for cl in mots:
            if len(cl)>2:continue
            (i,a),(j,b)=cl[0],cl[-1]
            g.add_edge((i,-a),(j,b))
            g.add_edge((j,-b),(i,a))
        cc=list(nx.strongly_connected_components(g))
        if any((i,-a) in c for c in cc for i,a in c):return None
        return cc

    fixes={ancre:1}
    for i in ids:
        if i==ancre:continue
        possibles=[a for a in (-1,1) if composantes(restreindre(mots,{i:a})) is not None]
        if not possibles:return 'NON'
        if len(possibles)==1:fixes[i]=possibles[0]
    stats['forces']=len(fixes)-1
    mots=restreindre(mots,fixes)
    cc=composantes(mots)
    if cc is None:return 'NON'
    l=Liens(len(ids))
    try:
        for c in cc:
            i,a=next(iter(c))
            for j,b in c:l.lier(place[i],place[j],a*b)
    except ValueError:return 'NON'

    def rep(i):
        j,r=l.lire(place[i])
        return ids[j],r
    restants=[]
    for cl in mots:
        signes={}
        for i,a in cl:
            j,r=rep(i)
            if signes.get(j,a*r)!=a*r:break
            signes[j]=a*r
        else:restants.append(tuple(signes.items()))
    polarites=defaultdict(set)
    for cl in restants:
        for i,a in cl: polarites[i].add(a)
    purs={i:next(iter(d)) for i,d in polarites.items() if len(d)==1}
    restants=restreindre(restants,purs)
    if restants is None:return 'NON'
    stats['apres_sondage']=(len({i for cl in restants for i,a in cl}),len(restants))
    nae=[forme([(ancre,1)]+[(i,-a) for i,a in cl]) for cl in restants]
    suite={}
    z=parites(nae,suite)
    stats['tours_sondage']=suite['tours']
    if isinstance(z,str):return z
    orientation=z.get(ancre,1)
    racines={i:orientation*a for i,a in z.items()}
    racines.update(purs)
    y=dict(fixes)
    for i in ids:
        j,r=rep(i)
        y.setdefault(i,r*racines.get(j,1))
    assert all(bon(c,y) for c in clauses)
    return y


def resoudre(clauses,stats,sonder=False,extension=None):
    residu,pile=eliminer(clauses)
    stats['fusions']=len(pile)
    if residu is None:return 'NON'
    y=parites(residu,stats)
    if y=="INCONNU" and sonder:y=sondage(residu,stats)
    if y=="INCONNU" and extension is not None:y=extension(residu,stats)
    if isinstance(y,str):return y
    for i,a,b in reversed(pile):
        for j,_ in a+b:y.setdefault(j,1)
        for signe in (-1,1):
            y[i]=signe
            if bon(a,y) and bon(b,y):break
        else: raise AssertionError('relèvement de degré deux')
    assert all(bon(c,y) for c in clauses)
    return y


def groupes_par_propagation(triplets,s,sonder=True,extension=None):
    """Résout exactement les instances certifiées. Sur H(s)=1, NON exclut toute baisse.
    Retourne statut, groupe de bascule éventuel et contrôles des réductions.
    """
    t=list(triplets)
    stats={}
    p=projeter(t,s,stats)
    if isinstance(p,str): return p,None,stats
    l,cert,clauses=p
    z=resoudre(clauses,stats,sonder,extension)
    if isinstance(z,str):return z,None,stats
    y=[u*z.get(j,1) for j,u in map(l.lire,range(len(s)))]
    for ordre,index in cert:
        signe=y[ordre[0]]*(1 if index&1 else -1)
        for r,i in enumerate(ordre): y[i]=signe*(1 if (index>>r)&1 else -1)
    assert all(len({y[i] for i in cl})==2 for cl in t)
    u=tuple(i for i,v in enumerate(y) if v!=s[i])
    return 'OUI',u,stats


def graphe_cubique(h):
    """Échelle circulaire à 2h sommets et 3h arêtes, indices d'arêtes à partir de un."""
    assert h>=3
    return [(1+i+h*j,1+(i+1)%h+h*j,1+2*h+i) for j in (0,1) for i in range(h)]


def equations_vers_cnf(supports,second):
    clauses=[]
    for t,b in zip(supports,second):
        e=0
        for bits in product((0,1),repeat=3):
            if sum(bits)%2==b:continue
            # bit 1 si le littéral positif est vrai. Écarter le mot interdit.
            c=tuple(i*(1-2*z) for i,z in zip(t,bits))
            c=c[e%3:]+c[:e%3]
            clauses.append(c)
            e+=1
    return clauses


def essayer(h,impair,anciens=False):
    from verifier_barriere_un_seul_conflit import construire
    from verifier_bascule_collective_horn import deguise,fermeture
    from verifier_quotient_apres_horn import chercher
    b=[1,1]+[0]*(2*h-2)
    if impair:b[-1]^=1
    cnf=equations_vers_cnf(graphe_cubique(h),b)
    f,s,_,_,_=construire(cnf)
    t,v=deguise(f,s,71237+int(impair))
    del f,s
    assert sum(v[i]==v[j]==v[k] for i,j,k in t)==1
    etat,groupe,stats=groupes_par_propagation(t,v)
    print(h,'graphe',len(v),'bits',len(t),'triplets',etat,stats,flush=True)
    assert etat==('NON' if impair else 'OUI')
    if groupe is not None:
        z=set(groupe)
        delta=sum((1 if v[i]!=v[j] else -1) for cl in t for i,j in combinations(cl,2) if (i in z)!=(j in z))
        assert delta==-2
        print('bascule',len(z),'coût signé',delta,flush=True)
    if anciens:
        print('Horn',bool(fermeture(t,v)),'quotient et morceaux',bool(chercher(t,v,morceaux=True)),flush=True)


def contrainte_de_garde():
    # z=1 forcerait a ou b, puis c, d et e, en contradiction avec la dernière paire.
    z,a,b,c,d,e=range(1,7)
    return [(-z,a,b),(-z,-a,c),(-z,-b,c),(-z,-c,d),(-z,-d,e),(-z,-e,-c),
            (a,b,d),(a,b,e)]


def double_garde():
    z=1
    B=(2,3,4)
    u=(5,6,7)
    v=(8,9,10)
    r=[tuple(-a for a in B)]
    for i in range(3):
        r.extend([(-z,B[i],u[i]),(-z,-u[i],v[i]),(-z,-v[i],B[i]),(z,u[i],v[(i+1)%3])])
    return r


def supports_distincts(source,double=False):
    """Réduire toute 3-CNF en imposant des supports distincts et degré au moins trois."""
    g=double_garde() if double else contrainte_de_garde()
    clones=defaultdict(list)
    j=11 if double else 7
    z=1
    for cl in source:
        mot=[]
        for i in cl:
            clones[abs(i)].append(j)
            mot.append(j if i>0 else -j)
            j+=1
        g.append(tuple(mot))
    for bloc in clones.values():
        while len(bloc)<3:
            bloc.append(j)
            j+=1
        g.extend((-x,y,z) for x,y in zip(bloc,bloc[1:]+bloc[:1]))
    assert len({tuple(sorted(map(abs,t))) for t in g})==len(g)
    assert min(Counter(abs(j) for c in g for j in c).values())>=3
    return g


def verifier_tables():
    from verifier_symetries_et_sources_sat import PARALLELES, EQ, NOMS
    from verifier_quotient_apres_horn import blocs
    assert len(blocs([tuple(NOMS.index(i) for i in cl) for cl in EQ],13)[0])==1
    g=Liens(12)
    for k in (0,2,3):
        for i,j,z in PARALLELES[k]:
            g.lier(i,j,1)
            g.lier(i,z,1)
    assert len({g.lire(i) for i in range(12)})==1
    garde=contrainte_de_garde()
    valeurs=[]
    for valeur in product((False,True),repeat=6):
        if all(any((i>0)==valeur[abs(i)-1] for i in cl) for cl in garde): valeurs.append(valeur[0])
    assert valeurs and not any(valeurs)
    hasard=Random(317)
    compte=Counter()
    for _ in range(800):
        n=hasard.randint(3,8)
        f=[forme((i,hasard.choice((-1,1))) for i in hasard.sample(range(n),3))
           for j in range(hasard.randint(1,3*n))]
        r=resoudre(f,{})
        vrai=any(all(bon(c,mot) for c in f) for mot in product((-1,1),repeat=n))
        compte['OUI' if isinstance(r,dict) else r]+=1
        if r!='INCONNU': assert vrai==(r!='NON')
    print("800 systèmes signés contre leurs tables",dict(compte))
    # Section sur des triplets de fibres, y compris les circuits sans section.
    compte=Counter()
    for _ in range(160):
        tables={}
        for ports in hasard.sample(list(combinations(range(6),3)),hasard.randrange(1,8)):
            permutations=[hasard.sample(range(3),3) for i in ports]
            tables[tuple((i,1) for i in ports)]=set(zip(*permutations))
        vrai=any(all(tuple(choix[i] for i,a in cl) in lignes for cl,lignes in tables.items())
                 for choix in product(range(3),repeat=6))
        assert vrai==(section(tables) is not None)
        compte[vrai]+=1
    print("160 problèmes de section contre leurs tables",dict(compte))
    for n in (3,7,8):
        f=supports_distincts(list(product((1,-1),(2,-2),(3,-3)))[:n])
        mots=[forme([(0,1)]+[(abs(i),1 if i>0 else -1) for i in cl]) for cl in f]
        r={}
        assert resoudre(mots,r)=='INCONNU'
        assert r['tours']==[(0,len(f))]
        resultat=resoudre(mots,{},True)
        assert resultat=='NON' if n==8 else isinstance(resultat,dict) or resultat=='INCONNU'
    print("Garde et résidus à supports distincts vérifiés.")


def verifier_obstruction():
    from verifier_barriere_un_seul_conflit import construire
    from verifier_bascule_collective_horn import deguise
    f,s,_,_,_=construire(contrainte_de_garde())
    t,v=deguise(f,s,36)
    assert sum(v[i]==v[j]==v[k] for i,j,k in t)==1
    etat,groupe,stats=groupes_par_propagation(t,v)
    assert etat=='OUI' and stats['tours']==[(0,8)] and stats['forces']==1
    _,_,y,_,_=construire(contrainte_de_garde(),{1:-1,2:1,3:1,4:1,5:1,6:1})
    assert all(len({y[i] for i in cl})==2 for col in f for cl in col)
    print("Obstruction satisfaisable",len(v),"bits,",len(t),"triplets",stats)


def verif_sondage():
    alea=Random(76)
    compte=Counter()
    for _ in range(300):
        n=alea.randint(4,8)
        f=[forme([(0,1)]+[(i,alea.choice((-1,1))) for i in alea.sample(range(1,n),3)])
           for j in range(alea.randint(2,5*n))]
        r=sondage(f,{})
        vrai=any(all(bon(c,v) for c in f) for v in product((-1,1),repeat=n))
        compte['OUI' if isinstance(r,dict) else r]+=1
        if r!='INCONNU':assert vrai==(r!='NON')
    print("Sondages contre 300 tables",dict(compte))
    for h in (3,8):
        for impair in (0,1):
            b=[1,1]+[0]*(2*h-3)+[impair]
            cnf=supports_distincts(equations_vers_cnf(graphe_cubique(h),b))
            f=[forme([(0,1)]+[(abs(i),1 if i>0 else -1) for i in cl]) for cl in cnf]
            stats={}
            r=resoudre(f,stats,True)
            assert (r=='NON') if impair else isinstance(r,dict)
            print("Supports tous distincts",h,impair,stats)


def verifier_double_garde():
    from verifier_barriere_un_seul_conflit import construire
    from verifier_bascule_collective_horn import deguise
    g=double_garde()
    mots=[x for x in product((False,True),repeat=10)
          if all(any((i>0)==x[abs(i)-1] for i in cl) for cl in g)]
    assert mots and not any(m[0] for m in mots)
    print("Garde de 13 clauses,",len(mots),"modèles, tous avec z=0.")
    for n in (7,8):
        f=supports_distincts(list(product((1,-1),(2,-2),(3,-3)))[:n],True)
        nae=[forme([(0,1)]+[(abs(i),1 if i>0 else -1) for i in cl]) for cl in f]
        r={}
        assert resoudre(nae,r,True)=='INCONNU'
        assert r['forces']==0 and r['apres_sondage']==(10+3*n,len(f))
        print("Source",n,"clauses, abstention certifiée sur",len(f),"portées distinctes.")
    f,s,_,_,_=construire(g)
    t,v=deguise(f,s,375)
    etat,groupe,stats=groupes_par_propagation(t,v)
    assert etat=='INCONNU'
    _,_,y,_,_=construire(g,{i+1:2*int(a)-1 for i,a in enumerate(mots[0])})
    assert all(len({y[i] for i in cl})==2 for col in f for cl in col)
    print("Abstention avec modèle indépendant",len(v),"bits,",len(t),"triplets",stats)


if __name__=='__main__':
    verifier_tables()
    verif_sondage()
    verifier_obstruction()
    verifier_double_garde()
    if '--tables' not in sys.argv:
        h=int(next((a for a in sys.argv[1:] if not a.startswith('--')),'3'))
        essayer(h,False,'--anciens' in sys.argv)
        essayer(h,True)
