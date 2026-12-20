"""§58. 3-CNF vers une seule baisse à trouver, avec quatre partitions et spectre borné."""
from collections import Counter
from itertools import product, combinations
import networkx as nx
import sympy as sp

from verifier_symetries_et_sources_sat import EQ, NOMS, PARALLELES
from verifier_onde_et_flot_signe import cout, graphe


def chaine(t, a, b, c, f):
    for u,v in product((1,-1), repeat=2):
        if all(len(set(e))>1 for e in ((t,a,u),(-u,b,v),(-v,c,f))):
            return u,v
    return None


def verifier_bloc():
    for entree in product((1,-1),repeat=5):
        assert (chaine(*entree) is not None)==(len(set(entree))>1)
    mots=[]
    for affect in product((1,-1),repeat=len(NOMS)):
        m=dict(zip(NOMS,affect))
        if not all(len({m[a] for a in t})==2 for t in EQ): continue
        mots.append(affect[:4])
    assert Counter(mots)==Counter({(1,)*4:3, (-1,)*4:3})
    E=sp.Matrix([[int(i in cl) for i in NOMS] for cl in EQ])
    G=10*E.T*E-3*sp.eye(13)
    mineurs=[G[:i,:i].det() for i in range(1,14)]
    assert min(mineurs)>0
    print('32 entrées de chaîne, 8192 états EQ, mineurs positifs',mineurs)


def construire(cnf, modele=None):
    """Les variables de la CNF sont les entiers positifs des littéraux en valeur absolue."""
    assert cnf and all(len(cl)==3 and 0 not in cl for cl in cnf)
    variables=sorted(set(abs(i) for cl in cnf for i in cl))
    f=max(variables)+1
    t=f+1
    mots=[(t,-f,-f),(f,-f,f)]
    dep={i:1 for i in variables}
    dep.update({f:-1,t:1})
    dest=None
    if modele is not None:
        dest={i:modele[i] for i in variables}
        dest.update({f:-1,t:-1})

    def lire(m,i):
        return m[i] if i>0 else -m[-i]

    for j,(a,b,c) in enumerate(cnf):
        u,v=t+2*j+1,t+2*j+2
        mots.extend(((t,a,u),(-u,b,v),(-v,c,f)))
        for m in (dep,dest):
            if m is None: continue
            paire=chaine(m[t],lire(m,a),lire(m,b),lire(m,c),m[f])
            assert paire is not None
            m[u],m[v]=paire
    mots.extend((i,-i,-i) for i in sorted(dep))
    couleurs=[[] for _ in range(4)]
    ports={}
    depart=[]
    solution=[]
    for lettre, nb in sorted(Counter(i for cl in mots for i in cl).items()):
        ports[lettre]=[]
        for j in range(nb):
            bloc={}
            for a in NOMS:
                if a=='2' and j:
                    bloc[a]=precedent
                else:
                    bloc[a]=len(depart)
                    signe=1 if a in '1234cfi' else -1
                    depart.append(signe*lire(dep,lettre))
                    if dest is not None: solution.append(signe*lire(dest,lettre))
            precedent=bloc['3']
            ports[lettre].append(bloc['4'])
            permutation=(0,2,1,3) if j%2==0 else (0,2,3,1)
            for ligne,cl in enumerate(EQ):
                couleurs[permutation[ligne//4]].append(tuple(bloc[a] for a in cl))
    depart_mots=[tuple(ports[i].pop() for i in cl) for cl in mots]
    assert not any(ports.values())
    n=len(depart)
    classes=[[] for _ in range(4)]
    for h in range(12):
        for r,coll in enumerate(couleurs):
            classes[r].extend(tuple(12*i+h for i in cl) for cl in coll)
        ext=[list(cl) for cl in depart_mots]
        if h: ext[0][0],ext[1][0]=ext[1][0],ext[0][0]
        classes[1].extend(tuple(12*i+h for i in cl) for cl in ext)
    for r,coll in enumerate(classes):
        manque=set(range(n))-{i//12 for cl in coll for i in cl}
        for i in sorted(manque):
            coll.extend(tuple(12*i+h for h in groupe) for groupe in PARALLELES[r])
        assert sorted(i for cl in coll for i in cl)==list(range(12*n))

    def dupliquer(m):
        return tuple(v if h<4 else -v for v in m for h in range(12))

    return [cl for coll in classes for cl in coll], dupliquer(depart), dupliquer(solution)


def controler(clauses,s,y):
    n=len(s)
    assert len(clauses)*3==4*n
    assert all(len(set(cl))==3 for cl in clauses)
    assert len({tuple(sorted(e)) for cl in clauses for e in combinations(cl,2)})==3*len(clauses)
    c,d=graphe(clauses,s)
    deg=Counter(i for e in c for i in e)
    assert len(deg)==n and min(deg.values())>=5 and nx.is_connected(nx.Graph(c))
    assert cout(clauses,s)==1
    if y:
        assert cout(clauses,y)==0
        u={i for i in range(n) if s[i]!=y[i]}
        delta=lambda a:sum((i in u)!=(j in u) for i,j in a)
        assert delta(c)-delta(d)==-2
    print(n, 'sommets',len(clauses),'triplets, H initial 1, degré bicolore minimum',min(deg.values()),
          'témoin vérifié' if y else 'sans témoin')


def couche_zero(clauses,attendu):
    from ortools.sat.python import cp_model
    couche=[cl for cl in clauses if all(i%12==0 for i in cl)]
    modele=cp_model.CpModel()
    b={i:modele.new_bool_var(str(i)) for cl in couche for i in cl}
    for cl in couche:
        modele.add_bool_or([b[i] for i in cl])
        modele.add_bool_or([b[i].Not() for i in cl])
    solveur=cp_model.CpSolver()
    solveur.parameters.num_search_workers=1
    solveur.parameters.max_time_in_seconds=20
    resultat=solveur.solve(modele)
    print('Contrôle indépendant de la couche 0,',len(b),'bits et',len(couche),'triplets',solveur.status_name(resultat))
    assert resultat in ((cp_model.OPTIMAL,cp_model.FEASIBLE) if attendu else (cp_model.INFEASIBLE,))


if __name__=='__main__':
    verifier_bloc()
    complet=list(product((1,-1),(2,-2),(3,-3)))
    for cnf in (complet[:-1],complet):
        modeles=[dict(enumerate(x,1)) for x in product((1,-1),repeat=3)
                 if all(any((i>0)==(x[abs(i)-1]>0) for i in cl) for cl in cnf)]
        print(len(cnf),'clauses de départ, solutions',len(modeles))
        clauses,s,y=construire(cnf,modeles[0] if modeles else None)
        controler(clauses,s,y)
        couche_zero(clauses,bool(modeles))
