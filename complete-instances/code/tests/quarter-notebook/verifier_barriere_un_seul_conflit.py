"""Ajout au §58. Un conflit initial, deux réseaux d'égalité expansifs.

python3 verifier_barriere_un_seul_conflit.py
Option --solveur pour vérifier la couche 0 des deux petites instances via OR-Tools.
"""
from collections import Counter
from itertools import combinations, product
from math import isqrt, sqrt
from random import Random
import sys

from verifier_coupe_un_seul_conflit import chaine, verifier_bloc
from verifier_symetries_et_sources_sat import EQ, NOMS, PARALLELES


def expanseur(r):
    """Quatre permutations du tore. Conserver arcs parallèles et boucles."""
    def i(x, y):
        return r*(x % r)+y % r

    for x, y in product(range(r), repeat=2):
        for a, b in ((x+2*y, y), (x+2*y+1, y), (x, y+2*x), (x, y+2*x+1)):
            yield i(x, y), i(a, b)


def coupe(arcs, s):
    return sum((i in s) != (j in s) for i, j in arcs)


def verifier_expanseur():
    for r in (1, 2, 3, 4):
        q = r*r
        arcs = tuple(expanseur(r))
        assert all(Counter(a[j] for a in arcs) == Counter({i:4 for i in range(q)}) for j in (0, 1))
        for masque in range(1 << q):
            s = {i for i in range(q) if masque >> i & 1}
            # 8−5√2 > 9/10, borne rationnelle vérifiée sur chaque coupe.
            assert 10*q*coupe(arcs, s) >= 9*len(s)*(q-len(s))
    print("Coupes des tores de côtés 1 à 4 vérifiées exhaustivement.")


def construire(cnf, modele=None):
    """Logique du §58 avec un t_j et un F_j par clause, puis compilation en EQ."""
    assert cnf and all(len(c) == 3 and 0 not in c for c in cnf)
    m = len(cnf)
    r = isqrt(m-1)+1
    q = r*r
    variables = {abs(l) for c in cnf for l in c}
    t = max(variables)+1
    familles = (t, t+q)
    f = t+q
    initial = {i:1 for i in variables}
    initial.update({t+i:1 for i in range(q)})
    initial.update({f+i:-1 for i in range(q)})
    cible = None if modele is None else dict(modele)
    if cible is not None:
        cible.update({x:-1 for x in range(t, t+2*q)})

    def lire(etat, l):
        return etat[l] if l > 0 else -etat[-l]

    mots = [(t, -f, -f), (f, -f, f)]
    for j, (a, b, c) in enumerate(cnf):
        u = t+2*q+2*j
        v = u+1
        mots.extend(((t+j, a, u), (-u, b, v), (-v, c, f+j)))
        for etat in (initial, cible):
            if etat is not None:
                etat[u], etat[v] = chaine(etat[t+j], lire(etat, a), lire(etat, b), lire(etat, c), etat[f+j])
    mots.extend((x, -x, -x) for x in sorted(initial))
    arcs = tuple(expanseur(r))
    for base in familles:
        mots.extend((base+i, -(base+j), -(base+j)) for i, j in arcs)
    w = len(variables)+2*m+2*q
    assert len(initial) == w and len(mots) == 2+3*m+w+8*q

    # Chaque occurrence a un port 4 distinct. Les représentants sont les ports 1
    # de la première cellule de chaque fil positif, dans la couche zéro.
    fils = {}
    representants = {}
    interne = [[] for _ in range(4)]
    depart, solution = [], []
    for lettre, nombre in sorted(Counter(l for c in mots for l in c).items()):
        fils[lettre] = []
        representants[lettre] = 12*len(depart)
        jonction = None
        for etape in range(nombre):
            bloc = {}
            for a in NOMS:
                if a == "2" and jonction is not None:
                    bloc[a] = jonction
                else:
                    bloc[a] = len(depart)
                    rel = 1 if a in "1234cfi" else -1
                    depart.append(rel*lire(initial, lettre))
                    if cible is not None:
                        solution.append(rel*lire(cible, lettre))
            fils[lettre].append(bloc["4"])
            jonction = bloc["3"]
            rang = (0, 2, 3, 1) if etape % 2 else (0, 2, 1, 3)
            for k, texte in enumerate(EQ):
                interne[rang[k//4]].append(tuple(bloc[a] for a in texte))
    ext = [tuple(fils[l].pop() for l in c) for c in mots]
    assert not any(fils.values())
    n = len(depart)
    assert n == 36*len(mots)+2*w
    partitions = []
    for couleur in range(4):
        couche = interne[couleur]
        if couleur == 1:
            couche = ext+couche
        absents = set(range(n))-{x for c in couche for x in c}
        p = []
        for h in range(12):
            ligne = couche
            if h and couleur == 1:
                (a, b, c), (d, e, g) = couche[:2]
                ligne = [(d, b, c), (a, e, g)]+couche[2:]
            p.extend(tuple(12*x+h for x in a) for a in ligne)
        p.extend(tuple(12*x+h for h in a) for x in absents for a in PARALLELES[couleur])
        partitions.append(p)

    def dupliquer(etat):
        return tuple(v if h < 4 else -v for v in etat for h in range(12))

    points = [[representants[base+i] for i in range(q)] for base in familles]
    return partitions, dupliquer(depart), dupliquer(solution), points, arcs


def cout(partitions, etat):
    return sum(etat[i] == etat[j] == etat[k] for p in partitions for i, j, k in p)


def controler(partitions, s, y, points, arcs):
    n = len(s)
    q = len(points[0])
    assert len(partitions) == 4 and len(arcs) == 4*q
    degres = bytearray(n)
    vus = set()
    racines = list(range(n))

    def racine(i):
        while racines[i] != i:
            racines[i] = racines[racines[i]]
            i = racines[i]
        return i

    for p in partitions:
        assert sorted(i for c in p for i in c) == list(range(n))
        for c in p:
            for i, j in combinations(sorted(c), 2):
                vus.add(n*i+j)
                if s[i] != s[j]:
                    degres[i] += 1
                    degres[j] += 1
                    racines[racine(i)] = racine(j)
    assert len(vus) == 4*n
    assert min(degres) >= 5 and all(racine(i) == racine(0) for i in range(n))
    assert cout(partitions, s) == 1
    assert all(s[i] == 1 for i in points[0]) and all(s[i] == -1 for i in points[1])
    if y:
        assert cout(partitions, y) == 0
        assert all(y[i] == -1 for groupe in points for i in groupe)
        # Milieu du segment dans le cube, en arithmétique entière.
        z = [a+b for a, b in zip(s, y)]
        milieu16 = sum(4+z[i]*z[j]+z[j]*z[k]+z[k]*z[i]
                       for p in partitions for i, j, k in p)
        assert 20*milieu16 >= 9*(q-1)
        print("Énergie du milieu du segment direct", milieu16/16)
    print("q =", q, "bits physiques", n, "triplets", 4*n//3,
          "H initial 1, degré bicolore minimum", min(degres),
          "cible relue" if y else "sans cible fournie")


def essais():
    verifier_bloc()
    verifier_expanseur()
    # Contrôle des ports sur une arête, pour toutes les valeurs possibles.
    # x, y sont les représentants. a est au départ de la liaison, b, c à son arrivée.
    # t, u, v sont sur le triplet de complémentation de y.
    for x, y, a, b, c, t, u, v in product((-1, 1), repeat=8):
        fil_x = (x != a)
        fil_y = (y != t)
        fil_oppose = len({u, v, b, c}) > 1
        assert (x == y or fil_x or fil_y or fil_oppose or t == u == v or a == b == c)
    complet = list(product((1, -1), (2, -2), (3, -3)))
    for f in (complet[:-1], complet, list(combinations(range(1, 9), 3))[:36]):
        y = next((dict(enumerate(t, 1)) for t in product((1, -1), repeat=max(abs(l) for c in f for l in c))
                  if all(any((l > 0) == (t[abs(l)-1] == 1) for l in c) for c in f)), None)
        partitions, s, destination, points, arcs = construire(f, y)
        controler(partitions, s, destination, points, arcs)
        if "--solveur" in sys.argv and len(f) <= 8:
            from verifier_coupe_un_seul_conflit import couche_zero
            couche_zero((c for p in partitions for c in p), y is not None)
        if len(f) == 36:
            assert (8-5*sqrt(2))*(len(points[0])-1) > 32
        if len(f) == 7:
            # Contrôle de la charge des coupes sur des états intermédiaires.
            alea = Random(621)
            for _ in range(24):
                etat = [b if alea.randrange(2) else a for a, b in zip(s, destination)]
                h = cout(partitions, etat)
                for groupe in points:
                    bascules = {i for i, x in enumerate(groupe) if etat[x] != s[x]}
                    assert coupe(arcs, bascules) <= 8*h


if __name__ == "__main__":
    essais()
