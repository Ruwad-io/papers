"""Décision exacte sur les signatures des lignes binaires. L'analyse tensorielle
compte les choix. La recherche ne matérialise jamais les cubes de lignes.
"""
from collections import Counter
from dataclasses import dataclass
from verifier_decision_projective import binaire, diminuer


def puissance_ceil(p, a, b):
    """Plus petit entier x avec x**p >= a/b, sans logarithme flottant."""
    lo, hi = 0, 1
    while hi**p*b < a:
        lo, hi = hi, 2*hi
    while hi > lo+1:
        m = (lo+hi)//2
        if m**p*b < a:
            lo = m
        else:
            hi = m
    return hi


def masse(k):
    return puissance_ceil(6, 3**(6*k), k*2**(4*k))


@dataclass(frozen=True)
class Phase:
    debut: int
    lourds: frozenset
    milieu: frozenset
    seuil: int
    rares: int
    elargir: bool


def commencer(T, B):
    E = len(T)
    if E <= B:
        return None
    d = Counter(abs(i) for t in T for i in t)
    U = puissance_ceil(50, E**51, B**51)
    L = puissance_ceil(10, E**7, B**7)
    h = puissance_ceil(20, E**7, B**7)
    gros = frozenset(i for i, v in d.items() if v > U)
    moyens = frozenset(i for i, v in d.items() if L <= v <= U)
    rares = sum(1 for c in T if gros.isdisjoint(map(abs, c))
                and not moyens.issuperset(map(abs, c)))
    large = 4*rares > E
    if large:
        moyens = frozenset(d)-gros
    return Phase(E, gros, moyens, h, rares, large)


def choix(C):
    occurrences = Counter(i for t in C for i in t)
    if not occurrences:
        return 0, 0
    i = max(occurrences, key=occurrences.get)
    return i, occurrences[i]


def decider(C, B=None):
    """Les clauses sont des tuples de littéraux signés à partir de 1.
    Une ligne au plus sur chaque paire. B est modifiable pour les essais.
    """
    C = [tuple(c) for c in C]
    if not C:
        return {}, Counter()
    n = max((abs(i) for c in C for i in c), default=1)
    if B is None:
        B = masse(n.bit_length())
    if B <= 0:
        raise ValueError("Masse non positive")
    vues = set()
    for c in C:
        w = sorted(map(abs, c))
        if (w and not w[0]) or len(set(w)) != len(w) or len(w) > 3:
            raise ValueError("Clause incorrecte")
        for j, i in enumerate(w):
            for a in w[:j]:
                if (a, i) in vues:
                    raise ValueError("Deux clauses ont une paire commune")
                vues.add((a, i))
    stats = Counter()
    # Recherche en profondeur itérative, au plus une alternative par profondeur.
    pile = [(C, {}, None, 0, 0, 0)]
    while pile:
        F, y, phase, nb2, nb3, marques = pile.pop()
        stats['noeuds'] += 1
        while True:
            if any(not c for c in F):
                break
            U = {c[0] for c in F if len(c) == 1}
            if any(-v in U for v in U):
                break
            if U:
                y.update({abs(v): int(v>0) for v in U})
                F = diminuer(F, U)
                continue
            T = [c for c in F if len(c) == 3]
            if not T:
                stats['2sat'] += 1
                x = binaire(F)
                if x is None:
                    break
                x.update(y)
                z = {i:x.get(i,0) for i in range(1,n+1)}
                assert all(any(z[abs(i)] == (i>0) for i in c) for c in C)
                return z, stats
            if phase and 2*len(T) <= phase.debut:
                phase = None
            if phase is None and len(T) > B:
                phase = commencer(T, B)
                stats['phases'] += 1
                stats['elargies'] += int(phase.elargir)
                nb2 = nb3 = marques = 0
            ajout = 0
            if phase is None:
                # Déjà à la dernière échelle. Au plus B décisions ternaires.
                mode = 'fin'
                i, _ = choix(T)
            else:
                M = phase.milieu
                assert nb2*phase.seuil <= len(M & y.keys())
                assert nb3*phase.debut <= 8*len(M)*marques
                assert marques <= 2*phase.seuil*len(M)
                stats['max_couts_phase'] = max(stats['max_couts_phase'], nb2+nb3)
                # Un lourd qui ne figure plus dans une ternaire peut rester libre.
                i = next((v for c in T for v in c if abs(v) in phase.lourds), 0)
                if i:
                    mode = 'lourd'
                else:
                    a, d = choix(c for c in F if len(c)==2 and M.issuperset(map(abs,c)))
                    if d >= phase.seuil:
                        i, mode = a, 'binaire'
                    else:
                        triples = [c for c in T if M.issuperset(map(abs,c))]
                        assert 4*len(triples) >= phase.debut
                        i, ajout = choix(triples)
                        assert ajout*8*len(M) >= phase.debut
                        mode = 'ternaire'
            stats[mode] += 1
            # Seules les arêtes créées sur le choix coûteux ternaire sont marquées.
            pile.append((diminuer(F, {-i}), {**y, abs(i):int(i<0)}, phase,
                         nb2+(mode=='binaire'), nb3+(mode=='ternaire'), marques+ajout))
            F = diminuer(F, {i})
            y[abs(i)] = int(i>0)
    return None, stats
