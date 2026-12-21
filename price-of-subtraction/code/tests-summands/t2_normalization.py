"""Test of Lemma 2.4 (max-normalization): random STCs -> normalized STC with the same + gates, same function, W <= 2(2s+1)(s+d+1). Also checks the arithmetic 2s + 2(2s+1)(s+D+1) <= 4(s+D+1)^2 used in Theorem 2.1(b)."""
import sys, random
from fractions import Fraction as Fr
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stc import STC


def random_stc(d, size, rng):
    C = STC(d)
    for e in range(d): C.var(e)
    C.zero()
    for _ in range(size):
        k = len(C.g); r = rng.random()
        if r < 0.35: C.add(rng.randrange(k), rng.randrange(k))
        elif r < 0.7: C.mx(rng.sample(range(k), rng.randint(2, min(5, k))))
        else: C.scal(Fr(rng.randint(1, 6), rng.randint(1, 6)), rng.randrange(k))
    return C


def normalize(C):
    """Return (C2, out2) and a map base-gate -> new gate. Non-base gates are represented as dict {base: (lmin, lmax)}."""
    rep = {}
    C2 = STC(C.dim); new = {}

    def base_of(g):  # representation of gate g as {t: set of lambdas}
        if g in rep: return rep[g]
        G = C.g[g]
        if G[0] in ('var', 'zero', 'add'): r = {g: {Fr(1)}}
        elif G[0] == 'scal':
            r = {t: {G[1] * l for l in ls} for t, ls in base_of(G[2]).items()}
        else:
            r = {}
            for c in G[1]:
                for t, ls in base_of(c).items(): r.setdefault(t, set()).update(ls)
        r = {t: {min(ls), max(ls)} for t, ls in r.items()}
        rep[g] = r; return r

    def build(g):  # new gate computing the same function as old gate g
        G = C.g[g]
        if G[0] in ('var', 'zero', 'add'):
            return build_base(g)
        terms = []
        for t, ls in base_of(g).items():
            bt = build_base(t)
            for l in ls: terms.append(bt if l == 1 else C2.scal(l, bt))
        return C2.mx(terms)

    def build_base(t):
        if t in new: return new[t]
        G = C.g[t]
        if G[0] == 'var': new[t] = C2.var(G[1])
        elif G[0] == 'zero': new[t] = C2.zero()
        else: new[t] = C2.add(build(G[1]), build(G[2]))
        return new[t]
    out = build(len(C.g) - 1)
    return C2, out


rng = random.Random(3); worst = 0
for trial in range(300):
    d = rng.randint(2, 5); C = random_stc(d, rng.randint(5, 40), rng)
    out = len(C.g) - 1
    C2, out2 = normalize(C)
    s, W = C.size_plus(out), C.wires_max(out)
    s2, W2 = C2.size_plus(out2), C2.wires_max(out2)
    assert s2 <= s, (s, s2)
    assert W2 <= 2 * (2 * s + 1) * (s + d + 1), (W2, s, d)
    for _ in range(20):
        w = [Fr(rng.randint(-20, 20), rng.randint(1, 4)) for _ in range(d)]
        val = C.evaluate(w)
        # evaluate C2 at out2
        vals = []
        for G in C2.g:
            if G[0] == 'var': vals.append(w[G[1]])
            elif G[0] == 'zero': vals.append(Fr(0))
            elif G[0] == 'max': vals.append(max(vals[c] for c in G[1]))
            elif G[0] == 'add': vals.append(vals[G[1]] + vals[G[2]])
            else: vals.append(G[1] * vals[G[2]])
        assert vals[out2] == val
    worst = max(worst, W2 / (2 * (2 * s + 1) * (s + d + 1)))
print('300 random STCs: function preserved, size_+ not increased, W bound holds; max W2/bound =', round(worst, 3))
for s in range(0, 3000):
    for D in (1, 9, 16, 100, 400):
        X = s + D + 1
        assert 2 * s + 2 * (2 * s + 1) * (s + D + 1) <= 4 * X * X
print('PASS arithmetic 2s+2(2s+1)(s+D+1) <= 4(s+D+1)^2 for s < 3000')
print('ALL PASS')
