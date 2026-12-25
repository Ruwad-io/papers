"""Tests for Section 5:
 (1) Proposition 5.1 (one subtraction gate): a random circuit with max, +, positive scalars and one gate a - b equals
     F - c*b for an STC F (built by the induction of the proof) with size_+(F) <= size_+ + W and c >= 0;
 (2) Lemma 5.2 (Hertrich-Loho splitting, fan-in-2 version): every (max,+,-,scalar) circuit with s gates of fan-in <= 2
     equals g - h with STCs g, h, and the STC for g has 2 size_+ + W <= 8s. Exact rationals, random inputs."""
import random
from fractions import Fraction as Fr
rng = random.Random(2); npass = 0

def ev(circ, w):
    v = []
    for G in circ:
        k = G[0]
        if k == 'var': v.append(w[G[1]])
        elif k == 'zero': v.append(Fr(0))
        elif k == 'max': v.append(max(v[c] for c in G[1]))
        elif k == 'add': v.append(v[G[1]] + v[G[2]])
        elif k == 'sub': v.append(v[G[1]] - v[G[2]])
        elif k == 'scal': v.append(G[1] * v[G[2]])
    return v

def stats(circ, out):
    seen = set(); st = [out]
    while st:
        t = st.pop()
        if t in seen: continue
        seen.add(t); G = circ[t]
        if G[0] == 'max': st += G[1]
        elif G[0] in ('add', 'sub'): st += [G[1], G[2]]
        elif G[0] == 'scal': st.append(G[2])
    return sum(circ[t][0] == 'add' for t in seen), sum(len(circ[t][1]) for t in seen if circ[t][0] == 'max')

# (1)
for trial in range(200):
    d = rng.randint(2, 4); circ = [('var', i) for i in range(d)] + [('zero',)]
    size = rng.randint(4, 25); sub_at = rng.randint(2, size - 1)
    for step in range(size):
        k = len(circ)
        if step == sub_at: circ.append(('sub', rng.randrange(k), rng.randrange(k))); continue
        r = rng.random()
        if r < 0.35: circ.append(('add', rng.randrange(k), rng.randrange(k)))
        elif r < 0.7: circ.append(('max', rng.sample(range(k), rng.randint(2, min(4, k)))))
        else: circ.append(('scal', Fr(rng.randint(1, 5), rng.randint(1, 5)), rng.randrange(k)))
    out = len(circ) - 1
    sidx = next(i for i, G in enumerate(circ) if G[0] == 'sub'); bgate = circ[sidx][2]
    # build F: F-circuit is a copy of circ (gates not depending on the sub gate) plus new gates; rep[g] = (F gate, c)
    F = list(circ[:sidx]) ; rep = {i: (i, Fr(0)) for i in range(sidx)}
    rep[sidx] = (circ[sidx][1], Fr(1))
    for g in range(sidx + 1, len(circ)):
        G = circ[g]
        if G[0] in ('var', 'zero'): F.append(G); rep[g] = (len(F) - 1, Fr(0))
        elif G[0] == 'add':
            (f1, c1), (f2, c2) = rep[G[1]], rep[G[2]]; F.append(('add', f1, f2)); rep[g] = (len(F) - 1, c1 + c2)
        elif G[0] == 'scal':
            f, c = rep[G[2]]; F.append(('scal', G[1], f)); rep[g] = (len(F) - 1, G[1] * c)
        elif G[0] == 'max':
            cmax = max(rep[h][1] for h in G[1]); terms = []
            for h in G[1]:
                f, c = rep[h]
                if c == cmax: terms.append(f)
                else:
                    F.append(('scal', cmax - c, bgate)); F.append(('add', f, len(F) - 1)); terms.append(len(F) - 1)
            F.append(('max', terms)); rep[g] = (len(F) - 1, cmax)
        else: raise AssertionError
    fo, c = rep[out]
    assert all(G[0] != 'sub' for G in F) and c >= 0
    sp0, W0 = stats(circ, out); sp1, _ = stats(F, fo)
    assert sp1 <= sp0 + W0, (sp1, sp0, W0)
    for _ in range(20):
        w = [Fr(rng.randint(-30, 30), rng.randint(1, 4)) for _ in range(d)]
        v = ev(circ, w); vf = ev(F, w)
        assert v[out] == vf[fo] - c * v[bgate]
    npass += 1
print(f'PASS (1) {npass} random circuits with one subtraction gate: Psi = F - c*b, F subtraction-free, size_+(F) <= size_+ + W')

# (2)
cnt = 0
for trial in range(200):
    d = rng.randint(2, 4); circ = [('var', i) for i in range(d)]
    s = rng.randint(3, 30)
    for _ in range(s):
        k = len(circ); r = rng.random()
        if r < 0.25: circ.append(('add', rng.randrange(k), rng.randrange(k)))
        elif r < 0.5: circ.append(('sub', rng.randrange(k), rng.randrange(k)))
        elif r < 0.75: circ.append(('max', [rng.randrange(k), rng.randrange(k)]))
        else: circ.append(('scal', Fr(rng.choice([-1, 1]) * rng.randint(1, 5), rng.randint(1, 5)), rng.randrange(k)))
    # split: gate -> (g, h) in a new STC
    S = [('zero',)]; Z = 0; GH = {}
    for i, G in enumerate(circ):
        if G[0] == 'var': S.append(G); GH[i] = (len(S) - 1, Z)
        elif G[0] == 'add':
            (g1, h1), (g2, h2) = GH[G[1]], GH[G[2]]
            S.append(('add', g1, g2)); S.append(('add', h1, h2)); GH[i] = (len(S) - 2, len(S) - 1)
        elif G[0] == 'sub':
            (g1, h1), (g2, h2) = GH[G[1]], GH[G[2]]
            S.append(('add', g1, h2)); S.append(('add', h1, g2)); GH[i] = (len(S) - 2, len(S) - 1)
        elif G[0] == 'max':
            (g1, h1), (g2, h2) = GH[G[1][0]], GH[G[1][1]]
            S.append(('add', g1, h2)); S.append(('add', g2, h1)); S.append(('max', [len(S) - 2, len(S) - 1]))
            S.append(('add', h1, h2)); GH[i] = (len(S) - 2, len(S) - 1)
        else:
            lam = G[1]; g1, h1 = GH[G[2]]
            if lam > 0: S.append(('scal', lam, g1)); S.append(('scal', lam, h1))
            else: S.append(('scal', -lam, h1)); S.append(('scal', -lam, g1))
            GH[i] = (len(S) - 2, len(S) - 1)
    out = len(circ) - 1; go, ho = GH[out]
    sp, W = stats(S, go)
    assert 2 * sp + W <= 8 * s
    for _ in range(20):
        w = [Fr(rng.randint(-30, 30), rng.randint(1, 4)) for _ in range(d)]
        v = ev(circ, w); vs = ev(S, w)
        assert v[out] == vs[go] - vs[ho]
    cnt += 1
print(f'PASS (2) {cnt} random (max,+,-,scalar) circuits: f = g - h with STCs, 2 size_+(g) + W(g) <= 8 s')
print('ALL PASS')
