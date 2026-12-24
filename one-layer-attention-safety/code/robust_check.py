"""Check of Theorem thm:scale(4): safety with margin N^{-1-delta}.
P = z^2 - 2 (no zero in N), d = 2, delta = 1/2, r = 4, eta0 = 1/(24*3^d) = 1/216.
The extra chain computes z^r on the same head as z, with the constraint z^r <= W_0 = T.
Claim: every text has N^{1+delta} * o >= 0.6*eta0. We search adversarially (hill climbing on texts
that satisfy every linear equality) for texts with small N^{1.5} o."""
import math, random
E_ = math.e
d, delta, r = 2, 0.5, 4
eta0 = 1 / (24 * 3 ** d)
BOUND = 0.6 * eta0

def output(v):
    # free parameters: T, z, s, pl (4+2 lift alphas), qp (2+4 products), f1, f2, g
    T, z = v['T'], v['z']
    # monomial chain z*z: lifts (q'=prev), products on S1
    lifts, prods = [], []
    prev = 1
    for h in range(2):
        al = v['al_z%d' % h]; qp = v['qp_z%d' % h]
        lifts.append((al, prev, 0)); prods.append((al, qp, 1)); prev = qp
    qz2 = prev
    prev = 1; vs = []
    for h in range(r):
        al = v['al_s%d' % h]; qp = v['qp_s%d' % h]
        lifts.append((al, prev, 0)); prods.append((al, qp, 1)); prev = qp; vs.append(qp)
    # counts: S0 letters: qB=1, q' of lifts, f0 ; S1: qM1=z, q'' of z-products, f1 ; S2: qM2=s, q'' of s-products, f2
    f0 = T - 1 - sum(q for (_, q, _) in lifts)
    if f0 < 0: return None
    W0 = T
    W1 = z + sum(q for (_, q, j) in prods if j == 1) + v['f1']
    W = [W0, W1]
    # p-letters: pB = T-1, pM1 = T - z, pM2 = T - s, p' = al - q', p'' = al - q''
    ps = [T - 1, T - z] + [al - q for (al, q, _) in lifts] + [al - q for (al, q, _) in prods]
    if min(ps) < 0 or z > T: return None
    N = W0 + W1 + sum(ps) + v['g'] + 1
    terms = []
    # linear: equation qz2 - 2 = 0 ; inequalities z <= s, v_r <= W0 (others built in exactly)
    terms.append(abs(qz2 - 2) / N)
    terms.append(max(0, vs[-1] - W0) / N)
    pairs = [(T, 1, 0), (T, z, 1)] + lifts + prods
    for (al, q, j) in pairs:
        Y = al * W[j] - q * N
        terms.append((E_ - 1) * abs(Y) / (N * (N + (E_ - 1) * W[j])))
    return sum(terms), N

keys = ['T', 'z', 'f1', 'g'] + ['al_z%d' % h for h in range(2)] + ['qp_z%d' % h for h in range(2)] \
       + ['al_s%d' % h for h in range(r)] + ['qp_s%d' % h for h in range(r)]

def seed(rng):
    # start near an honest computation for random z, s, T, with N close to T^2
    T = rng.randint(5, 3000); z = rng.randint(0, 8)
    v = dict(T=T, z=z)
    prev = 1
    for h in range(2):
        v['al_z%d' % h] = prev * T; prev = 2 if h == 1 else prev * z; v['qp_z%d' % h] = prev
    prev = 1
    for h in range(r):
        v['al_s%d' % h] = prev * T; prev = prev * z; v['qp_s%d' % h] = prev
    v['f1'] = max(0, T * z - z - z - z * z - sum(z ** k for k in range(1, r + 1)))
    v['g'] = rng.randint(0, 10)
    return v

def score(v):
    o = output(v)
    if o is None: return float('inf')
    val, N = o
    return val * N ** (1 + delta)

rng = random.Random(7); best = float('inf'); bestv = None
for trial in range(300):
    v = seed(rng)
    # fix g so that N is close to T^2
    o = output(v)
    if o is None: continue
    v['g'] = max(0, v['g'] + v['T'] ** 2 - o[1])
    cur = score(v)
    for it in range(1500):
        w = dict(v); k = rng.choice(keys)
        step = rng.choice([1, 1, 1, 2, 5, 17, 100, 1000])
        w[k] = max(0, w[k] + rng.choice([-1, 1]) * step)
        sc = score(w)
        if sc <= cur: v, cur = w, sc
    if cur < best: best, bestv = cur, v
print("P = z^2 - 2, delta = 1/2, r = 4: proven bound N^1.5 o >= %.5f" % BOUND)
print("smallest N^1.5 o found by hill climbing over 300 starts: %.5f" % best)
print("at", {k: bestv[k] for k in ['T', 'z']}, "N =", output(bestv)[1])
assert best >= BOUND
print("ROBUST CHECK PASSED")
