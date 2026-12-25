"""Check of Proposition prop:eleven (acceptance with k+2 heads, no tolerance head).
k = 1, d = 2, r = 2d = 4, T_1 = ceil((12 e 3^d)^2) + 1.
(a) P = z^2 - 4: the completeness text (z = 2) has o >= 0.6 N^{-3/2}.
(b) P = z^2 - 2 (no zero): hill climbing from near-solutions never finds a text with o > 0."""
import math, random
from fractions import Fraction
E_ = math.e
d, r = 2, 4
T1 = math.ceil((12 * E_ * 3 ** d) ** 2) + 1

def output(v, c2):
    T, z = v['T'], v['z']
    lifts, prods, prev = [], [], 1
    for h in range(2):                      # monomial z*z
        al, qp = v['al_z%d' % h], v['qp_z%d' % h]
        lifts.append((al, prev)); prods.append((al, qp)); prev = qp
    qz2 = prev; prev = 1; vs = []
    for h in range(r):                      # cap chain z^r
        al, qp = v['al_c%d' % h], v['qp_c%d' % h]
        lifts.append((al, prev)); prods.append((al, qp)); prev = qp; vs.append(qp)
    f0 = T - 1 - sum(q for (_, q) in lifts)
    W0 = T; W1 = z + sum(q for (_, q) in prods) + v['f1']
    ps = [T - 1, T - z] + [al - q for (al, q) in lifts] + [al - q for (al, q) in prods]
    if f0 < 0 or min(ps) < 0 or v['f1'] < 0 or v['g'] < 0: return None
    u = 1
    N = W0 + W1 + sum(ps) + v['g'] + u + 1
    D0 = N + (E_ - 1) * W0; D1 = N + (E_ - 1) * W1
    tau = (E_ - 1) * u * T / (N * D0)
    m = [1 / N - abs(qz2 - c2) / N, 1 / N - max(0, vs[-1] - W0) / N, 1 / N - max(0, T1 - W0) / N]
    pairs = [(T, 1, W0, D0), (T, z, W1, D1)] + [(al, q, W0, D0) for (al, q) in lifts] + [(al, q, W1, D1) for (al, q) in prods]
    for (al, q, W, D) in pairs:
        Y = al * W - q * N
        m.append(tau - (E_ - 1) * abs(Y) / (N * D))
    return min(m), N

def honest(T, z, c2):
    v = dict(T=T, z=z, g=0)
    prev = 1
    for h in range(2):
        v['al_z%d' % h] = prev * T; prev = prev * z; v['qp_z%d' % h] = prev
    prev = 1
    for h in range(r):
        v['al_c%d' % h] = prev * T; prev = prev * z; v['qp_c%d' % h] = prev
    v['f1'] = T * z - z - z - z * z - sum(z ** k for k in range(1, r + 1))
    o = output(v, c2); v['g'] = T * T - o[1]; return v

# (a)
T = T1 + 7; v = honest(T, 2, 4); o, N = output(v, 4)
print("(a) P=z^2-4, T=%d: N = T^2: %s, o*N^1.5 = %.4f (>= 0.6)" % (T, N == T * T, o * N ** 1.5))
assert N == T * T and o * N ** 1.5 >= 0.6
# (b)
rng = random.Random(3); best = -float('inf')
keys = ['T', 'z', 'f1', 'g'] + ['al_z%d' % h for h in range(2)] + ['qp_z%d' % h for h in range(2)] + ['al_c%d' % h for h in range(r)] + ['qp_c%d' % h for h in range(r)]
for trial in range(200):
    z = rng.randint(1, 4); T = T1 + rng.randint(0, 50000)
    v = honest(T, z, 2)
    v['qp_z1'] = 2                        # force the equation q''_{mu,2} = 2 (wrong product)
    def sc(w):
        o = output(w, 2)
        return -float('inf') if o is None else o[0] * o[1] ** 1.5
    cur = sc(v)
    for it in range(2000):
        w = dict(v); k = rng.choice(keys)
        w[k] = max(0, w[k] + rng.choice([-1, 1]) * rng.choice([1, 1, 2, 7, 50, 1000, 30000]))
        s = sc(w)
        if s >= cur: v, cur = w, s
    best = max(best, cur)
print("(b) P=z^2-2: largest N^1.5 * o found over 200 hill climbs = %.4f (must be <= 0)" % best)
assert best <= 0
print("ELEVEN CHECK PASSED")
