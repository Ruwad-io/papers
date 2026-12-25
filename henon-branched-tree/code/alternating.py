"""Lemma 4.3: orbits that alternate between C and B are determined by the signs of x at the B-times.

Input (proved in the paper): x in [0.28, 1.33] at the C-times and |x| <= 0.9 at the B-times.
For every word of 7 signs, the coordinates are enclosed by propagation of x_{n+1} = 1 - a x_n^2 + b x_{n-1}, with outward
rounding (nextafter). Then positive weights are found such that the contraction factor of the paper is less than 0.91.
"""
import itertools
import sys
from math import sqrt, nextafter, inf

A0, A1 = nextafter(1.4 - 1e-9, -inf), nextafter(1.4 + 1e-9, inf)     # all a with |a - 1.4| <= 1e-9
B0, B1 = nextafter(0.3, -inf), nextafter(0.3, inf)


def up(t):
    return nextafter(t, inf)


def dn(t):
    return nextafter(t, -inf)


def bmul(p):
    """b * [p0, p1]"""
    return dn(B0 * p[0] if p[0] >= 0 else B1 * p[0]), up(B1 * p[1] if p[1] >= 0 else B0 * p[1])


def sq(q):
    """[q0, q1]^2 for an interval of constant sign"""
    m0, m1 = abs(q[0]), abs(q[1])
    if m0 > m1:
        m0, m1 = m1, m0
    return max(dn(m0 * m0), 0.0), up(m1 * m1)


def tighten(I):
    I = list(I)
    for _ in range(40):
        ch = 0.0
        for k in range(1, len(I) - 1):
            p, q, r = I[k - 1], I[k], I[k + 1]
            bp = bmul(p)
            m = sq(q)
            l = max(r[0], dn(dn(1 - up(A1 * m[1])) + bp[0]))
            u = min(r[1], up(up(1 - dn(A0 * m[0])) + bp[1]))
            if l > u:
                return None
            ch = max(ch, l - r[0], r[1] - u)
            r = I[k + 1] = (l, u)
            t1 = up(up(1 + bp[1]) - r[0])
            if t1 < 0:
                return None
            t0 = max(dn(dn(1 + bp[0]) - r[1]), 0.0)
            t0 = max(dn(sqrt(max(dn(t0 / A1), 0.0))), 0.0)
            t1 = up(sqrt(up(t1 / A0)))
            if q[0] < 0 or q[1] <= 0:
                t0, t1 = -t1, -t0
            l, u = max(q[0], t0), min(q[1], t1)
            if l > u:
                return None
            ch = max(ch, l - q[0], q[1] - u)
            q = I[k] = (l, u)
            m = sq(q)
            l = dn(dn(dn(r[0] - 1) + dn(A0 * m[0])))
            u = up(up(up(r[1] - 1) + up(A1 * m[1])))
            l = max(p[0], dn(l / B1 if l >= 0 else l / B0))
            u = min(p[1], up(u / B0 if u >= 0 else u / B1))
            if l > u:
                return None
            I[k - 1] = (l, u)
        if ch < 1e-5:
            break
    return I


def shave(I, rounds=3, pieces=8):
    """Cut each interval in pieces, tighten, and take the hull of what remains."""
    for _ in range(rounds):
        old = I
        for k in range(len(I)):
            l, u = I[k]
            if u - l < 1e-3:
                continue
            cut = [l + (u - l) * j / pieces for j in range(pieces)] + [u]
            cut[0] = l
            out = None
            for j in range(pieces):
                J = list(I)
                J[k] = (cut[j], cut[j + 1])
                J = tighten(J)
                if J:
                    out = J if out is None else [(min(s[0], t[0]), max(s[1], t[1])) for s, t in zip(out, J)]
            if out is None:
                return None
            I = out
        if max((o[1] - o[0]) - (n[1] - n[0]) for o, n in zip(old, I)) < 1e-2:
            break
    return I


def run(L):
    ok = {}
    for w in itertools.product((1, -1), repeat=L):
        I = []
        for s in w:
            I += [(0.28, 1.33), (0.0, 0.9) if s > 0 else (-0.9, 0.0)]
        I = tighten(I + [(0.28, 1.33)])
        I = I and shave(I)
        if I:
            ok[w] = I
    h = L // 2
    W = list(ok)
    minB = {w: min(abs(z) for z in ok[w][2 * h + 1]) for w in W}
    minC = {w: ok[w][2 * h][0] for w in W}
    gB = {w: dn(dn(2 * A0) * minB[w]) for w in W}
    gC = {w: dn(dn(2 * A0) * minC[w]) for w in W}
    nxt = {w: [w[1:] + (s,) for s in (1, -1) if w[1:] + (s,) in ok] for w in W}
    prv = {w: [(s,) + w[:-1] for s in (1, -1) if (s,) + w[:-1] in ok] for w in W}
    vB = dict.fromkeys(W, 1.0)
    vC = dict.fromkeys(W, 1.0)

    def images():
        nB = {w: up(up(max((vC[t] for t in nxt[w]), default=0.0) + up(B1 * vC[w])) / gB[w]) for w in W}
        nC = {w: up(up(vB[w] + up(B1 * max((vB[t] for t in prv[w]), default=0.0))) / gC[w]) for w in W}
        return nB, nC

    for _ in range(300):                       # the weights are only a guess; the check is made afterwards
        nB, nC = images()
        t = max(max(nB.values()), max(nC.values()))
        vB = {w: nB[w] / t + 1e-3 + .5 * vB[w] for w in W}
        vC = {w: nC[w] / t + 1e-3 + .5 * vC[w] for w in W}
    nB, nC = images()
    theta = max(max(up(nB[w] / vB[w]) for w in W), max(up(nC[w] / vC[w]) for w in W))
    print('L', L, 'admissible words', len(ok), 'of', 2 ** L, ' min |x| at B-times', min(minB.values()),
          ' min x at C-times', min(minC.values()), ' contraction factor', theta)
    return min(minB.values()) > 0.14 and theta < 0.91


if __name__ == '__main__':
    print('Lemma 4.3 checked:', run(int(sys.argv[1]) if len(sys.argv) > 1 else 7))
