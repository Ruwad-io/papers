"""A large horseshoe in the homoclinic class of p, with a rigorous lower bound for its entropy.

Orbits of f are the sequences with x_{n+1} = 1 - a x_n^2 + b x_{n-1}, a = 1.4, b = 0.3, that is, x_n = T_n(x) with
T_n(x) = s_n ((1 + b x_{n-1} - x_{n+1})/a)^(1/2) and s_n the sign of x_n. A window is a word of m past signs, the present
sign and k future signs. The search (not rigorous, it need not be) gives a set W of windows, that is, a subshift of finite
type, intervals I_w and weights v_w. The function verify checks, with outward rounding:
(1) for every w in W and all its neighbours in W, T_n maps the product of the intervals into I_w, which does not contain 0;
(2) (v_{n+1} + b v_{n-1}) / (2 a min|x_n|) <= THETA v_n, with THETA = 0.998 and v > 0;
(3) the points (x_n, b x_{n-1}) are in int Q;
(4) W is strongly connected, contains the constant word +, and the spectral radius of its transition matrix is at least the
    printed value (Collatz-Wielandt inequality for an integer vector).
Usage: python3 big_horseshoe.py [m k]
"""
import sys
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

THETA = .998
A0, A1 = np.nextafter(1.4, 0), np.nextafter(1.4, 2)
B0, B1 = np.nextafter(.3, 0), np.nextafter(.3, 1)
QV = [(-1.33, .42), (1.32, .133), (1.245, -.14), (-1.06, -.5)]


def dn(t):
    return np.nextafter(t, -np.inf)


def up(t):
    return np.nextafter(t, np.inf)


class Windows:
    """A sorted set of windows (integers; bit 1 is the sign +, the last bit is the last future sign)."""

    def __init__(self, w, m, k):
        self.m, self.k, self.w = m, k, w
        self.link()

    def link(self):
        w, L = self.w, self.m + self.k + 1
        def find(t):
            i = np.minimum(np.searchsorted(w, t), len(w) - 1)
            return np.where(w[i] == t, i, len(w))                          # len(w) means absent
        s = (w << 1) & ((1 << L) - 1)
        self.nxt = np.stack([find(s), find(s | 1)])
        self.prv = np.stack([find(w >> 1), find((w >> 1) | (1 << (L - 1)))])
        self.plus = (w >> self.k) & 1 == 1

    def low(self, v, idx):
        return np.append(v, np.inf)[idx].min(0)

    def high(self, v, idx):
        return np.append(v, -np.inf)[idx].max(0)

    def matrix(self):
        n = len(self.w)
        c = self.nxt.ravel()
        ok = c < n
        return csr_matrix((np.ones(ok.sum(), np.int64), (np.tile(np.arange(n), 2)[ok], c[ok])), (n, n))


def radicand(W, lo, hi):
    pl, ph = W.low(lo, W.prv), W.high(hi, W.prv)
    nl, nh = W.low(lo, W.nxt), W.high(hi, W.nxt)
    bl = dn(np.where(pl >= 0, B0 * pl, B1 * pl))
    bh = up(np.where(ph >= 0, B1 * ph, B0 * ph))
    return dn(dn(1 + bl) - nh), up(up(1 + bh) - nl)


def tighten(W, lo, hi, tol=1e-11):
    for _ in range(500):
        r0, r1 = radicand(W, lo, hi)
        c0, c1 = np.sqrt(np.maximum(r0, 0) / 1.4), np.sqrt(np.maximum(r1, 0) / 1.4)
        l = np.maximum(np.where(W.plus, c0, -c1), lo)
        h = np.minimum(np.where(W.plus, c1, -c0), hi)
        d = max((l - lo).max(), (hi - h).max())
        lo, hi = l, h
        if d < tol:
            break
    return lo, hi


def restrict(W, keep, *arrays, connected=False):
    """Remove windows, then those without a neighbour on one side; optionally keep the component of the word +."""
    while True:
        w = W.w[keep]
        arrays = [v[keep] for v in arrays]
        W = Windows(w, W.m, W.k)
        n = len(w)
        keep = (W.nxt < n).any(0) & (W.prv < n).any(0)
        if keep.all():
            if not connected:
                break
            lab = connected_components(W.matrix(), connection='strong')[1]
            keep = lab == lab[-1]
            if keep.all():
                break
    return (W, *arrays)


def weights(W, mn):
    v = np.ones(len(W.w))
    for _ in range(4000):
        u = np.maximum(1, (W.high(v, W.nxt) + .3 * W.high(v, W.prv)) / (2.8 * np.maximum(mn, 1e-9) * (THETA - 1e-4)))
        c = np.abs(u / v - 1).max()
        v = u
        if c < 1e-9:
            return v, True
        if v.max() > 1e7:
            break
    return v, False


def search(m, k, log=False):
    W = Windows(np.arange(8), 1, 1)
    lo, hi = np.where(W.plus, 0., -1.33), np.where(W.plus, 1.33, 0.)
    while W.m < m or W.k < k:                                              # lengthen the windows, keep all possible ones
        lo, hi = tighten(W, lo, hi, 1e-5)
        r1 = radicand(W, lo, hi)[1]
        W, lo, hi = restrict(W, (r1 > 0) & (lo <= hi), lo, hi)
        if W.k < k:
            W, lo, hi = Windows(np.stack([2 * W.w, 2 * W.w + 1], 1).ravel(), W.m, W.k + 1), np.repeat(lo, 2), np.repeat(hi, 2)
        if W.m < m:
            t = 1 << (W.m + W.k + 1)
            W, lo, hi = Windows(np.concatenate([W.w, W.w + t]), W.m + 1, W.k), np.tile(lo, 2), np.tile(hi, 2)
    while True:
        lo, hi = tighten(W, lo, hi)
        r0 = radicand(W, lo, hi)[0]
        bad = r0 < 1e-4
        if log:                                                            # progress, not used in the proof
            print(len(W.w), bad.sum(), 'h', entropy(W), flush=True)
        if not bad.any():
            mn = np.minimum(np.abs(lo), np.abs(hi))
            v, ok = weights(W, mn)
            if ok:
                return W, lo, hi, v
            x = v > .3 * v.max()
            bad = x & (mn <= mn[x].min() * 1.02)
        W, lo, hi = restrict(W, ~bad, lo, hi, connected=True)


def entropy(W, n=300):
    M, z = W.matrix(), np.ones(len(W.w))
    for _ in range(n):
        z = M @ z + z
        z /= z.max()
    z = np.floor(z * 2 ** 40).astype(np.int64) + 1
    s = M @ z
    return np.log(np.min(s / z) * (1 - 1e-12))


def verify(W, lo, hi, v):
    lo, hi = lo - 1e-9 * v, hi + 1e-9 * v                                  # by (2), T contracts this enlargement
    r0, r1 = radicand(W, lo, hi)
    s0, s1 = dn(np.sqrt(np.maximum(dn(r0 / A1), 0))), up(np.sqrt(up(np.maximum(r1, 0) / A0)))
    c1 = (r0 > 0) & np.where(W.plus, (lo > 0) & (s0 >= lo) & (s1 <= hi), (hi < 0) & (-s1 >= lo) & (-s0 <= hi))
    mn = np.minimum(np.abs(lo), np.abs(hi))
    left = up(up(W.high(v, W.nxt) + up(B1 * W.high(v, W.prv))) / dn(dn(2 * A0) * mn))
    c2 = (left <= dn(THETA * v)) & (v >= 1)
    pl, ph = .3 * W.low(lo, W.prv), .3 * W.high(hi, W.prv)
    c3 = np.ones(len(lo), bool)
    for i in range(4):
        (p, q), (c, d) = QV[i], QV[(i + 1) % 4]
        for X in (lo, hi):
            for Y in (pl, ph):
                c3 &= (c - p) * (Y - q) - (d - q) * (X - p) < -1e-9
    c4 = connected_components(W.matrix(), connection='strong')[0] == 1 and W.w[-1] == (1 << (W.m + W.k + 1)) - 1
    print('m =', W.m, 'k =', W.k, ' windows:', len(lo), ' min|x| =', round(mn.min(), 4), ' max weight', round(v.max(), 1))
    print('checks:', c1.all(), c2.all(), c3.all(), bool(c4), ' entropy >=', entropy(W, 1500))


if __name__ == '__main__':
    a = [int(t) for t in sys.argv[1:3]] or [6, 18]
    verify(*search(*a, log=len(sys.argv) > 3))
