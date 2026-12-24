"""Theorem 1.5: certified lower bounds for the number of branch regions.

Let R be a component of D minus the arcs f^{-i}(V), 0 <= i <= n. All its points have the same itinerary of length n in the
regions A, B, C. The program covers Q by cells and encloses f^i(cell) for i < n with outward rounding. A cell is "sure" if
its itinerary is determined. For each itinerary it takes connected sets Y of sure cells; Y is contained in one region R.
If at least three components of the complement of Y contain a sure cell with another itinerary, then R has at least three
boundary arcs. Sets Y with different itineraries are in different regions.
The second count asks that three components contain a certified periodic point (periodic.py) in a sure cell with another
itinerary. Then the branch point is in the image of the attractor.
Usage: python3 branch_points.py [columns rows n]        (NumPy and SciPy)
"""
import sys
import numpy as np
from scipy import ndimage as nd
import stable_arc as sa
from periodic import cycles

A0, A1, B0, B1 = sa.A0, sa.A1, sa.B0, sa.B1
LO, HI = np.array(sa.lo), np.array(sa.hi)
QV = [(-1.33, .42), (1.32, .133), (1.245, -.14), (-1.06, -.5)]        # clockwise; the forms are negative inside


def up(t):
    return np.nextafter(t, np.inf)


def dn(t):
    return np.nextafter(t, -np.inf)


def bmul(l, u):
    return dn(np.where(l >= 0, B0 * l, B1 * l)), up(np.where(u >= 0, B1 * u, B0 * u))


def square(l, u):
    a, b = np.abs(l), np.abs(u)
    m = np.where((l <= 0) & (u >= 0), 0.0, np.minimum(a, b))
    M = np.maximum(a, b)
    return dn(m * m).clip(0), up(M * M)


def S_of(l, u):
    """S is increasing, so the two end cells of the table give an enclosure."""
    i = np.clip(((l - sa.YMIN) / sa.H).astype(int) - 1, 0, sa.N - 1)
    j = np.clip(((u - sa.YMIN) / sa.H).astype(int) + 1, 0, sa.N - 1)
    return LO[i], HI[j]


def forms(X, Y):
    for i in range(4):
        (a, b), (c, d) = QV[i], QV[(i + 1) % 4]
        yield (c - a) * (Y - b) - (d - b) * (X - a)


def run(W, H, n):
    x, y = np.linspace(-1.34, 1.34, W + 1), np.linspace(-.51, .43, H + 1)
    X0, Y0 = np.meshgrid(x[:-1], y[:-1])
    X1, Y1 = np.meshgrid(x[1:], y[1:])
    corner = np.logical_and.reduce([v < -1e-9 for v in forms(*np.meshgrid(x, y))])
    c00, c01, c10, c11 = corner[:-1, :-1], corner[:-1, 1:], corner[1:, :-1], corner[1:, 1:]
    full = c00 & c01 & c10 & c11                                       # cell inside int Q
    meets = np.ones(X0.shape, bool)                                    # false only if the cell is outside Q
    for vals in zip(*(forms(X, Y) for X in (X0, X1) for Y in (Y0, Y1))):
        meets &= np.minimum.reduce(vals) < 1e-9
    xl, xu, yl, yu = X0, X1, Y0, Y1
    code, sure = np.zeros(X0.shape, np.int32), meets.copy()
    for _ in range(n):
        ql, qu = square(xl, xu)
        bl, bu = bmul(xl, xu)
        s0, s1 = S_of(np.clip(bl, -.4005, .4305), np.clip(bu, -.4005, .4305))   # points of Q have |bx| <= 0.399
        Pl, Pu = dn(dn(dn(A0 * ql) - 1) + s0), up(up(up(A1 * qu) - 1) + s1)
        inB, below = yl > Pu, yu < Pl
        s = np.where(inB, 1, np.where(below & (xu < 0), 0, np.where(below & (xl > 0), 2, -1)))
        sure &= s >= 0
        code = code * 3 + np.maximum(s, 0)
        xl, xu, yl, yu = dn(dn(1 - up(A1 * qu)) + yl), up(up(1 - dn(A0 * ql)) + yu), bl, bu
    pts = cycles()
    col, row = (np.floor((pts[:, i] - g[0]) / (g[1] - g[0])).astype(int) for i, g in ((0, x), (1, y)))
    ok = np.ones(len(pts), bool)                                       # the ball of radius 1e-9 is inside the cell
    for t, g, j in ((pts[:, 0], x, col), (pts[:, 1], y, row)):
        ok &= (t - g[j] > 1e-8) & (g[j + 1] - t > 1e-8)
    per = np.zeros(X0.shape, bool)
    per[row[ok], col[ok]] = True
    per &= sure & full
    found, core = {}, {}
    for v in np.unique(code[sure & full]):
        same = sure & (code == v)
        lab, m = nd.label(same & full)
        size = np.bincount(lab.ravel())
        for r in range(1, m + 1):
            if size[r] < 2e-5 * W * H:
                continue
            Y = lab == r
            # add boundary cells that share with Y an edge having a corner inside int Q
            add = np.zeros_like(Y)
            add[1:] |= Y[:-1] & (c00 | c01)[1:]
            add[:-1] |= Y[1:] & (c10 | c11)[:-1]
            add[:, 1:] |= Y[:, :-1] & (c00 | c10)[:, 1:]
            add[:, :-1] |= Y[:, 1:] & (c01 | c11)[:, :-1]
            Y |= add & same & ~full
            comp, _ = nd.label(meets & ~Y, structure=np.ones((3, 3)))
            k = len(np.unique(comp[sure & full & (code != v)]))
            if k >= 3:
                word, t = '', int(v)
                for _ in range(n):
                    word, t = 'ABC'[t % 3] + word, t // 3
                found[word] = max(k, found.get(word, 0))
                c = len(np.unique(comp[per & (code != v)]))
                if c >= 3:
                    core[word] = max(c, core.get(word, 0))
    print('n =', n, ' grid', W, 'x', H, ' branch regions with different itineraries:', len(found), found)
    print('three components meet the attractor:', len(core), core)
    return len(found), len(core)


if __name__ == '__main__':
    W, H, n = map(int, sys.argv[1:4] or (2500, 1250, 7))
    k, c = run(W, H, n)
    print('at least', k, 'branch points, at least', c, 'of them in the image of the attractor')
