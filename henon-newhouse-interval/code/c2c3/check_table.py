"""Second check of (C2), written differently from c2.rs: numpy, extrema at the corners, a tolerance 1e-10 instead
of directed rounding. It reads the table (cells, cones, curvature, stretch R) and computes again the margin, the
slope, the stretch, the sum of the inverses and the curvature.

USAGE.  check_table.py table.bin [narrow]     narrow: one cone is made narrower by 0.004 rad, and the check must
        refuse it.
"""

import sys, numpy as np

d = open(sys.argv[1], "rb").read()
k, _, nx, ny, x0, y0, n = np.frombuffer(d[:28], "<i4")
ta = np.frombuffer(d[28:36], "<f8")[0]
t = np.frombuffer(
    d[36:],
    np.dtype(
        [("ix", "<i4"), ("iy", "<i4"), ("z", "<i4"), ("lo", "<f8"), ("hi", "<f8"), ("kap", "<f8"), ("r", "<f8")]
    ),
)
h = 2.0 ** -int(k)
nx = int(nx)
ny = int(ny)
num = -np.ones(nx * ny, np.int64)
num[t["iy"].astype(np.int64) * nx + t["ix"]] = np.arange(n)
hz = np.where(t["z"] == 0)[0]
lo = t["lo"].copy()
hi = t["hi"].copy()
if len(sys.argv) > 2:
    q = hz[len(hz) // 3]
    hi[q] = np.tan(np.arctan(hi[q]) - 0.004)
    print("cone of the cell", q, "made narrower")
x = (t["ix"] + x0) * h
y = (t["iy"] + y0) * h
T = 1e-10


def f2(a, b):  # interval of 1-1.4 x^2 on [a,b]
    m = np.where((a <= 0) & (b >= 0), 0, np.minimum(abs(a), abs(b)))
    M = np.maximum(abs(a), abs(b))
    return 1 - 1.4 * M * M, 1 - 1.4 * m * m


# arrows of all cells
u0, u1 = f2(x, x + h)
u0 = u0 + y - T
u1 = u1 + y + h + T
v0 = 0.3 * x - T
v1 = 0.3 * (x + h) + T
i0 = np.maximum(np.floor(u0 / h).astype(int) - x0, 0)
i1 = np.minimum(np.floor(u1 / h).astype(int) - x0, nx - 1)
j0 = np.maximum(np.floor(v0 / h).astype(int) - y0, 0)
j1 = np.minimum(np.floor(v1 / h).astype(int) - y0, ny - 1)
A = []
B = []
for a in range(int((i1 - i0).max()) + 1):
    for b in range(int((j1 - j0).max()) + 1):
        ok = np.where((i0 + a <= i1) & (j0 + b <= j1))[0]
        w = num[(j0[ok] + b) * nx + i0[ok] + a]
        g = w >= 0
        A.append(ok[g])
        B.append(w[g])
A = np.concatenate(A)
B = np.concatenate(B)
print("cells", n, "arrows", len(A))
s = t["z"][A] == 0
A = A[s]
B = B[s]
zB = t["z"][B] == 1
# image of the cone: .3/(m-2.8x), monotone in m-2.8x
e = lo - 2.8 * (x + h)
E = hi - 2.8 * x
assert ((e * E)[hz] > 1e-6).all()
p = 0.3 / E
P = 0.3 / e
nb = ~zB
mg = np.minimum(np.arctan(p[A[nb]]) - np.arctan(lo[B[nb]]), np.arctan(hi[B[nb]]) - np.arctan(P[A[nb]]))
print(
    "least angular margin %.6f; largest slope at the arrival %.6f"
    % (mg.min(), max(abs(p[A[zB]]).max(), abs(P[A[zB]]).max()))
)
# stretch: 65 angles for each cone, corners in x; between two angles g varies by at most 4.1*(half step), because
# |DF|<=4.1
N = 65
gm = np.full(n, 9.0)
K = t["kap"]
a0 = np.arctan(lo)
a1 = np.arctan(hi)
for i in range(N):
    th = a0 + (a1 - a0) * i / (N - 1)
    co, si = np.cos(th), np.sin(th)
    for X in (x, x + h):
        gm = np.minimum(gm, np.sqrt((si - 2.8 * X * co) ** 2 + 0.09 * co * co))
gm = np.where(t["z"] == 0, gm - 4.1 * (a1 - a0) / (2 * (N - 1)), 1.0)
R = t["r"]
q = np.where(zB, 1, R[B])
print("R: violated inequalities", int((R[A] > gm[A] * q * (1 + 4e-3) + T).sum()), "; least R %.5f" % R[hz].min())
# by iteration, without the table: R, sum of the inverses, curvature
r = np.full(n, 1e9)
si = np.zeros(n)
kp = np.ones(n)
um = np.maximum(abs(lo), abs(hi))
ul = np.where(lo * hi < 0, 0, np.minimum(abs(lo), abs(hi)))
u3 = (1 + ul * ul) ** -1.5
for it in range(200):
    v = np.full(n, 1e9)
    np.minimum.at(v, A, np.where(zB, 1, r[B]))
    v = np.minimum(r, gm * v)
    w = np.zeros(n)
    np.maximum.at(w, A, np.where(zB, 0, si[B]))
    w = np.where(t["z"] == 0, (1 + w) / gm, 0)
    kk = (0.3 * kp + 0.84 * u3) / gm**3
    q = np.ones(n)
    np.maximum.at(q, B[nb], kk[A[nb]])
    d1 = max(abs(v[hz] - r[hz]).max(), abs(w - si).max(), abs(q - kp).max())
    r, si, kp = v, w, np.maximum(q, kp)
    if d1 < 1e-9:
        break
print(
    "computed again, %d rounds: stretch >= %.5f, sum of the inverses <= %.3f, curvature on the trip <= %.2f, at the arrival <= %.5f"
    % (it, r[hz].min(), si.max(), kp[hz].max(), kk[A[zB]].max())
)
