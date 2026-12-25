"""Vérification exacte (rationnels) d'un gabarit à arcs dépendant de mu.

Certificat : rayons exacts u_k (dyadiques, 2^-24), points de contrôle rationnels cA[k][j] (mu = mu1)
et cB[k][j] (mu = mu2), m(t, s) = (1-s) mA(t) + s mB(t). Vérifie, pour chaque secteur :
 (1) u_k x u_{k+1} > 0 et les rayons font un seul tour (angles strictement croissants) ;
 (2) continuité : cA[k][p] = cA[k+1][0], idem B ; tous les coefficients > 0 (m > 0) ;
 (3) G(t, s) < 0 sur [0,1]^2 (Bernstein bivarié + subdivision) ;
 (4) u_x(t) - X m(t, s) <= 0 aux bouts s = 0, 1 (1/m convexe en s), Bernstein + subdivision.
"""
from fractions import Fraction as Fr
from math import comb, atan2, pi


def P2_mul(a, b):
    r = [[Fr(0)] * (len(a[0]) + len(b[0]) - 1) for _ in range(len(a) + len(b) - 1)]
    for i, row in enumerate(a):
        for j, x in enumerate(row):
            if x == 0:
                continue
            for k, rowb in enumerate(b):
                for l, y in enumerate(rowb):
                    if y:
                        r[i + k][j + l] += x * y
    return r


def P2_add(*ps):
    nt = max(len(p) for p in ps)
    ns = max(len(p[0]) for p in ps)
    r = [[Fr(0)] * ns for _ in range(nt)]
    for p in ps:
        for i, row in enumerate(p):
            for j, x in enumerate(row):
                r[i][j] += x
    return r


def P2_scale(a, c):
    return [[x * c for x in row] for row in a]


def P2_dt(a):
    return [[x * i for x in a[i]] for i in range(1, len(a))] or [[Fr(0)] * len(a[0])]


def t_poly(coeffs):  # univariate in t, constant in s
    return [[c] for c in coeffs]


def lin_s(p0, p1):  # p0 + s (p1 - p0), p0,p1 univariate in t
    n = max(len(p0), len(p1))
    p0 = p0 + [Fr(0)] * (n - len(p0))
    p1 = p1 + [Fr(0)] * (n - len(p1))
    return [[p0[i], p1[i] - p0[i]] for i in range(n)]


def bern_to_mono(c):
    p = len(c) - 1
    r = [Fr(0)] * (p + 1)
    for j in range(p + 1):
        for k in range(j, p + 1):
            r[k] += c[j] * comb(p, j) * comb(p - j, k - j) * (-1) ** (k - j)
    return r


def mono_to_bern_1d(a, N):
    a = list(a) + [Fr(0)] * (N + 1 - len(a))
    return [sum(Fr(comb(i, j), comb(N, j)) * a[j] for j in range(i + 1)) for i in range(N + 1)]


def mono_to_bern_2d(P, Nt, Ns):
    rows = [mono_to_bern_1d([P[i][j] if i < len(P) and j < len(P[i]) else Fr(0) for i in range(Nt + 1)], Nt)
            for j in range(Ns + 1)]  # rows[j][i]
    B = [[rows[j][i] for j in range(Ns + 1)] for i in range(Nt + 1)]
    return [mono_to_bern_1d(B[i], Ns) for i in range(Nt + 1)]


def split1(b):
    L = [b[0]]
    R = [b[-1]]
    cur = list(b)
    while len(cur) > 1:
        cur = [(cur[i] + cur[i + 1]) / 2 for i in range(len(cur) - 1)]
        L.append(cur[0])
        R.append(cur[-1])
    return L, R[::-1]


def split_t(B):
    cols = list(zip(*B))  # cols[j] = coefficients in t for s-index j
    Ls, Rs = zip(*[split1(list(c)) for c in cols])
    return [list(r) for r in zip(*Ls)], [list(r) for r in zip(*Rs)]


def split_s(B):
    Ls, Rs = zip(*[split1(row) for row in B])
    return list(Ls), list(Rs)


def neg2(B, depth=0, maxd=14):
    mx = max(max(r) for r in B)
    if mx < 0:
        return True, depth
    corners = [B[0][0], B[0][-1], B[-1][0], B[-1][-1]]
    if max(corners) >= 0 or depth >= maxd:
        return False, depth
    if depth % 2 == 0:
        L, R = split_t(B)
    else:
        L, R = split_s(B)
    o1, d1 = neg2(L, depth + 1, maxd)
    if not o1:
        return False, d1
    o2, d2 = neg2(R, depth + 1, maxd)
    return o2, max(d1, d2)


def nonpos1(b, depth=0, maxd=20):
    if max(b) <= 0:
        return True, depth
    if b[0] > 0 or b[-1] > 0 or depth >= maxd:
        return False, depth
    L, R = split1(b)
    o1, d1 = nonpos1(L, depth + 1, maxd)
    if not o1:
        return False, d1
    o2, d2 = nonpos1(R, depth + 1, maxd)
    return o2, max(d1, d2)


def verify(Uex, cA, cB, mu1, mu2, X):
    K = len(Uex)
    p = len(cA[0]) - 1
    # (1) rayons
    angs = [atan2(float(u[1]), float(u[0])) % (2 * pi) for u in Uex]
    if any(angs[k + 1] <= angs[k] for k in range(K - 1)):
        return False, "rayons non ordonnés", 0
    for k in range(K):
        u0, u1 = Uex[k], Uex[(k + 1) % K]
        if not (u0[0] * u1[1] - u0[1] * u1[0] > 0):
            return False, f"rayons {k}", 0
    # (2)
    for k in range(K):
        if cA[k][p] != cA[(k + 1) % K][0] or cB[k][p] != cB[(k + 1) % K][0]:
            return False, f"continuité {k}", 0
        if min(cA[k]) <= 0 or min(cB[k]) <= 0:
            return False, f"m<=0 {k}", 0
    maxdepth = 0
    for k in range(K):
        u0, u1 = Uex[k], Uex[(k + 1) % K]
        dx, dy = u1[0] - u0[0], u1[1] - u0[1]
        ux = [u0[0], dx]
        uy = [u0[1], dy]

        def W_parts(mu):
            Wx = uy
            Wy0 = [-ux[0] + mu * uy[0], -ux[1] + mu * uy[1]]
            ux2 = [ux[0] * ux[0], 2 * ux[0] * ux[1], ux[1] * ux[1]]
            ux2uy = [Fr(0)] * 4
            for i, a in enumerate(ux2):
                for j, b in enumerate(uy):
                    ux2uy[i + j] += a * b
            Wy1 = [-mu * c for c in ux2uy]
            A0 = [Wx[i] * dy - Wy0[i] * dx for i in range(2)]
            A1 = [-c * dx for c in Wy1]
            uxWy0 = [ux[0] * Wy0[0], ux[0] * Wy0[1] + ux[1] * Wy0[0], ux[1] * Wy0[1]]
            uyWx = [uy[0] * Wx[0], uy[0] * Wx[1] + uy[1] * Wx[0], uy[1] * Wx[1]]
            B0 = [uxWy0[i] - uyWx[i] for i in range(3)]
            B1 = [Fr(0)] * 5
            for i, a in enumerate(ux):
                for j, b in enumerate(Wy1):
                    B1[i + j] += a * b
            return A0, A1, B0, B1

        Pa = W_parts(mu1)
        Pb = W_parts(mu2)
        A0, A1, B0, B1 = [lin_s(Pa[i], Pb[i]) for i in range(4)]
        m = lin_s(bern_to_mono(cA[k]), bern_to_mono(cB[k]))
        md = P2_dt(m)
        m2 = P2_mul(m, m)
        G = P2_add(P2_mul(P2_mul(m2, m), A0), P2_mul(P2_mul(m2, md), B0), P2_mul(m, A1), P2_mul(md, B1))
        Nt = len(G) - 1
        Ns = max(len(r) for r in G) - 1
        GB = mono_to_bern_2d(G, Nt, Ns)
        o, dd = neg2(GB)
        maxdepth = max(maxdepth, dd)
        if not o:
            return False, f"G secteur {k}", maxdepth
        for c in (cA[k], cB[k]):
            mm = bern_to_mono(c)
            h = [ux[0] - X * mm[0], ux[1] - X * mm[1]] + [-X * x for x in mm[2:]]
            hb = mono_to_bern_1d(h, max(len(h) - 1, p))
            o, dd = nonpos1(hb)
            if not o:
                return False, f"plafond secteur {k}", maxdepth
    return True, "ok", maxdepth
