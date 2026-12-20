#!/usr/bin/env python3
"""Exact re-check of the cone certificates of article N (Theorem 4.1 and Proposition 5.4).

Everything is done in rational arithmetic (fractions.Fraction) and sympy; no floating point
enters a decision. Usage:  python3 check_certificates.py [certificates_dir]

For each certificate:
  1. run the best-response dynamics (BRD) in payoff space exactly, event by event, from each cone
     generator, for one tour; at every step check that the next event is unique, happens after a
     strictly positive time, and is the deviation prescribed by the cycle (these are the
     "one-tour" linear inequalities of Theorem 3.2 evaluated at the generators);
  2. check that the return point lies in the section and equals sum_k alpha_kl g_k with the
     certificate's matrix alpha, all of whose entries are > 0;
  3. check the characteristic polynomial (of M_c on the full payoff space for the 3x3 game, of
     alpha for the triangle game).
"""
import json, sys
from fractions import Fraction as F
from pathlib import Path
import sympy as sp

CERT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent / "certificates"
lam = sp.symbols("lam")


def solve_basis(G, v):
    """Coordinates of v in the basis given by the columns G (exact)."""
    M = sp.Matrix([[sp.Rational(x) for x in col] for col in G]).T
    return list(M.LUsolve(sp.Matrix([sp.Rational(x) for x in v])))


# ---------------------------------------------------------------- Theorem 4.1: the 3x3 game G0
def check_7cycle():
    c = json.load(open(CERT / "alternance_certificat_7cycle.json"))
    A, B = c["A"], c["B"]
    cyc = [tuple(p) for p in c["cycle"]]          # 0-based profiles, starting at (1,2) in 1-based terms
    gens = [[F(s) for s in g] for g in c["generateurs_quotient"]]
    alpha_cert = [[F(s) for s in row] for row in c["Alpha"]]

    def one_tour(q):
        w1 = [F(0), q[0], q[1]]; w2 = [F(0), q[2], q[3]]
        assert w2[1] == w2[2], "generator not on the section w2_2 = w2_3"
        i, j = cyc[0]
        min_margin = None
        for step in range(len(cyc)):
            nxt = cyc[(step + 1) % len(cyc)]
            r1 = [F(A[s][j]) for s in range(3)]; r2 = [F(B[i][s]) for s in range(3)]
            # the current strategies must be (weak) argmaxes, strict for the player not about to move
            ev = []
            for s in range(3):
                if s != i and r1[s] > r1[i]:
                    ev.append(((w1[i] - w1[s]) / (r1[s] - r1[i]), (nxt[0] == s and nxt[1] == j), ("p1", s)))
                if s != j and r2[s] > r2[j]:
                    ev.append(((w2[j] - w2[s]) / (r2[s] - r2[j]), (nxt[0] == i and nxt[1] == s), ("p2", s)))
            ev.sort(key=lambda e: e[0])
            t, ok, who = ev[0]
            assert ok, f"step {step}: first event {who} is not the cycle's deviation"
            assert t > 0, f"step {step}: non-positive dwell time"
            if len(ev) > 1:
                assert ev[1][0] > t, f"step {step}: tie between events"
                m = ev[1][0] - t
                min_margin = m if min_margin is None else min(min_margin, m)
            w1 = [w1[q_] + t * r1[q_] for q_ in range(3)]; w2 = [w2[q_] + t * r2[q_] for q_ in range(3)]
            i, j = nxt
        assert (i, j) == cyc[0]
        qn = [w1[1] - w1[0], w1[2] - w1[0], w2[1] - w2[0], w2[2] - w2[0]]
        assert qn[2] == qn[3], "return point not on the section"
        return qn, min_margin

    G3 = [[g[0], g[1], g[2]] for g in gens]       # coordinates on the section (q3 = q4)
    alpha = []
    for g in gens:
        qn, mm = one_tour(g)
        alpha.append(solve_basis(G3, [qn[0], qn[1], qn[2]]))
        print(f"  generator ok, smallest gap between first and second event: {float(mm):.4f}")
    alpha = sp.Matrix(alpha).T                     # column l = image of generator l
    assert alpha == sp.Matrix([[sp.Rational(x) for x in row] for row in alpha_cert]), "alpha differs from certificate"
    assert all(a > 0 for a in alpha), "alpha not positive"
    print(f"  alpha matches the certificate, min entry {float(min(alpha)):.4f}")
    # full Poincare matrix M_c on R^6 from the arc matrices M_a = I + u(p) c_a^T
    Mc = sp.eye(6)
    for step in range(len(cyc)):
        (i, j), (i2, j2) = cyc[step], cyc[(step + 1) % len(cyc)]
        u = sp.Matrix([A[s][j] for s in range(3)] + [B[i][s] for s in range(3)])
        cvec = sp.zeros(6, 1)
        if i2 != i:   # player 1 moves i -> i2
            cvec[i], cvec[i2] = 1, -1; cvec /= (u[i2] - u[i])
        else:         # player 2 moves j -> j2
            cvec[3 + j], cvec[3 + j2] = 1, -1; cvec /= (u[3 + j2] - u[3 + j])
        Mc = (sp.eye(6) + u * cvec.T) * Mc
    cp = sp.factor(Mc.charpoly(lam).as_expr())
    target = lam * (lam - 1) ** 2 * (4 * lam ** 3 - 85 * lam ** 2 - 22 * lam - 4) / 4
    assert sp.expand(cp - target) == 0, f"charpoly {cp}"
    print(f"  charpoly of M_c: {cp}")
    print(f"  charpoly of alpha: {sp.factor(alpha.charpoly(lam).as_expr())}")
    roots = sp.Poly(4 * lam ** 3 - 85 * lam ** 2 - 22 * lam - 4, lam).nroots(n=15)
    print(f"  roots of the cubic: {roots}")


# ---------------------------------------------------------------- Proposition 5.4: triangle game
def check_triangle():
    c = json.load(open(CERT / "zzc_certificats_zzc.json"))
    e = (F(1, 10), F(1, 20), F(-1, 20))
    verts = [(0, 0, 0), (0, 1, 0), (0, 1, 1), (1, 1, 1), (1, 1, 0), (1, 0, 0)]
    for key, k in [("A k=1/4", F(1, 4)), ("A", F(1, 2)), ("A k=3/4", F(3, 4))]:
        cert = c[key]
        gens = [[F(s) for s in g] for g in cert["generateurs"]]

        def rates(s):
            s1, s2, s3 = s
            return (4 * s2 - 2 + 4 * s3 - 2 + e[0],
                    2 - 4 * s1 + k * (4 * s3 - 2) + e[1],
                    2 - 4 * s1 + k * (4 * s2 - 2) + e[2])

        def one_tour(d):
            d = list(d); s = verts[0]
            assert d[0] == 0
            for step in range(6):
                nxt = verts[(step + 1) % 6]
                r = rates(s)
                ev = []
                for p in range(3):
                    if (s[p] == 0 and r[p] > 0) or (s[p] == 1 and r[p] < 0):
                        ev.append((-d[p] / r[p], p))
                ev = [x for x in ev if not (x[0] == 0 and step == 0 and x[1] == 0)]
                ev.sort()
                t, p = ev[0]
                assert t > 0 and (len(ev) == 1 or ev[1][0] > t), f"{key} step {step}: tie or non-positive time"
                assert tuple(1 - s[q] if q == p else s[q] for q in range(3)) == nxt, f"{key} step {step}: wrong player {p+1}"
                d = [d[q] + t * r[q] for q in range(3)]
                s = nxt
            assert d[0] == 0
            return d

        G2 = [[g[1], g[2]] for g in gens]
        alpha = sp.Matrix([solve_basis(G2, one_tour(g)[1:]) for g in gens]).T
        assert alpha == sp.Matrix([[sp.Rational(x) for x in row] for row in cert["Alpha"]]), f"{key}: alpha differs"
        assert all(a > 0 for a in alpha)
        cp = sp.factor(alpha.charpoly(lam).as_expr())
        big = max(sp.Poly(alpha.charpoly(lam).as_expr(), lam).nroots())
        print(f"  k={k}: alpha matches, min entry {float(min(alpha)):.4f}, charpoly {cp}, expansion {float(big):.6f}")


if __name__ == "__main__":
    print("Theorem 4.1 (3x3 game, non-alternating 7-cycle):")
    check_7cycle()
    print("Proposition 5.4 (triangle game, generic 6-cycle):")
    check_triangle()
    print("ALL CHECKS PASSED")
