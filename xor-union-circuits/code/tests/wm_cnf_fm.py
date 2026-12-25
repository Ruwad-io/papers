"""build_cnf copied verbatim from tests/test_sidon_cnf_and_wiremaps.py (the 3-CNF F_m of Section 10.5)."""
from lib_wm import irreducible, gf_mul

def build_cnf(m, G, N):
    """Return (n, clauses, var_index_of_outputs, evaluator). Variables 0..m-1 are x."""
    poly = irreducible(m)
    gates = []          # (kind, out, a, b) kind in 'and','xor','copy','zero'
    nvar = [m]

    def new():
        nvar[0] += 1
        return nvar[0] - 1

    def xor_chain(vs):
        if not vs:
            g = new(); gates.append(('zero', g, None, None)); return g
        cur = vs[0]
        if len(vs) == 1:
            g = new(); gates.append(('copy', g, cur, None)); return g
        for v in vs[1:]:
            g = new(); gates.append(('xor', g, cur, v)); cur = g
        return cur
    # y = x^2 (linear): column i of the squaring matrix is the square of alpha^i
    sq = [gf_mul(1 << i, 1 << i, m, poly) for i in range(m)]
    y = [xor_chain([i for i in range(m) if sq[i] >> jbit & 1]) for jbit in range(m)]
    prod = {}
    for i in range(m):
        for jj in range(m):
            g = new(); gates.append(('and', g, i, y[jj])); prod[(i, jj)] = g
    c = [xor_chain([prod[(i, k - i)] for i in range(m) if 0 <= k - i < m]) for k in range(2 * m - 1)]
    # alpha^k = sum_l R[k][l] alpha^l
    red = [pow_alpha for pow_alpha in [None] * (2 * m - 1)]
    for k in range(2 * m - 1):
        p = 1
        for _ in range(k):
            p = gf_mul(p, 2, m, poly)
        red[k] = p
    z = [xor_chain([c[k] for k in range(2 * m - 1) if red[k] >> l & 1]) for l in range(m)]
    src = list(range(m)) + z     # the 2m bits (x, x^3): message bit i -> variable src[i]
    t = []
    for o in range(N):
        vs = [src[i] for i in range(2 * m) if G[i] >> o & 1]
        t.append(xor_chain(vs))
    n = nvar[0]
    clauses = []
    for kind, g, a, b in gates:
        if kind == 'and':
            clauses += [[-(g + 1), a + 1], [-(g + 1), b + 1], [g + 1, -(a + 1), -(b + 1)]]
        elif kind == 'xor':
            clauses += [[-(g + 1), a + 1, b + 1], [-(g + 1), -(a + 1), -(b + 1)],
                        [g + 1, -(a + 1), b + 1], [g + 1, a + 1, -(b + 1)]]
        elif kind == 'copy':
            clauses += [[-(g + 1), a + 1], [g + 1, -(a + 1)]]
        else:
            clauses += [[-(g + 1)]]

    def evaluate_gates(x):
        val = [(x >> i) & 1 for i in range(m)] + [0] * (n - m)
        for kind, g, a, b in gates:
            if kind == 'and':
                val[g] = val[a] & val[b]
            elif kind == 'xor':
                val[g] = val[a] ^ val[b]
            elif kind == 'copy':
                val[g] = val[a]
            else:
                val[g] = 0
        return val
    return n, clauses, t, evaluate_gates, gates, poly


