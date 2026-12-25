"""Small library: linear choice chains over F_2 (vectors as Python ints, bit i = coord i).
A linear map of F_2^w is a list of w column ints (image of e_i)."""
import itertools, random

def apply(M, z):
    r = 0; i = 0
    while z:
        if z & 1: r ^= M[i]
        z >>= 1; i += 1
    return r

def compose(M, L):  # M after L
    return [apply(M, c) for c in L]

def add(M, L): return [a ^ b for a, b in zip(M, L)]

def rank(cols):
    basis = []  # gaussian elimination on ints
    for v in cols:
        for b in basis:
            v = min(v, v ^ b)
        if v: basis.append(v)
    return len(basis)

def run_chain(v0, steps, lam):
    """steps: list of (A,B). Returns dict seed(tuple)->output, computed by enumeration."""
    out = {}
    D = len(steps)
    for c in itertools.product((0, 1), repeat=D):
        z = v0
        for cj, (A, B) in zip(c, steps):
            z = apply(B if cj else A, z)
        out[c] = apply(lam, z)
    return out

def is_sidon(T):
    T = list(T); seen = set()
    for i in range(len(T)):
        for j in range(i + 1, len(T)):
            s = T[i] ^ T[j]
            if s in seen: return False
            seen.add(s)
    return True

def diff_rank_bound(steps):
    return sum(2 ** rank(add(A, B)) - 1 for A, B in steps)

def removal_graph_check(v0, steps, lam):
    """Checks the lemma: for every nonzero seed c with last one at b, t(c)+t(c-e_b) lies in
    Delta_b = lam A_D...A_{b+1} im(A_b+B_b). Returns (ok, T, set of nonzero differences used)."""
    out = run_chain(v0, steps, lam)
    D = len(steps)
    # Delta_b spaces as sets
    deltas = []
    for b in range(D):
        A, B = steps[b]
        P = lam
        for j in range(D - 1, b, -1):
            P = compose(P, steps[j][0])
        cols = [apply(P, c) for c in add(A, B)]
        span = {0}
        for v in cols:
            span |= {x ^ v for x in span}
        deltas.append(span)
    used = set(); ok = True
    for c, t in out.items():
        if not any(c): continue
        b = max(i for i in range(D) if c[i])
        c2 = list(c); c2[b] = 0
        d = t ^ out[tuple(c2)]
        if d not in deltas[b]: ok = False
        if d: used.add((min(t, out[tuple(c2)]), max(t, out[tuple(c2)])))
    return ok, set(out.values()), used

def rand_mat(w, rng): return [rng.getrandbits(w) for _ in range(w)]
def rank_r_mat(w, r, rng):
    """random w x w matrix of rank <= r: sum of r outer products u v^T (columns: col_i = sum v_i u)."""
    us = [rng.getrandbits(w) for _ in range(r)]; vs = [rng.getrandbits(w) for _ in range(r)]
    return [ (lambda i: __import__('functools').reduce(lambda a, k: a ^ (us[k] if (vs[k] >> i) & 1 else 0), range(r), 0))(i) for i in range(w)]
