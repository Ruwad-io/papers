#!/usr/bin/env python3
"""Check of the guess-and-check reduction of note.tex, Theorem 2.2 (short witnesses).

A deterministic branching procedure B (unit propagation; leaf when bottom or when no residual
clause of width 3 is left, the leaf residual being a 2-CNF decided in polynomial time;
branching literal chosen by a fixed deterministic rule; ordinary child lambda=1, costly child
lambda=0) defines a UP-tree T_Phi.  A word = increasing list of branching indices at which
the walk takes the costly child.  Sat_L(w): the walk ends at a satisfying leaf;
Long_L(w): the walk reaches its L-th costly branching (|w| = L).  The doubling algorithm
  for L = 1,2,4,...: if exists w, |w|<=L, Sat(w): SAT; elif no w with |w| = L+1, Long(w): UNSAT
is compared with brute force, the existential questions being answered by enumeration of
words (stand-in for a Circuit-SAT algorithm).  Checked: correct verdict, stop at L < 2max(1,c(T)),
c(T) = max number of costly children on a root-leaf path (computed by full exploration).
Standalone: python3 -I test_witness.py
"""
import itertools, random

def points(p, k):
    P = list(itertools.product(range(p), repeat=k))
    if p == 2:
        P = [x for x in P if any(x)]
    return P

def lines(p, k):
    P = points(p, k); S = set()
    for i, x in enumerate(P):
        for y in P[i + 1:]:
            z = tuple((-(a + b)) % p for a, b in zip(x, y))
            if z != x and z != y and (p != 2 or any(z)):
                S.add(frozenset((x, y, z)))
    idx = {x: i for i, x in enumerate(P)}
    return len(P), [sorted(idx[x] for x in l) for l in S]

def random_instance(N, L, rng):
    return [[(v + 1) * (1 if rng.random() < 0.5 else -1) for v in l] for l in L]

def up(cnf, assign):
    assign = dict(assign); changed = True
    while changed:
        changed = False
        for C in cnf:
            free = []; sat = False
            for l in C:
                v = abs(l)
                if v in assign:
                    if assign[v] == (l > 0): sat = True; break
                else: free.append(l)
            if sat: continue
            if not free: return None
            if len(free) == 1:
                assign[abs(free[0])] = free[0] > 0; changed = True
    return assign

def residual(cnf, assign):
    R = []
    for C in cnf:
        if any(abs(l) in assign and assign[abs(l)] == (l > 0) for l in C): continue
        R.append([l for l in C if abs(l) not in assign])
    return R

def two_sat(R):
    """polynomial 2-SAT (Even-Itai-Shamir): set a free variable, unit-propagate; on conflict
    take the other value; a 2-CNF whose propagation does not conflict can be committed."""
    a = {}
    while True:
        Rr = residual(R, a)
        if any(len(C) == 0 for C in Rr): return False
        if not Rr: return True
        v = abs(Rr[0][0])
        for val in (True, False):
            b = up(R, {**a, v: val})
            if b is not None:
                a = b; break
        else:
            return False

def node(cnf, rho):
    """returns ('leaf', satisfiable?) or ('branch', literal, rho')"""
    r = up(cnf, rho)
    if r is None: return ('leaf', False, None)
    R = residual(cnf, r)
    if all(len(C) <= 2 for C in R): return ('leaf', two_sat(R), None)
    twos = sorted(C for C in R if len(C) == 2)
    if twos: lam = twos[0][0]
    else: lam = sorted(C for C in R if len(C) == 3)[0][0]
    return ('branch', lam, r)

def child(r, lam, costly):
    c = dict(r); c[abs(lam)] = (lam > 0) != costly   # ordinary: lam true; costly: lam false
    return c

def full_tree(cnf):
    """(satisfiable?, c(T)) by full exploration"""
    def rec(rho):
        t = node(cnf, rho)
        if t[0] == 'leaf': return t[1], 0
        _, lam, r = t
        s1, c1 = rec(child(r, lam, False)); s0, c0 = rec(child(r, lam, True))
        return s1 or s0, max(c1, c0 + 1)
    return rec({})

def walk(cnf, word, mode, Ltarget=None):
    """mode 'sat': True iff the walk is valid and ends at a satisfying leaf.
       mode 'long': True iff the walk reaches its Ltarget-th costly branching."""
    W = set(word); rho = {}; j = 0; ncost = 0
    while True:
        t = node(cnf, rho)
        if t[0] == 'leaf':
            if mode == 'sat': return t[1] and all(i <= j for i in W)
            return False
        _, lam, r = t
        j += 1
        costly = j in W
        if costly:
            ncost += 1
            if mode == 'long' and ncost == Ltarget and max(W) == j: return True
        rho = child(r, lam, costly)

def exists(cnf, nbr, L, mode):
    if mode == 'sat':
        for m in range(L + 1):
            for w in itertools.combinations(range(1, nbr + 1), m):
                if walk(cnf, w, 'sat'): return True
        return False
    for w in itertools.combinations(range(1, nbr + 1), L):
        if walk(cnf, w, 'long', L): return True
    return False

def doubling(cnf, N):
    L = 1
    while True:
        if exists(cnf, N, L, 'sat'): return True, L
        if not exists(cnf, N, L + 1, 'long'): return False, L
        L *= 2

def main():
    rng = random.Random(7)
    for (p, k, trials) in [(3, 2, 40), (2, 4, 40)]:
        N, L = lines(p, k)
        nsat = nunsat = 0
        for t in range(trials):
            cnf = random_instance(N, L, rng)
            if t % 3 == 0:  # bias towards unsatisfiable instances: add a forcing pattern
                cnf = [[-abs(l) if i == 0 else abs(l) for i, l in enumerate(C)] for C in cnf] if rng.random() < .5 else cnf
            sat, cT = full_tree(cnf)
            verdict, Lstop = doubling(cnf, N)
            assert verdict == sat, (p, k, t)
            assert Lstop < 2 * max(1, cT) + 1, (Lstop, cT)
            nsat += sat; nunsat += (not sat)
        print(flush=True, *[f"p={p} k={k} N={N}: {trials} instances ({nsat} sat, {nunsat} unsat): doubling verdict = brute force, stop L < 2max(1,c(T))+1  OK"])
    # unsatisfiable instances on PG(3,2): the gadget of main.tex Table 1 (unique model 0)
    # with the clause of one line replaced by a clause excluding 0 (all-positive), keeping
    # those that are unsatisfiable by brute force over 2^15 assignments
    GP = [2, 4, 5, 4, 5, 1, 3, 5, 4, 2, 4, 6, 4, 7, 1, 7, 6, 7, 2, 7,
          1, 2, 5, 5, 2, 3, 6, 1, 3, 3, 4, 2, 4, 4, 4]
    Lg = [(x, y, x ^ y) for x in range(1, 16) for y in range(x + 1, 16) if (x ^ y) > y]
    gam = [[v * (1 if not ((pt >> b) & 1) else -1) for b, v in enumerate(l)] for l, pt in zip(Lg, GP)]
    def brute(cnf):
        for a in range(1 << 15):
            if all(any(((a >> (abs(l) - 1)) & 1) == (l > 0) for l in C) for C in cnf): return True
        return False
    assert brute(gam)
    nun = 0
    for i in range(len(gam)):
        cnf = [list(C) for C in gam]; cnf[i] = [abs(l) for l in cnf[i]]
        if brute(cnf): continue
        sat, cT = full_tree(cnf)
        verdict, Lstop = doubling(cnf, 15)
        assert (not sat) and (not verdict) and Lstop < 2 * max(1, cT) + 1
        nun += 1
    print(f"p=2 k=4 N=15: {nun} unsatisfiable instances (gadget with one clause made all-positive): doubling says UNSAT, stop L < 2max(1,c(T))+1  OK", flush=True)
    print("ALL WITNESS CHECKS PASSED")

if __name__ == "__main__":
    main()
