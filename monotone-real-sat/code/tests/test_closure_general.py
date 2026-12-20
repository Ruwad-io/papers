"""Exact run of the ordered-closure procedure (Lemma lem:invariant) on small random monotone
real circuits, checking the statements used by the strengthened Theorem thm:closure:

 (a) invariant (eq:inv) for every wire, every active positive, every non-exceptional y;
 (b) exceptional mass added at a gate <= eps * sum_{D inserted} 2^{-|D|}  (refined eta), and
     each single E_D has mass < eps * 2^{-|D|};
 (c) the chosen certificates of one size at one gate contain no (1/2,eps)-robust sunflower
     with at least two members (all subfamilies are tried);
 (d) removed mass at a gate <= sum_{m>s} n_m pi_m  (n_m = number of distinct certificates);
 (e) final dichotomy at EVERY threshold tau, with no assumption kappa <= 1:
        either some active x with g(x)>=tau has an empty certificate and
               Pr[g(Y)>=tau] >= 1 - Pr[Exc],
        or     mu(Z) <= kappa_emp * (Pr[g(Y)>=tau] + Pr[Exc]),
     where kappa_emp = sum_m 2^m n_m pi_m uses the empirical numbers n_m of distinct
     certificates of the output gate; and Pr[g(X)>=tau] <= mu(Z) + removed mass.
     Consequently Pr[g(X)>=tau] <= max(1,kappa_emp)(Pr[g(Y)>=tau]+Pr[Exc]) + removed.
The constant B of the sunflower lemma is not used: the test checks the combinatorial steps of
the proof with the true counts in place of beta_m.
"""
import itertools, random, sys
from fractions import Fraction as Fr

def subsets_upto(N, k):
    out = []
    for j in range(k + 1):
        for c in itertools.combinations(range(N), j):
            m = 0
            for i in c:
                m |= 1 << i
            out.append(m)
    return out

def popcount(x):
    return bin(x).count("1")

def random_gate(rng, k):
    kind = rng.choice(["sum", "max", "min", "thr", "mix", "step", "prod"])
    w = [rng.choice([0, 1, 1, 2, 3]) for _ in range(k)]
    t = rng.choice([1, 2, 3, 4])
    c = rng.choice([1, 2, 5])
    if kind == "sum":
        return lambda v: sum(Fr(a) * b for a, b in zip(w, v))
    if kind == "max":
        return lambda v: max(v)
    if kind == "min":
        return lambda v: min(v)
    if kind == "thr":
        return lambda v: Fr(1 if sum(Fr(a) * b for a, b in zip(w, v)) >= t else 0)
    if kind == "mix":
        return lambda v: max(v) + Fr(c) * (1 if sum(v) >= t else 0)
    if kind == "step":   # staircase with many levels
        return lambda v: Fr(int(sum(Fr(a) * b for a, b in zip(w, v))) // 2)
    return lambda v: Fr(c) * min(v) + max(v)            # non-decreasing

SECONDARY = [0]

def run_trial(rng, N, r, s, eps, L):
    ALL = list(range(1 << N))
    unif = Fr(1, 1 << N)
    # positive distribution
    npos = rng.randint(4, 12)
    mode = rng.choice(["rand", "layer"])
    if mode == "layer":
        k = rng.choice([2, 3, 4])
        pool = [m for m in ALL if popcount(m) == k]
    else:
        pool = [m for m in ALL if popcount(m) >= 1]
    pos = rng.sample(pool, min(npos, len(pool)))
    wts = [rng.randint(1, 5) for _ in pos]
    tot = sum(wts)
    mu = {x: Fr(w, tot) for x, w in zip(pos, wts)}
    def pi(m):
        best = Fr(0)
        for c in itertools.combinations(range(N), m):
            S = sum(1 << i for i in c)
            p = sum(mu[x] for x in mu if x & S == S)
            best = max(best, p)
        return best
    PI = {m: pi(m) for m in range(0, min(N, r * s) + 1)}
    # wires: inputs 0..N-1, then gates
    val = []                      # val[w][y]
    for i in range(N):
        val.append([Fr((y >> i) & 1) for y in ALL])
    cert = [dict() for _ in range(N)]
    for i in range(N):
        for x in mu:
            cert[i][x] = x & (1 << i)
    Act = set(mu)
    Exc = set()
    removed_total = Fr(0)
    exc_bound_total = Fr(0)
    cand = subsets_upto(N, r * s)
    gate_children = []
    for g in range(L):
        k = rng.randint(1, r)
        ch = [rng.randrange(len(val)) for _ in range(k)]
        phi = random_gate(rng, k)
        gv = [phi([val[c][y] for c in ch]) for y in ALL]
        val.append(gv)
        gate_children.append(ch)
        order = sorted(Act, key=lambda x: -gv[x])
        T = {}
        for x in order:
            t = 0
            for c in ch:
                t |= cert[c][x]
            assert t & x == t and popcount(t) <= r * s
            T[x] = t
        A = []                    # insertion order
        Aset = set()
        newcert = {}
        gate_exc_bound = Fr(0)
        gate_exc = set()
        def covered(y):
            return any(S & y == S for S in A)
        for x in order:
            if T[x] not in Aset:
                A.append(T[x]); Aset.add(T[x])
            changed = True
            while changed:
                changed = False
                for D in cand:
                    if D in Aset:
                        continue
                    hit = sum(1 for y in ALL if covered(y | D))
                    if Fr(hit, 1 << N) > 1 - eps:
                        ED = [y for y in ALL if y & D == D and not covered(y)]
                        assert Fr(len(ED), 1 << N) < eps * Fr(1, 2 ** popcount(D)), "E_D mass"
                        gate_exc_bound += eps * Fr(1, 2 ** popcount(D))
                        gate_exc.update(ED)
                        A.append(D); Aset.add(D)
                        SECONDARY[0] += 1
                        changed = True
            inside = [S for S in A if S & T[x] == S]
            newcert[x] = min(inside, key=popcount)
        assert Fr(len(gate_exc), 1 << N) <= gate_exc_bound
        exc_bound_total += gate_exc_bound
        Exc |= gate_exc
        cert.append(newcert)
        # (c) no robust sunflower among chosen certificates of equal size
        bysize = {}
        for x in order:
            bysize.setdefault(popcount(newcert[x]), set()).add(newcert[x])
        for m, fam in bysize.items():
            fam = sorted(fam)
            if m == 0 or len(fam) < 2:
                continue
            assert len(fam) <= 16, "family too large for exhaustive check"
            for mask in range(1, 1 << len(fam)):
                sub = [fam[i] for i in range(len(fam)) if mask >> i & 1]
                if len(sub) < 2:
                    continue
                K = sub[0]
                for S in sub:
                    K &= S
                hit = sum(1 for y in ALL if any(S & (y | K) == S for S in sub))
                assert not (Fr(hit, 1 << N) > 1 - eps), "robust sunflower among certificates"
        # (d) removal
        rem = [x for x in order if popcount(newcert[x]) > s]
        bound = sum(len(bysize[m]) * PI[m] for m in bysize if m > s)
        mass = sum(mu[x] for x in rem)
        assert mass <= bound
        removed_total += mass
        Act -= set(rem)
    # (a) invariant with final Exc and Act
    good_y = [y for y in ALL if y not in Exc]
    for w in range(len(val)):
        for x in Act:
            S = cert[w][x]
            assert S & x == S and popcount(S) <= s or w < N
            for y in good_y:
                if y & S == S:
                    assert val[w][y] >= val[w][x], "invariant"
    # (e) dichotomy at every threshold for every gate taken as output
    pexc = Fr(len(Exc), 1 << N)
    assert pexc <= exc_bound_total
    stats = {"kappa_gt1": 0, "case1": 0, "case2": 0}
    for w in range(N, len(val)):
        gv = val[w]
        for tau in sorted(set(gv)):
            Z = [x for x in Act if gv[x] >= tau]
            pY = Fr(sum(1 for y in ALL if gv[y] >= tau), 1 << N)
            pX = sum(mu[x] for x in mu if gv[x] >= tau)
            muZ = sum(mu[x] for x in Z)
            assert pX <= muZ + removed_total
            if any(cert[w][x] == 0 for x in Z):
                assert pY >= 1 - pexc
                stats["case1"] += 1
                kap = Fr(1)
            else:
                nm = {}
                for x in Z:
                    nm.setdefault(popcount(cert[w][x]), set()).add(cert[w][x])
                kap = sum(Fr(2) ** m * len(v) * PI[m] for m, v in nm.items())
                # density check
                for y in ALL:
                    dens = sum(mu[x] * 2 ** popcount(cert[w][x]) for x in Z if cert[w][x] & y == cert[w][x])
                    assert dens <= kap
                assert muZ <= kap * (pY + pexc), "multiplicative bound"
                stats["case2"] += 1
                if kap > 1:
                    stats["kappa_gt1"] += 1
            assert pX <= max(Fr(1), kap) * (pY + pexc) + removed_total
    return stats

def main():
    rng = random.Random(20261218)
    tot = {"kappa_gt1": 0, "case1": 0, "case2": 0}
    ntr = 0
    for N, r, s, L, reps in [(6, 2, 1, 6, 70), (6, 2, 2, 5, 50), (6, 3, 1, 5, 50), (7, 2, 1, 5, 20), (5, 3, 2, 6, 30)]:
        for _ in range(reps):
            eps = rng.choice([Fr(1, 5), Fr(1, 3), Fr(1, 2), Fr(1, 10)])
            st = run_trial(rng, N, r, s, eps, L)
            for k in tot:
                tot[k] += st[k]
            ntr += 1
    print("closure procedure: %d random circuits, all checks passed" % ntr)
    print("thresholds checked: empty-certificate case %d, density case %d (of which kappa_emp>1: %d)"
          % (tot["case1"], tot["case2"], tot["kappa_gt1"]))
    print("secondary insertions performed in total: %d" % SECONDARY[0])

main()
