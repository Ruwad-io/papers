"""Section 3: the ordered closure for monotone real circuits, run exactly on small universes.

For random positive families, random monotone real circuits of fan-in r (gates = random
non-decreasing real functions, some discontinuous), we run the procedure of Section 3 verbatim
(sort by decreasing value, one family per gate, saturation by the robust-sunflower condition,
exceptions E_D, minimal certificate inside T_x, removal of certificates larger than s), with Y
uniform on all subsets of the universe, and check:
  (I1) invariant (3.1) on every processed wire, for every active x and non-exceptional y;
  (I2) the exceptional mass added at a gate is < eps * (number of secondary insertions);
  (I3) for each size m, the distinct certificates chosen at a gate contain no robust sunflower
       (exhaustive over subfamilies when there are at most 12 of them);
  (I4) the density estimate of Lemma 3.4: the measure nu built from the active positives above
       a threshold is carried by {g >= tau} union exceptions and has density
       sum_S w_S 2^{|S|} 1[S in y].
"""
import random, itertools, math

def popcount(x):
    return bin(x).count("1")

def run(seed, NU=7, r=2, s=1, eps=0.3, ngates=10, npos=8, possize=3):
    rnd = random.Random(seed)
    ALL = 1 << NU
    Ys = list(range(ALL))
    # positives: distinct sets with weights
    pos = set()
    while len(pos) < npos:
        pos.add(sum(1 << i for i in rnd.sample(range(NU), possize)))
    pos = list(pos)
    wts = [rnd.random() for _ in pos]
    tot = sum(wts); wts = [w / tot for w in wts]
    # circuit: wires 0..NU-1 inputs, then constants, then gates
    def rand_gate():
        kind = rnd.choice(["max", "min", "sum", "step", "prod", "wsum"])
        if kind == "max": return lambda a: max(a)
        if kind == "min": return lambda a: min(a)
        if kind == "sum": return lambda a: sum(a)
        if kind == "prod": return lambda a: math.prod(x + 1 for x in a)
        if kind == "wsum":
            w = [rnd.random() for _ in range(r)]
            return lambda a, w=w: sum(x * y for x, y in zip(a, w))
        t = [rnd.choice([0.5, 1, 1.5, 2, 3]) for _ in range(r)]
        return lambda a, t=t: sum(1.0 if x >= ti else 0.0 for x, ti in zip(a, t)) + 0.01 * sum(a)
    vals = {}  # wire -> list of values over all masks
    for i in range(NU):
        vals[i] = [float((y >> i) & 1) for y in Ys]
    wires = list(range(NU))
    gates = []
    for gidx in range(ngates):
        ins = [rnd.choice(wires) for _ in range(r)]
        f = rand_gate()
        w = NU + gidx
        vals[w] = [f([vals[i][y] for i in ins]) for y in Ys]
        wires.append(w)
        gates.append((w, ins))
    # certificates
    cert = {i: {x: (x & (1 << i)) for x in pos} for i in range(NU)}
    active = set(pos)
    exc = set()
    candidates = [sum(1 << i for i in c) for k in range(r * s + 1) for c in itertools.combinations(range(NU), k)]
    stats = {"secondary": 0, "removed": 0}
    def satisfying(A, D):
        cnt = 0
        for y in Ys:
            yd = y | D
            if any((S & ~yd) == 0 for S in A):
                cnt += 1
        return cnt / ALL > 1 - eps
    for (g, ins) in gates:
        order = sorted(active, key=lambda x: -vals[g][x])
        A = []
        Aset = set()
        cert[g] = {}
        exc_before = len(exc)
        nsec = 0
        chosen = {}
        for x in order:
            T = 0
            for i in ins:
                T |= cert[i][x]
            assert T & ~x == 0 and popcount(T) <= r * s
            if T not in Aset:
                A.append(T); Aset.add(T)
            changed = True
            while changed:
                changed = False
                for D in candidates:
                    if D in Aset:
                        continue
                    if satisfying(A, D):
                        # exceptions: y containing D with no member of A inside
                        for y in Ys:
                            if (D & ~y) == 0 and not any((S & ~y) == 0 for S in A):
                                exc.add(y)
                        A.append(D); Aset.add(D); nsec += 1
                        changed = True
            inside = [S for S in A if (S & ~T) == 0]
            S = min(inside, key=popcount)
            cert[g][x] = S
            chosen[x] = S
        added = len(exc) - exc_before
        assert added / ALL < eps * nsec + 1e-12 or nsec == 0 and added == 0     # (I2)
        stats["secondary"] += nsec
        # (I3) no robust sunflower among distinct chosen certificates of equal size
        by_m = {}
        for S in set(chosen.values()):
            by_m.setdefault(popcount(S), []).append(S)
        for m, fam in by_m.items():
            if len(fam) < 2 or len(fam) > 12:
                continue
            for k in range(2, len(fam) + 1):
                for R in itertools.combinations(fam, k):
                    D = R[0]
                    for S in R[1:]:
                        D &= S
                    assert not satisfying(list(R), D), "robust sunflower found"
        # removal
        for x in list(active):
            if popcount(cert[g][x]) > s:
                active.discard(x); stats["removed"] += 1
        # (I1) on all processed wires
        for w in [g] + ins:
            for x in active:
                S = cert[w][x]
                for y in Ys:
                    if y in exc or (S & ~y):
                        continue
                    assert vals[w][y] >= vals[w][x] - 1e-12, ("invariant", seed, w)
    # (I4) density at output wire for several thresholds
    g = gates[-1][0]
    for tau in sorted(set(vals[g][x] for x in active)):
        nu = [0.0] * ALL
        mass = 0.0
        for x, wx in zip(pos, wts):
            if x in active and vals[g][x] >= tau:
                S = cert[g][x]
                k = popcount(S)
                mass += wx
                for y in Ys:
                    if (S & ~y) == 0:
                        nu[y] += wx * 2 ** k / ALL
        assert abs(sum(nu) - mass) < 1e-9
        for y in Ys:
            if nu[y] > 0:
                assert vals[g][y] >= tau - 1e-12 or y in exc
    return stats, len(active), len(exc) / ALL

def main():
    tot = {"secondary": 0, "removed": 0}
    n = 0
    for seed in range(60):
        for (NU, s, eps) in [(6, 1, 0.3), (7, 1, 0.45), (7, 2, 0.2)]:
            st, act, ex = run(seed * 7 + NU, NU=NU, s=s, eps=eps)
            tot["secondary"] += st["secondary"]; tot["removed"] += st["removed"]
            n += 1
    print("ordered closure: %d random circuits, %d secondary insertions, %d removals; invariants I1-I4 hold: OK"
          % (n, tot["secondary"], tot["removed"]))
    print("ALL OK")

if __name__ == "__main__":
    main()
