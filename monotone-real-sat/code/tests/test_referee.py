"""Referee checks (18 Dec 2026).
(1) Structure of the proof of CKR Thm 1.3 (Appendix A): the recursion T -> link F_T always stops on a
    subfamily with >= 2 members (|T| < l is forced), when r >= 2 and |F| >= r^l.  We do not test
    robustness (that is Rao's estimate), only the 'at least two members' convention used in Lemma 2.1.
(2) The ordered closure (Lemma 3.2) with fan-in r = 3, on fresh seeds (invariants I1-I4 of test_closure).
"""
import random, itertools, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import test_closure

def ckr_recursion(F, l, r):
    """Return the subfamily produced by Appendix A of CKR (spread case = whole family)."""
    if l == 1:
        return F
    universe = set().union(*F)
    for k in range(1, l + 1):
        for T in itertools.combinations(sorted(universe), k):
            T = frozenset(T)
            FT = [S for S in F if T <= S]
            if len(FT) > len(F) / r ** k:          # not r-spread
                assert k < l, "|T| = l would need |F_T| > 1"
                link = [S - T for S in FT]
                sub = ckr_recursion(link, l - k, r)
                return [S | T for S in sub]
    return F                                        # r-spread

def main():
    rnd = random.Random(1)
    cnt = 0
    for trial in range(400):
        l = rnd.choice([1, 2, 3])
        r = rnd.choice([2, 2.5, 3])
        U = list(range(rnd.choice([5, 6, 7, 8])))
        allsets = [frozenset(c) for c in itertools.combinations(U, l)]
        need = int(r ** l) + (0 if r ** l == int(r ** l) else 1)
        if need > len(allsets):
            continue
        F = rnd.sample(allsets, rnd.randint(need, len(allsets)))
        R = ckr_recursion(F, l, r)
        assert len(R) >= 2 and len(set(R)) == len(R) and all(S in F for S in R)
        cnt += 1
    print("(1) CKR Appendix A recursion: %d random uniform families, sunflower candidate always has >= 2 members: OK" % cnt)
    n = 0
    for seed in range(1000, 1030):
        test_closure.run(seed, NU=6, r=3, s=1, eps=0.3, ngates=8, npos=7, possize=3)
        n += 1
    print("(2) ordered closure with fan-in 3: %d random circuits, invariants I1-I4 hold: OK" % n)
    print("ALL OK")

if __name__ == "__main__":
    main()
