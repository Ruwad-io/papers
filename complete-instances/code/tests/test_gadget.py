#!/usr/bin/env python3
"""Test of the forcing gadget Gamma (Lemma 4.1 of the paper).

Gamma is a 3-CNF with one clause on each of the 35 lines of PG(3,2)
(points = 1..15 read as nonzero vectors of F_2^4, lines = {x, y, x XOR y}).
Claims checked exhaustively over all 2^15 assignments:
  (a) there are exactly 35 lines and every pair of points is on exactly one;
  (b) every clause of Gamma contains at least one negative literal;
  (c) the all-zero assignment is the UNIQUE satisfying assignment.
Standalone: python3 test_gadget.py
"""
import itertools

D = 4
N = 2 ** D - 1

def lines(d):
    n = 2 ** d
    return [(x, y, x ^ y) for x in range(1, n) for y in range(x + 1, n) if (x ^ y) > y]

# Forbidden pattern of the clause on the l-th line (x<y<z), bit0->x, bit1->y, bit2->z.
# The clause is the disjunction of the three literals that are FALSE on the pattern:
# a point whose pattern bit is 1 carries a negative literal.
PATTERN = [2, 4, 5, 4, 5, 1, 3, 5, 4, 2, 4, 6, 4, 7, 1, 7, 6, 7, 2, 7,
           1, 2, 5, 5, 2, 3, 6, 1, 3, 3, 4, 2, 4, 4, 4]

def main():
    ok = True
    L = lines(D)
    # (a)
    pairs = {}
    for (x, y, z) in L:
        for a, b in ((x, y), (x, z), (y, z)):
            pairs[(min(a, b), max(a, b))] = pairs.get((min(a, b), max(a, b)), 0) + 1
    a_ok = len(L) == 35 and len(pairs) == N * (N - 1) // 2 and set(pairs.values()) == {1}
    print(("PASS" if a_ok else "FAIL"), "(a) 35 lines, each of the %d pairs on exactly one line" % len(pairs))
    ok &= a_ok
    # (b)
    b_ok = len(PATTERN) == 35 and all(1 <= p <= 7 for p in PATTERN)
    print(("PASS" if b_ok else "FAIL"), "(b) each of the 35 clauses has a negative literal")
    ok &= b_ok
    # (c) exhaustive model count
    models = []
    for a in range(2 ** N):
        good = True
        for (x, y, z), p in zip(L, PATTERN):
            if ((a >> (x - 1)) & 1) == (p & 1) and ((a >> (y - 1)) & 1) == ((p >> 1) & 1) \
                    and ((a >> (z - 1)) & 1) == ((p >> 2) & 1):
                good = False
                break
        if good:
            models.append(a)
    c_ok = models == [0]
    print(("PASS" if c_ok else "FAIL"),
          "(c) models among 2^15 = %d assignments: %d (expected exactly the all-zero one)" % (2 ** N, len(models)))
    ok &= c_ok
    # print the clauses in the notation of the paper (for cross-checking the table)
    def lit(pt, bit):
        return ("-" if bit else "+") + str(pt)
    print("clauses (sign, point):")
    for (x, y, z), p in zip(L, PATTERN):
        print("   ", lit(x, p & 1), lit(y, (p >> 1) & 1), lit(z, (p >> 2) & 1))
    print("ALL PASS" if ok else "SOME FAIL")

if __name__ == "__main__":
    main()
