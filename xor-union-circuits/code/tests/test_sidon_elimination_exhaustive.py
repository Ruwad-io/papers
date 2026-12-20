"""T2b. Theorem 10.9 (sum elimination), EXHAUSTIVELY over all small (U,(+),Z)-circuits on F_2^3.

All circuits with at most 5 nodes over F_2^3 whose leaves are singletons and whose other nodes
are unions, XOR-sums and resets Z_c (inputs anywhere earlier). For every circuit whose output is
a Sidon set (of size >= 2), every sum node g1 (+) g2 is replaced by (g1 (+) w2) U (g2 (+) w1) for
EVERY choice of w1 in S_{g1}, w2 in S_{g2} (all choices at all sum nodes simultaneously), and we
check that the output is unchanged.
"""
import sys
from itertools import product
from lib_sidon import *

n = 3
ALL = (1 << n) - 1


def circuits(maxsize):
    """yield circuits as tuples of nodes (all nodes listed, last = output)."""
    def ext(prefix):
        yield prefix
        if len(prefix) == maxsize:
            return
        k = len(prefix)
        cands = [('leaf', frozenset([w])) for w in range(1 << n)]
        for i in range(k):
            for j in range(i, k):
                cands.append(('union', i, j))
                cands.append(('sum', i, j))
            for c in range(n):
                cands.append(('cw', i, (ALL ^ (1 << c), 0)))
        for nd in cands:
            yield from ext(prefix + (nd,))
    for w in range(1 << n):
        yield from ext((('leaf', frozenset([w])),))


def main():
    total = sid = nontriv = checks = 0
    for circ in circuits(5):
        total += 1
        S = evaluate(circ)
        T = S[-1]
        if len(T) < 2 or not is_sidon(T):
            continue
        sums = [k for k, nd in enumerate(circ) if nd[0] == 'sum']
        if not sums:
            continue
        sid += 1
        if any(len(S[circ[k][1]]) >= 2 and len(S[circ[k][2]]) >= 2 for k in sums):
            nontriv += 1
        choices = [list(product(sorted(S[circ[k][1]]), sorted(S[circ[k][2]]))) for k in sums]
        for ch in product(*choices):
            wmap = dict(zip(sums, ch))
            new = []
            idx = {}
            for k, nd in enumerate(circ):
                if nd[0] == 'sum':
                    w1, w2 = wmap[k]
                    i, j = idx[nd[1]], idx[nd[2]]
                    new.append(('cw', i, (ALL, w2)))
                    new.append(('cw', j, (ALL, w1)))
                    new.append(('union', len(new) - 2, len(new) - 1))
                elif nd[0] == 'leaf':
                    new.append(nd)
                elif nd[0] == 'union':
                    new.append(('union', idx[nd[1]], idx[nd[2]]))
                else:
                    new.append(('cw', idx[nd[1]], nd[2]))
                idx[k] = len(new) - 1
            checks += 1
            if evaluate(new)[-1] != T:
                print("COUNTEREXAMPLE", circ, wmap)
                sys.exit(1)
    print(f"circuits with <= 5 nodes over F_2^3 enumerated: {total}; with Sidon output and a sum "
          f"node: {sid} (a sum of two sets of size >= 2 in {nontriv}); replacements checked: "
          f"{checks}; output always unchanged")
    print("ALL PASS")


if __name__ == '__main__':
    main()
