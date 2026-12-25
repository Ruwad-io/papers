"""T2. Sum elimination (Theorem 10.9).

Random circuits over F_2^{n'} with leaves (singletons or affine subspaces), union nodes, XOR-sum
nodes, resets Z_c, translations, and (in part B) arbitrary affine maps on unary nodes. Output map:
projection pi on the first N coordinates (N <= n'). Whenever T = pi(S_out) is a Sidon set, every
sum node g = g1 (+) g2 is replaced by (g1 (+) w2) U (g2 (+) w1) with w_i a RANDOM element of S_{g_i}
(after mapping through the wires), and we check pi(S'_out) = T and S'_out subset of S_out.

We record how many instances are nontrivial: a sum node with |S_{g1}|,|S_{g2}| >= 2 whose
replacement by a translation of ONE side only (g1 (+) w2) changes the output, so that the
union of the two translates is really needed.
Sanity part C: when T is not Sidon, the same replacement changes pi(S_out) in many cases.
"""
import random, sys
from lib_sidon import *


def random_affine_subspace(n, rng, maxdim=2):
    base = rng.randrange(1 << n)
    dim = rng.randrange(0, maxdim + 1)
    span = {0}
    for _ in range(dim):
        g = rng.randrange(1, 1 << n)
        span |= {s ^ g for s in span}
    return frozenset(base ^ s for s in span)


def random_circuit(n, size, rng, allow_lin=False, p_leaf_affine=0.3):
    ALL = (1 << n) - 1
    circ = []
    nleaves = rng.randrange(2, 5)
    for _ in range(nleaves):
        if rng.random() < p_leaf_affine:
            circ.append(('leaf', random_affine_subspace(n, rng)))
        else:
            circ.append(('leaf', frozenset([rng.randrange(1 << n)])))
    while len(circ) < size:
        k = len(circ)
        r = rng.random()
        i, j = rng.randrange(k), rng.randrange(k)
        # bias towards recent nodes so that the output depends on much of the circuit
        if rng.random() < 0.6:
            i = rng.randrange(max(0, k - 3), k)
        if r < 0.28:
            circ.append(('union', i, j))
        elif r < 0.56:
            circ.append(('sum', i, j))
        elif r < 0.86:
            c = rng.randrange(n)
            circ.append(('cw', i, (ALL ^ (1 << c), 0)))
        elif r < 0.93 or not allow_lin:
            circ.append(('cw', i, (ALL, rng.randrange(1 << n))))
        else:
            cols = [rng.randrange(1 << n) for _ in range(n)]
            circ.append(('lin', i, (cols, rng.randrange(1 << n))))
    return circ


def eliminate_sums(circ, S, rng, only_one_side=None):
    """Return the circuit with every sum node replaced as in Theorem 10.9.
    S = sets of the original circuit. only_one_side = index of a sum node to replace by
    g1 (+) w2 only (for the nontriviality check)."""
    n_map = {}
    out = []
    for idx, nd in enumerate(circ):
        if nd[0] == 'sum':
            i, j = n_map[nd[1]], n_map[nd[2]]
            if not S[nd[1]] or not S[nd[2]]:
                out.append(('leaf', frozenset()))
            else:
                w1 = rng.choice(sorted(S[nd[1]]))
                w2 = rng.choice(sorted(S[nd[2]]))
                ALL = -1  # mask with all bits set (python ints): x & -1 == x
                out.append(('cw', i, (ALL, w2)))
                a = len(out) - 1
                if only_one_side == idx:
                    n_map[idx] = a
                    continue
                out.append(('cw', j, (ALL, w1)))
                b = len(out) - 1
                out.append(('union', a, b))
        elif nd[0] == 'leaf':
            out.append(nd)
        elif nd[0] == 'union':
            out.append(('union', n_map[nd[1]], n_map[nd[2]]))
        else:
            out.append((nd[0], n_map[nd[1]], nd[2]))
        n_map[idx] = len(out) - 1
    return out


def run(part, allow_lin, trials, seed):
    rng = random.Random(seed)
    stats = dict(sidon=0, ok=0, nontrivial=0, big_sum=0)
    for t in range(trials):
        n = rng.choice([4, 5, 6])
        N = n - rng.choice([0, 0, 1, 2])
        circ = random_circuit(n, rng.randrange(6, 16), rng, allow_lin=allow_lin)
        S = evaluate(circ)
        T = frozenset(proj(x, N) for x in S[-1])
        if len(T) < 2 or not is_sidon(T):
            continue
        stats['sidon'] += 1
        sums = [k for k, nd in enumerate(circ) if nd[0] == 'sum'
                and len(S[nd[1]]) >= 2 and len(S[nd[2]]) >= 2]
        if sums:
            stats['big_sum'] += 1
        good = True
        for rep in range(3):
            C2 = eliminate_sums(circ, S, rng)
            S2 = evaluate(C2)
            T2 = frozenset(proj(x, N) for x in S2[-1])
            if T2 != T or not S2[-1] <= S[-1]:
                good = False
                print("COUNTEREXAMPLE", circ, T, T2)
        stats['ok'] += good
        # nontriviality: is the union of the two translates needed at some sum node?
        for k in sums:
            C3 = eliminate_sums(circ, S, rng, only_one_side=k)
            T3 = frozenset(proj(x, N) for x in evaluate(C3)[-1])
            if T3 != T:
                stats['nontrivial'] += 1
                break
    print(f"part {part} (general affine maps allowed: {allow_lin}): {trials} random circuits, "
          f"{stats['sidon']} with Sidon output, elimination correct in {stats['ok']}, "
          f"{stats['big_sum']} contain a sum of two sets of size >=2, "
          f"{stats['nontrivial']} where both translates are needed")
    return stats['ok'] == stats['sidon'] and stats['sidon'] > 0


def main():
    ok = run('A', False, 60000, 11)
    ok &= run('B', True, 60000, 12)

    # part C: sanity -- for non-Sidon outputs the replacement usually changes the output
    rng = random.Random(13)
    changed = tot = 0
    for t in range(4000):
        n = rng.choice([4, 5])
        circ = random_circuit(n, rng.randrange(6, 14), rng)
        S = evaluate(circ)
        T = S[-1]
        if len(T) < 2 or is_sidon(T):
            continue
        if not any(nd[0] == 'sum' and len(S[nd[1]]) >= 2 and len(S[nd[2]]) >= 2 for nd in circ):
            continue
        tot += 1
        T2 = evaluate(eliminate_sums(circ, S, rng))[-1]
        changed += (T2 != T)
    print(f"part C (sanity): {tot} circuits with non-Sidon output and a sum of two sets of size >=2; "
          f"the replacement changes the output in {changed}")
    ok &= changed > 0
    print("ALL PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
