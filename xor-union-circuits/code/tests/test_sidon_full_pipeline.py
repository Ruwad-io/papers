"""T4. Theorems 10.9 and 10.11 together, on planted (U,(+),Z)-circuits.

Random walks in the space of circuits with union, XOR-sum, reset/translation nodes, whose
projected output stays inside T = E(S_m) (a Sidon set of distance d). Moves as in T3b, plus:
replace an input wire `old` of a node by old (+) (mapped copy of a node or a new leaf), and
by Z_c(old (+) ...). Then: eliminate the sums (Theorem 10.9, random choice of the w's), check that
the projected output is unchanged, and run the proof of Theorem 10.11 on the resulting program.
"""
import random, sys
from lib_sidon import *
from test_sidon_awp_recursion import AWP, Prover, bound
from test_sidon_awp_planted import Prog, random_map
from test_sidon_sum_elimination import eliminate_sums


def planted_full(T, N, n, rng, moves):
    P = Prog(n)
    ws = [t | (rng.randrange(1 << (n - N)) << N if n > N else t) for t in sorted(T)]
    cur = P.add(('leaf', frozenset([ws[0]])))
    for w in ws[1:]:
        cur = P.add(('union', cur, P.add(('leaf', frozenset([w])))))
    P.out = cur
    acc = 0
    nsum = 0
    for _ in range(moves):
        allnodes = sorted(P.deps(P.out))
        nonleaf = [u for u in allnodes if P.nodes[u][0] != 'leaf']
        v = rng.choice(nonleaf)
        nd = P.nodes[v]
        old = rng.choice([nd[1], nd[2]] if nd[0] in ('union', 'sum') else [nd[1]])
        snap = (dict(P.nodes), P.next)
        r = rng.random()
        if r < 0.3:
            u = P.add(('cw', old, random_map(n, N, T, rng)))
        else:
            if rng.random() < 0.6:
                cand = [x for x in allnodes if v not in P.deps(x)]
                x = rng.choice(cand)
            else:
                b, g = rng.randrange(1 << n), rng.randrange(0, 1 << n)
                x = P.add(('leaf', frozenset([b, b ^ g])))
            y = P.add(('cw', x, random_map(n, N, T, rng)))
            op = 'union' if r < 0.55 else 'sum'
            u = P.add((op, old, y))
            if op == 'sum' and rng.random() < 0.5:
                c = rng.randrange(n)
                u = P.add(('cw', u, (((1 << n) - 1) ^ (1 << c), 0)))
        # redirect
        nd = P.nodes[v]
        if nd[0] in ('union', 'sum'):
            a, b = nd[1], nd[2]
            if a == old:
                a = u
            else:
                b = u
            P.nodes[v] = (nd[0], a, b)
        else:
            P.nodes[v] = (nd[0], u, nd[2])
        O = P.output(N)
        if O <= T and len(O) >= 3:
            acc += 1
        else:
            P.nodes, P.next = snap
    return P, acc


# Prog.inputs must know sum nodes
_orig_inputs = Prog.inputs


def _inputs(self, k):
    nd = self.nodes[k]
    if nd[0] == 'sum':
        return [nd[1], nd[2]]
    return _orig_inputs(self, k)


Prog.inputs = _inputs
_orig_to_list = Prog.to_list


def _to_list(self):
    order, seen = [], set()

    def visit(u):
        if u in seen:
            return
        seen.add(u)
        for i in self.inputs(u):
            visit(i)
        order.append(u)
    visit(self.out)
    idx = {u: i for i, u in enumerate(order)}
    circ = []
    for u in order:
        nd = self.nodes[u]
        if nd[0] == 'leaf':
            circ.append(nd)
        elif nd[0] in ('union', 'sum'):
            circ.append((nd[0], idx[nd[1]], idx[nd[2]]))
        else:
            circ.append(('cw', idx[nd[1]], nd[2]))
    return circ


Prog.to_list = _to_list


def main():
    rng = random.Random(99)
    configs = [(2, 8, 3), (2, 9, 4), (2, 12, 5), (3, 12, 3), (3, 13, 4), (3, 16, 5)]
    tot = dict(circuits=0, with_big_sum=0, words=0, tails=0, swaps=0, B=0, B2=0)
    for (m, N, dmin) in configs:
        S, _ = apn_graph(m)
        G = random_code(2 * m, N, dmin, rng)
        T0 = frozenset(encode(G, s) for s in S)
        for rep in range(40):
            n = N + rng.choice([0, 1, 2])
            Pg, acc = planted_full(T0, N, n, rng, 60)
            circ = Pg.to_list()
            Sx = evaluate(circ)
            T = frozenset(proj(x, N) for x in Sx[-1])
            assert T <= T0 and len(T) >= 3
            big = any(nd[0] == 'sum' and len(Sx[nd[1]]) >= 2 and len(Sx[nd[2]]) >= 2 for nd in circ)
            tot['with_big_sum'] += big
            C2 = eliminate_sums(circ, Sx, rng)
            # normalise translations with mask -1 to the full mask of F_2^n
            ALL = (1 << n) - 1
            C2 = [('cw', nd[1], (nd[2][0] & ALL, nd[2][1])) if nd[0] == 'cw' else nd for nd in C2]
            S2 = evaluate(C2)
            assert frozenset(proj(x, N) for x in S2[-1]) == T and S2[-1] <= Sx[-1]
            Pw = AWP(C2, n, N)
            dT = sidon_distance(T)
            a = -(-dT // 2) - 1
            pr = Prover(Pw, a)
            out = len(C2) - 1
            certs = {}
            for y in sorted(Pw.S[-1]):
                M = proj(y, N)
                if M in certs:
                    continue
                c = pr.certify(out, (Pw.ALL, 0), y)
                assert pr.decode(out, (Pw.ALL, 0), c) == M
                certs[M] = c
            assert len(set(map(repr, certs.values()))) == len(T)
            assert len(T) <= bound(len(C2), N, a)
            tot['circuits'] += 1
            tot['words'] += len(T)
            tot['tails'] += pr.stats['tails_pairs']
            tot['swaps'] += pr.stats['swaps']
            tot['B'] += pr.stats['caseB']
            tot['B2'] += pr.stats['caseB2']
    print(f"planted (U,(+),Z)-circuits: {tot['circuits']}, of which {tot['with_big_sum']} contain a "
          f"sum of two sets of size >= 2; sums eliminated, output unchanged in all")
    print(f"proof of Theorem 10.11 executed on the eliminated programs: {tot['words']} words certified "
          f"and decoded, {tot['tails']} pairs in the four-word lemma ({tot['swaps']} exchanges), "
          f"case B {tot['B']}, case B2 {tot['B2']}")
    print("ALL PASS")


if __name__ == '__main__':
    main()
