"""T3b. Theorem 10.11 executed on PLANTED programs: random walks in the space of affine write
programs whose output (projected on the first N coordinates) stays inside a fixed Sidon set T of
distance d. T = E(S_m), S_m = {(x,x^3)} (m = 2, 3), E a random linear code of distance d.

Start: the union of the words of T (with random auxiliary coordinates). Moves (accepted only if
the projected output stays inside T and keeps >= 3 words):
  - insert a unary node on a wire (reset, set to a constant, flip, translation by a difference of
    two words of T, random translation);
  - give a node an alternative input: union of the old input with a mapped copy of an earlier
    node or of a new leaf (singleton or affine line).
Then the proof of Theorem 10.11 is executed by the Prover of test_sidon_awp_recursion (four-word lemma
checked exhaustively at every good pair met; every word certified, decoded, distinct
certificates; bound |T| <= 4s(1+...+s^{ceil(N/a)-1})).
"""
import random, sys
from lib_sidon import *
from test_sidon_awp_recursion import AWP, Prover, bound


class Prog:
    def __init__(self, n):
        self.n = n
        self.ALL = (1 << n) - 1
        self.nodes = {}
        self.next = 0
        self.out = None

    def add(self, nd):
        k = self.next
        self.nodes[k] = nd
        self.next += 1
        return k

    def inputs(self, k):
        nd = self.nodes[k]
        if nd[0] == 'union':
            return [nd[1], nd[2]]
        if nd[0] == 'cw':
            return [nd[1]]
        return []

    def deps(self, k, memo=None):
        """set of nodes k depends on (including k)"""
        seen = set()
        stack = [k]
        while stack:
            u = stack.pop()
            if u in seen:
                continue
            seen.add(u)
            stack.extend(self.inputs(u))
        return seen

    def to_list(self):
        order = []
        seen = set()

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
            elif nd[0] == 'union':
                circ.append(('union', idx[nd[1]], idx[nd[2]]))
            else:
                circ.append(('cw', idx[nd[1]], nd[2]))
        return circ

    def output(self, N):
        S = evaluate(self.to_list())
        return frozenset(proj(x, N) for x in S[-1])

    def set_input(self, v, old, new):
        nd = self.nodes[v]
        if nd[0] == 'union':
            a, b = nd[1], nd[2]
            if a == old:
                a = new
            elif b == old:
                b = new
            self.nodes[v] = ('union', a, b)
        else:
            self.nodes[v] = ('cw', new, nd[2])


def random_map(n, N, T, rng):
    ALL = (1 << n) - 1
    c = rng.randrange(n)
    r = rng.random()
    Tl = sorted(T)
    if r < 0.3:
        return (ALL ^ (1 << c), 0)
    if r < 0.45:
        return (ALL ^ (1 << c), 1 << c)
    if r < 0.6:
        return (ALL, 1 << c)
    if r < 0.85:
        t1, t2 = rng.choice(Tl), rng.choice(Tl)
        return (ALL, t1 ^ t2 ^ (rng.randrange(1 << (n - N)) << N if n > N else 0))
    return (ALL, rng.randrange(1 << n))


def planted(T, N, n, rng, moves):
    P = Prog(n)
    ws = [t | (rng.randrange(1 << (n - N)) << N if n > N else t) for t in sorted(T)]
    cur = P.add(('leaf', frozenset([ws[0]])))
    for w in ws[1:]:
        lf = P.add(('leaf', frozenset([w])))
        cur = P.add(('union', cur, lf))
    P.out = cur
    accepted = 0
    for _ in range(moves):
        allnodes = sorted(P.deps(P.out))
        nonleaf = [u for u in allnodes if P.nodes[u][0] != 'leaf']
        if not nonleaf:
            break
        v = rng.choice(nonleaf)
        old = rng.choice(P.inputs(v))
        snapshot = (dict(P.nodes), P.next)
        r = rng.random()
        if r < 0.45:
            u = P.add(('cw', old, random_map(n, N, T, rng)))
            P.set_input(v, old, u)
        else:
            if rng.random() < 0.7:
                cand = [x for x in allnodes if v not in P.deps(x)]
                x = rng.choice(cand)
            else:
                if rng.random() < 0.5:
                    x = P.add(('leaf', frozenset([rng.randrange(1 << n)])))
                else:
                    b, g = rng.randrange(1 << n), rng.randrange(1, 1 << n)
                    x = P.add(('leaf', frozenset([b, b ^ g])))
            y = P.add(('cw', x, random_map(n, N, T, rng)))
            u = P.add(('union', old, y))
            P.set_input(v, old, u)
        O = P.output(N)
        if O <= T and len(O) >= 3:
            accepted += 1
        else:
            P.nodes, P.next = snapshot
    return P, accepted


def main():
    rng = random.Random(77)
    configs = [(2, 8, 3), (2, 9, 4), (2, 12, 5), (3, 12, 3), (3, 13, 4), (3, 16, 5), (3, 18, 6)]
    total = dict(programs=0, words=0, tails_pairs=0, swaps=0, caseA=0, caseA0=0, caseB=0,
                 caseB2=0, maxdepth=0, flips_on_live=0, maxsize=0, accepted=0)
    for (m, N, dmin) in configs:
        S, _ = apn_graph(m)
        G = random_code(2 * m, N, dmin, rng)
        T0 = frozenset(encode(G, s) for s in S)
        d = sidon_distance(T0)
        for rep in range(40 if m == 2 else 25):
            n = N + rng.choice([0, 1, 2])
            Pg, acc = planted(T0, N, n, rng, moves=60)
            circ = Pg.to_list()
            Pw = AWP(circ, n, N)
            T = frozenset(proj(x, N) for x in Pw.S[-1])
            assert T <= T0 and len(T) >= 3
            dT = sidon_distance(T)
            a = -(-dT // 2) - 1
            pr = Prover(Pw, a)
            out = len(circ) - 1
            psi = (Pw.ALL, 0)
            certs = {}
            for y in sorted(Pw.S[-1]):
                M = proj(y, N)
                if M in certs:
                    continue
                c = pr.certify(out, psi, y)
                assert pr.decode(out, psi, c) == M
                certs[M] = c
            assert len(set(map(repr, certs.values()))) == len(T)
            assert len(T) <= bound(len(circ), N, a)
            total['programs'] += 1
            total['words'] += len(T)
            total['accepted'] += acc
            total['maxsize'] = max(total['maxsize'], len(circ))
            for key in ('tails_pairs', 'swaps', 'caseA', 'caseA0', 'caseB', 'caseB2', 'flips_on_live'):
                total[key] += pr.stats[key]
            total['maxdepth'] = max(total['maxdepth'], pr.stats['maxdepth'])
        print(f"m={m}, N={N}, code distance >= {dmin}, Sidon distance of T: {d}: done")
    print(f"planted programs: {total['programs']} (accepted moves {total['accepted']}, largest "
          f"program {total['maxsize']} nodes); words certified and decoded: {total['words']}")
    print(f"pairs of light paths checked in the four-word lemma: {total['tails_pairs']} "
          f"(exchanges seen: {total['swaps']})")
    print(f"case A: {total['caseA']}, alive leaf: {total['caseA0']}, case B2: {total['caseB2']}, "
          f"case B: {total['caseB']}, max recursion depth {total['maxdepth']}; paths with a flip "
          f"on the live part: {total['flips_on_live']}")
    print("ALL PASS")


if __name__ == '__main__':
    main()
