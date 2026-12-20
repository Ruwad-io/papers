"""T3. Theorem 10.11 (affine write programs), executed on random programs.

An affine write program (AWP) over F_2^{n'}: leaves (singletons or affine subspaces), union
nodes, and unary nodes x -> (x & mask) ^ const resetting at most one coordinate (resets,
set-to-constant, flips, translations by arbitrary words). Output map: projection pi on the first
N coordinates (the other n'-N coordinates are auxiliary). We keep the programs for which
T = pi(S_out) is a Sidon set of distance d >= 3 (P1: pairwise distance >= d; P2: any four
distinct words XOR to weight >= d) with |T| >= 3, put a = ceil(d/2) - 1, and run the proof:

 * alive is upward closed along every path, images are nested;
 * Lemma (four words / tails), checked EXHAUSTIVELY at every good pair (g, psi) met: for every
   node h and all pairs of paths tau, tau' from h to g with at most a visible resets in R_psi,
   either both pi psi tau, pi psi tau' are constant on S_h, or they have the same image and
   agree pointwise (or, when the image has 2 elements, possibly exchange them);
 * each word M of T receives the certificate of the proof (Case A: an edge and a bit; Case B2:
   a node and an index; Case B: a node and a certificate one level down), the certificate is
   DECODED back to M using only the fixed reference paths, and distinct words get distinct
   certificates;
 * |T| <= 4s(1+s+...+s^{ceil(N/a)-1}), s = number of nodes.
"""
import random, sys
from functools import lru_cache
from lib_sidon import *


def random_awp(n, N, size, rng):
    ALL = (1 << n) - 1
    circ = []
    for _ in range(rng.randrange(2, 5)):
        if rng.random() < 0.3:
            base = rng.randrange(1 << n)
            span = {0}
            for _ in range(rng.randrange(1, 3)):
                g = rng.randrange(1, 1 << n)
                span |= {s ^ g for s in span}
            circ.append(('leaf', frozenset(base ^ s for s in span)))
        else:
            circ.append(('leaf', frozenset([rng.randrange(1 << n)])))
    while len(circ) < size:
        k = len(circ)
        i = rng.randrange(max(0, k - 4), k) if rng.random() < 0.7 else rng.randrange(k)
        j = rng.randrange(k)
        r = rng.random()
        c = rng.randrange(n)
        if r < 0.35:
            circ.append(('union', i, j))
        elif r < 0.6:
            circ.append(('cw', i, (ALL ^ (1 << c), 0)))            # reset Z_c
        elif r < 0.75:
            circ.append(('cw', i, (ALL ^ (1 << c), 1 << c)))       # set coordinate c to 1
        elif r < 0.85:
            circ.append(('cw', i, (ALL, 1 << c)))                  # flip coordinate c
        else:
            circ.append(('cw', i, (ALL, rng.randrange(1 << n))))   # translation
    return circ


class AWP:
    def __init__(self, circ, n, N):
        self.circ, self.n, self.N = circ, n, N
        self.ALL = (1 << n) - 1
        self.VIS = (1 << N) - 1
        self.S = evaluate(circ)
        self.s = len(circ)
        # edges: (tail, head, port, map)
        self.out_edges = {k: [] for k in range(self.s)}
        for k, nd in enumerate(circ):
            if nd[0] == 'union':
                self.out_edges[nd[1]].append((nd[1], k, 0, (self.ALL, 0)))
                self.out_edges[nd[2]].append((nd[2], k, 1, (self.ALL, 0)))
            elif nd[0] == 'cw':
                self.out_edges[nd[1]].append((nd[1], k, 0, nd[2]))
        self._paths = {}

    @staticmethod
    def comp(f, g):
        """g after f"""
        m1, c1 = f
        m2, c2 = g
        return (m1 & m2, (c1 & m2) ^ c2)

    def paths(self, h, g):
        """all composite maps of paths from h to g (list, deterministic order)"""
        key = (h, g)
        if key in self._paths:
            return self._paths[key]
        res = []
        if h == g:
            res.append((self.ALL, 0))
        else:
            for (_, head, _, f) in self.out_edges[h]:
                if head <= g:
                    for rest in self.paths(head, g):
                        res.append(self.comp(f, rest))
        self._paths[key] = res
        return res

    def img(self, phi, h):
        m, c = phi
        return frozenset(((x & m) ^ c) & self.VIS for x in self.S[h])

    def resets_in(self, tau, psi):
        return popcount(psi[0] & self.VIS & self.ALL & ~tau[0])

    def derivation(self, g, y):
        """a path from a leaf to g producing y: list of (node, word), and list of edges"""
        nd = self.circ[g]
        if nd[0] == 'leaf':
            return [(g, y)], []
        if nd[0] == 'union':
            for port, i in ((0, nd[1]), (1, nd[2])):
                if y in self.S[i]:
                    p, e = self.derivation(i, y)
                    return p + [(g, y)], e + [(i, g, port, (self.ALL, 0))]
        if nd[0] == 'cw':
            m, c = nd[2]
            for x in sorted(self.S[nd[1]]):
                if (x & m) ^ c == y:
                    p, e = self.derivation(nd[1], x)
                    return p + [(g, y)], e + [(nd[1], g, 0, nd[2])]
        raise RuntimeError


class Prover:
    def __init__(self, P, a):
        self.P, self.a = P, a
        self.ref_light = {}   # (g, psi, h) -> reference path with <= a resets and alive
        self.ref_exact = {}   # (g, psi, h) -> reference path with exactly a resets and alive
        self.tails_checked = set()
        self.stats = dict(tails_pairs=0, swaps=0, caseA=0, caseA0=0, caseB=0, caseB2=0,
                          maxdepth=0, flips_on_live=0)

    def phi(self, psi, tau):
        return AWP.comp(tau, psi)

    def check_tails(self, g, psi):
        key = (g, psi)
        if key in self.tails_checked:
            return
        self.tails_checked.add(key)
        P, a = self.P, self.a
        for h in range(g + 1):
            light = [t for t in P.paths(h, g) if P.resets_in(t, psi) <= a]
            maps = [self.phi(psi, t) for t in light]
            for i1 in range(len(maps)):
                for i2 in range(i1 + 1, len(maps)):
                    f1, f2 = maps[i1], maps[i2]
                    self.stats['tails_pairs'] += 1
                    I1, I2 = P.img(f1, h), P.img(f2, h)
                    if len(I1) == 1 and len(I2) == 1:
                        continue
                    assert I1 == I2, ("tails: images differ", g, psi, h)
                    same = all(((x & f1[0]) ^ f1[1]) & P.VIS == ((x & f2[0]) ^ f2[1]) & P.VIS
                               for x in P.S[h])
                    if not same:
                        assert len(I1) == 2, "tails: not pointwise equal with |Img|>=3"
                        self.stats['swaps'] += 1

    def ref(self, table, g, psi, h, exact):
        key = (g, psi, h)
        if key not in table:
            table[key] = None
            for t in self.P.paths(h, g):
                r = self.P.resets_in(t, psi)
                if (r == self.a if exact else r <= self.a) and len(self.P.img(self.phi(psi, t), h)) >= 2:
                    table[key] = t
                    break
        return table[key]

    def certify(self, g, psi, y, depth=0):
        P, a = self.P, self.a
        self.stats['maxdepth'] = max(self.stats['maxdepth'], depth)
        self.check_tails(g, psi)
        M = ((y & psi[0]) ^ psi[1]) & P.VIS
        nodes, edges = P.derivation(g, y)
        k = len(nodes) - 1
        tau = [None] * (k + 1)
        tau[k] = (P.ALL, 0)
        for j in range(k, 0, -1):
            tau[j - 1] = AWP.comp(edges[j - 1][3], tau[j])
        r = [P.resets_in(tau[j], psi) for j in range(k + 1)]
        imgs = [P.img(self.phi(psi, tau[j]), nodes[j][0]) for j in range(k + 1)]
        alive = [len(I) >= 2 for I in imgs]
        for j in range(1, k + 1):
            assert imgs[j - 1] <= imgs[j], "images not nested"
            assert r[j - 1] <= r[j] + 1, "more than one reset per step"
        assert alive[k] and M in imgs[k]
        j0 = min(j for j in range(k + 1) if alive[j])
        assert all(alive[j] for j in range(j0, k + 1)), "alive not upward closed"
        for j in range(j0, k + 1):   # flips on live part of the path (to see that they occur)
            m, c = edges[j - 1][3] if j >= 1 else (P.ALL, 0)
            if j >= 1 and c & m & psi[0] & P.VIS:
                self.stats['flips_on_live'] += 1
                break
        if r[j0] <= a:
            h = nodes[j0][0]
            ref = self.ref(self.ref_light, g, psi, h, exact=False)
            assert ref is not None
            Iref = P.img(self.phi(psi, ref), h)
            assert Iref == imgs[j0]
            if j0 == 0:
                assert len(Iref) == 2, "alive leaf with image of size != 2"
                self.stats['caseA0'] += 1
                return ('A0', h, sorted(Iref).index(M))
            u = nodes[j0 - 1][0]
            e = edges[j0 - 1]
            w = min(P.S[u])
            z = (w & e[3][0]) ^ e[3][1]
            f = self.phi(psi, tau[j0])
            assert ((z & f[0]) ^ f[1]) & P.VIS == M, "dead predecessor: word not determined by edge"
            fr = self.phi(psi, ref)
            val = ((z & fr[0]) ^ fr[1]) & P.VIS
            self.stats['caseA'] += 1
            if val == M:
                return ('A', (e[0], e[1], e[2]), 0)
            assert len(Iref) == 2
            return ('A', (e[0], e[1], e[2]), 1)
        # case B
        js = [j for j in range(j0, k + 1) if r[j] == a]
        assert js, "no level with exactly a resets"
        j = max(js)
        h = nodes[j][0]
        ref = self.ref(self.ref_exact, g, psi, h, exact=True)
        assert ref is not None
        fr = self.phi(psi, ref)
        Iref = P.img(fr, h)
        assert Iref == imgs[j]
        if len(Iref) == 2:
            self.stats['caseB2'] += 1
            return ('B2', h, sorted(Iref).index(M))
        f = self.phi(psi, tau[j])
        yj = nodes[j][1]
        assert all(((x & f[0]) ^ f[1]) & P.VIS == ((x & fr[0]) ^ fr[1]) & P.VIS for x in P.S[h])
        self.stats['caseB'] += 1
        return ('B', h, self.certify(h, fr, yj, depth + 1))

    def decode(self, g, psi, cert):
        P = self.P
        kind = cert[0]
        if kind == 'A0':
            ref = self.ref_light[(g, psi, cert[1])]
            return sorted(P.img(self.phi(psi, ref), cert[1]))[cert[2]]
        if kind == 'A':
            u, h, port = cert[1]
            nd = P.circ[h]
            emap = nd[2] if nd[0] == 'cw' else (P.ALL, 0)
            w = min(P.S[u])
            z = (w & emap[0]) ^ emap[1]
            ref = self.ref_light[(g, psi, h)]
            fr = self.phi(psi, ref)
            val = ((z & fr[0]) ^ fr[1]) & P.VIS
            if cert[2] == 0:
                return val
            other = P.img(fr, h) - {val}
            assert len(other) == 1
            return next(iter(other))
        if kind == 'B2':
            ref = self.ref_exact[(g, psi, cert[1])]
            return sorted(P.img(self.phi(psi, ref), cert[1]))[cert[2]]
        if kind == 'B':
            ref = self.ref_exact[(g, psi, cert[1])]
            return self.decode(cert[1], self.phi(psi, ref), cert[2])
        raise ValueError


def bound(s, N, a):
    q = -(-N // a)
    return 4 * s * sum(s ** i for i in range(q))


def main():
    rng = random.Random(2026)
    total = dict(programs=0, words=0, tails_pairs=0, swaps=0, caseA=0, caseA0=0, caseB=0,
                 caseB2=0, maxdepth=0, flips_on_live=0, a2=0, maxT=0)
    tries = 0
    while total['programs'] < 1500 and tries < 3_000_000:
        tries += 1
        N = rng.choice([5, 6, 7, 8])
        n = N + rng.choice([0, 0, 1, 2])
        circ = random_awp(n, N, rng.randrange(6, 15), rng)
        P = AWP(circ, n, N)
        T = frozenset(proj(x, N) for x in P.S[-1])
        if len(T) < 3:
            continue
        d = sidon_distance(T)
        if d < 3:
            continue
        a = -(-d // 2) - 1
        total['programs'] += 1
        total['a2'] += (a >= 2)
        total['maxT'] = max(total['maxT'], len(T))
        pr = Prover(P, a)
        out = len(circ) - 1
        psi = (P.ALL, 0)
        certs = {}
        for y in sorted(P.S[-1]):
            M = proj(y, N)
            if M in certs:
                continue
            c = pr.certify(out, psi, y)
            assert pr.decode(out, psi, c) == M, "decoding failed"
            certs[M] = c
        assert len(certs) == len(T)
        assert len(set(map(repr, certs.values()))) == len(T)
        assert len(T) <= bound(len(circ), N, a)
        total['words'] += len(T)
        for key in ('tails_pairs', 'swaps', 'caseA', 'caseA0', 'caseB', 'caseB2', 'flips_on_live'):
            total[key] += pr.stats[key]
        total['maxdepth'] = max(total['maxdepth'], pr.stats['maxdepth'])
    print(f"random programs generated: {tries}; kept (Sidon output of distance >=3, |T|>=3): "
          f"{total['programs']} (with a>=2: {total['a2']}); largest |T| = {total['maxT']}")
    print(f"words certified and decoded: {total['words']}; pairs of light paths checked in the "
          f"four-word lemma: {total['tails_pairs']} (exchanges seen: {total['swaps']})")
    print(f"case A: {total['caseA']}, case A at an alive leaf: {total['caseA0']}, case B2: "
          f"{total['caseB2']}, case B (recursion): {total['caseB']}, max recursion depth "
          f"{total['maxdepth']}; paths with a flip on the live part: {total['flips_on_live']}")
    print("ALL PASS")


if __name__ == '__main__':
    main()
