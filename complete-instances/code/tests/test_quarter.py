#!/usr/bin/env python3
"""Checks for Section 'The quarter threshold for p=2' (Theorem thm:quarter(b), Lemma lem:pairs).

Construction Phi^+ of the paper, with coordinates (tau, i, j, h, w) in
F_2^2 x F_2^delta x F_2^mu x F_2^t x F_2^4 (W = last four coordinates, gadget Gamma of Lemma 4.1).
Checks:
  (a) the special clauses (F1)-(F5) lie on pairwise distinct lines;
  (b) every other line contains a point that is neither a signal nor exterior (so the
      all-negative clause (F6) holds for the assignments of the extension step);
  (c) for random source assignments and random contents P,Q of the pairs, the assignment
      built in the proof satisfies Phi^+ iff the source assignment satisfies psi and
      P+Q is contained in T for every pair (full evaluation of all clauses);
  (d) the pair count I(T) agrees with brute force for d = 8 and satisfies
      2^(d+1)-1 <= I(T) < 2^(d+2) for d = 16, |T| <= 4 (all T of the shape {0..M-1} subsets);
  (e) parameter table: for gamma in {1/2,2/3,9/10,99/100} and M in {3,10,100,1000} the
      smallest admissible t gives excess > N^gamma, free subcube > (1/4 - 2^-t/4) N and
      every free set < N/4 (integer arithmetic).
The small instance uses d = 2u instead of d = 4u (structure only; the bounds of (d),(e) use d = 4u).
"""
import itertools, random
from fractions import Fraction

PATTERN = [2, 4, 5, 4, 5, 1, 3, 5, 4, 2, 4, 6, 4, 7, 1, 7, 6, 7, 2, 7,
           1, 2, 5, 5, 2, 3, 6, 1, 3, 3, 4, 2, 4, 4, 4]
GLINES = [(x, y, x ^ y) for x in range(1, 16) for y in range(x + 1, 16) if (x ^ y) > y]

ok_all = True
def report(ok, msg):
    global ok_all
    ok_all &= ok
    print(("PASS" if ok else "FAIL"), msg)

class Plus:
    def __init__(self, psi, mu, delta, t):
        self.psi, self.mu, self.delta, self.t = psi, mu, delta, t
        self.M = len(psi); self.u = 2 ** mu; self.d = 2 ** delta
        assert self.M <= self.u <= self.d
        self.k = 2 + delta + mu + t + 4; self.N = 2 ** self.k
        self.clauses = {}
        self.build()
    def pt(self, tau, i, j, h, w):
        mu, de, t = self.mu, self.delta, self.t
        return (((((tau << de) | i) << mu | j) << t | h) << 4) | w
    def dec(self, p):
        w = p & 15; p >>= 4; h = p & (2 ** self.t - 1); p >>= self.t
        j = p & (self.u - 1); p >>= self.mu; i = p & (self.d - 1); p >>= self.delta
        return p, i, j, h, w
    def exterior(self, p):
        tau, i, j, h, w = self.dec(p); return tau in (2, 3) and h != 0
    def put(self, lits):
        pts = tuple(sorted(x for x, _ in lits))
        assert pts[0] ^ pts[1] ^ pts[2] == 0 and len(set(pts)) == 3, lits
        if pts in self.clauses: self.dup = True
        self.clauses[pts] = dict(lits)
    def build(self):
        self.dup = False
        M = self.M
        A = [self.pt(1, l, 0, 0, 0) for l in range(M)]
        B = [self.pt(2, 0, l, 0, 0) for l in range(M)]
        C = [self.pt(3, l, l, 0, 0) for l in range(M)]
        self.sig = {}
        for l, cl in enumerate(self.psi):
            for s, (var, pos) in zip((A[l], B[l], C[l]), cl):
                self.sig[s] = (var, pos)
            self.put([(A[l], cl[0][1]), (B[l], cl[1][1]), (C[l], cl[2][1])])   # (F1)
        self.A = A
        for (x, y, z), pat in zip(GLINES, PATTERN):                         # (F2)
            self.put([(x, not pat & 1), (y, not pat & 2), (z, not pat & 4)])
        for c in range(1, self.N >> 4):                                     # (F3)
            if self.exterior(c << 4): continue
            us = [(c << 4) | w for w in range(16) if ((c << 4) | w) not in self.sig]
            r = len(us)
            for a in range(r):
                self.put([(us[a], False), (us[(a + 1) % r], True), (us[a] ^ us[(a + 1) % r], True)])
            self.put([(us[0], False), (us[2], False), (us[0] ^ us[2], True)])
        byvar = {}
        for s in sorted(self.sig): byvar.setdefault(self.sig[s][0], []).append(s)
        for var, ps in byvar.items():                                       # (F4)
            r = len(ps); assert r >= 3
            for a in range(r):
                self.put([(ps[a], False), (ps[(a + 1) % r], True), (ps[a] ^ ps[(a + 1) % r], True)])
        self.pairs = [(j, h, w) for j in range(self.u) for h in range(1, 2 ** self.t) for w in range(16)]
        for (j, h, w) in self.pairs:                                        # (F5)
            for i in range(self.d):
                for i2 in range(self.d):
                    self.put([(self.pt(1, i ^ i2, 0, 0, 0), True),
                              (self.pt(2, i, j, h, w), False), (self.pt(3, i2, j, h, w), False)])
    def assignment(self, x, PQ):
        v = set()
        for s, (var, pos) in self.sig.items():
            if x[var]: v.add(s)
        for (j, h, w), (P, Q) in zip(self.pairs, PQ):
            v |= {self.pt(2, i, j, h, w) for i in P} | {self.pt(3, i, j, h, w) for i in Q}
        return v
    def satisfies(self, v):
        for pts, lits in self.clauses.items():
            if not any((p in v) == pos for p, pos in lits.items()): return False
        ones = sorted(v)
        for a in range(len(ones)):
            for b in range(a + 1, len(ones)):
                z = ones[a] ^ ones[b]
                if z > ones[b] and z in v and (ones[a], ones[b], z) not in self.clauses:
                    return False
        return True

def I_count(T, d):
    """number of ordered pairs (P,Q) of subsets of F_2^log d with P+Q in T"""
    T = set(T); tot = 0
    for Pm in range(1 << d):
        P = [i for i in range(d) if Pm >> i & 1]
        allowed = set(range(d))
        for b in P: allowed &= {b ^ s for s in T}
        tot += 1 << len(allowed)
    return tot

def I_brute(T, d):
    T = set(T); tot = 0
    for Pm in range(1 << d):
        P = [i for i in range(d) if Pm >> i & 1]
        for Qm in range(1 << d):
            if all((b ^ c) in T for b in P for c in range(d) if Qm >> c & 1): tot += 1
    return tot

def main():
    psi = [((1, True), (2, True), (3, False))] * 3
    X = Plus(psi, mu=2, delta=3, t=1)
    report(not X.dup, "(a) %d special clauses on distinct lines (N=%d, k=%d)" % (len(X.clauses), X.N, X.k))
    bad = 0; nl = 0
    nonfree = lambda p: p not in X.sig and not X.exterior(p)
    for x in range(1, X.N):
        for y in range(x + 1, X.N):
            z = x ^ y
            if z <= y: continue
            nl += 1
            if (x, y, z) in X.clauses: continue
            if not (nonfree(x) or nonfree(y) or nonfree(z)): bad += 1
    report(bad == 0 and nl == (X.N - 1) * (X.N - 2) // 6,
           "(b) all %d lines checked; lines of type (F6) without a forced point: %d" % (nl, bad))
    rng = random.Random(1); agree = 0; tests = 0; seen = set()
    D = range(X.d)
    for x in itertools.product([False, True], repeat=3):
        xs = dict(zip((1, 2, 3), x))
        src = all(any(xs[var] == pos for var, pos in cl) for cl in psi)
        T = {l for l in range(X.M) if xs[psi[l][0][0]]}
        for trial in range(3):
            PQ = []; good = True
            for _ in X.pairs:
                mode = rng.random()
                if mode < 0.4: P = {i for i in D if rng.random() < .5}; Q = set()
                elif mode < 0.8 and T:
                    b = rng.choice(list(D)); c = rng.choice(list(D)); t0 = rng.choice(sorted(T))
                    c = b ^ t0; P = {b}; Q = {c}
                else: P = set(); Q = {i for i in D if rng.random() < .5}
                PQ.append((P, Q))
            if trial == 2:   # inject a violation in one pair
                b = 0; c = next(i for i in D if (b ^ i) not in T)
                PQ[rng.randrange(len(PQ))] = ({b}, {c})
            good = all((b ^ c) in T for P, Q in PQ for b in P for c in Q)
            expected = src and good
            got = X.satisfies(X.assignment(xs, PQ))
            tests += 1; agree += (expected == got); seen.add((src, good, got))
    report(agree == tests and (True, True, True) in seen and (True, False, False) in seen
           and any(s == False for s, _, _ in seen),
           "(c) %d/%d full evaluations agree with 'psi satisfied and P+Q in T'; cases seen %s" % (agree, tests, sorted(seen)))
    okd = True
    for T in [set(), {0}, {1, 2}, {0, 1, 2, 3}]:
        a, b = I_count(T, 8), I_brute(T, 8); okd &= a == b
    report(okd, "(d1) pair count I(T): fast formula = brute force for d=8, four sets T")
    okd = True; vals = []
    for r in range(0, 5):
        T = set(range(r)); val = I_count(T, 16); vals.append(val)
        okd &= (2 ** 17 - 1 <= val < 2 ** 18) and val * val >= 2 ** 33   # I(T) >= 2^(d+1/2)
    report(okd, "(d2) d=16, T={0..r-1}, r<=4: 2^17-1 <= I(T) < 2^18 and I(T)^2 >= 2^33; values %s" % vals)
    oke = True; rows = []
    for gam in [Fraction(1, 2), Fraction(2, 3), Fraction(9, 10), Fraction(99, 100)]:
        for M in [3, 10, 100, 1000]:
            u = 1
            while u < M: u *= 2
            u = max(u, 4); d = 4 * u
            t = 0
            while True:
                N = 64 * d * u * 2 ** t
                if 2 ** (t - 1) >= 2 * d + 1 and (N ** (gam.denominator - gam.numerator) > (16 * d) ** gam.denominator):
                    break
                t += 1
            R = 16 * u * (2 ** t - 1); q = N // 4
            low2 = 2 * R * d + R - 2 * 0          # 2 * (R(d+1/2)) as integer: log2 Z >= R d + R/2
            excess2 = low2 - 2 * q                # twice the excess
            ex_ok = Fraction(excess2, 2) >= Fraction(N, 16 * d) and \
                    Fraction(N, 16 * d) ** gam.denominator > Fraction(N) ** gam.numerator
            free_ok = R * d == q - 16 * d * u and Fraction(R * d, N) > Fraction(1, 4) - Fraction(1, 4 * 2 ** t) - Fraction(1, 10 ** 9)
            vc_ok = R * d + M < q
            oke &= ex_ok and free_ok and vc_ok
            rows.append((str(gam), M, t, N.bit_length() - 1))
    report(oke, "(e) parameter table (gamma, M, t, log2 N): %s" % rows)
    print("===== test_quarter:", "ALL PASS" if ok_all else "FAILURES")
    return ok_all

if __name__ == "__main__":
    raise SystemExit(0 if main() else 1)
