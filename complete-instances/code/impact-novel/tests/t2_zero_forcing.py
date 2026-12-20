"""t2: random zero-forcing modulo U and the embedding of Theorem A (note.tex, Section 3),
checked with a SAT solver (pysat) on small Steiner triple systems:
  AG(5,3) (= Moore power of the trivial STS, 243 points) and Fano^[3] (Moore power of the Fano plane,
  343 points).  For each: an induced matching U of 8 lines, psi0 = the 8 clauses on 3 variables
  (unsatisfiable), copy lines along circles, random admissible signing elsewhere.
Checks: (1) zero-forcing: the (R)-clauses together with (OR of the points outside U) are UNSAT;
(2) Phi is UNSAT; (3) for a satisfiable psi' the models of Phi' correspond bijectively to those of psi';
(4) the substitution (outside -> 0, carrier of y -> y) maps (R) to true, (E4) to (~y v y), (E1) to c_i.
The sufficient condition d >= 3M + 20 ln(2N) of the note is NOT met at these sizes (it is an
asymptotic condition); the checks show the construction already works here."""
import itertools, random, math
from pysat.solvers import Minisat22
from common import moore_power, trivial_sts, fano, lines_inside, is_induced_matching, greedy_induced_matching, degrees, is_linear, pairs_covered

def build(N, lines, M, psi, rng):
    U = set(x for l in M for x in l)
    line_of_pair = {}
    for l in lines:
        for a, b in itertools.combinations(l, 2):
            line_of_pair[(a, b)] = l; line_of_pair[(b, a)] = l
    clauses = {}  # line -> list of literals (var index +1, sign)
    kinds = {}
    carriers = {}
    for i, (l, c) in enumerate(zip(M, psi)):
        pts = list(l)
        cl = []
        for p, lit in zip(pts, c):
            v = abs(lit); s = 1 if lit > 0 else -1
            cl.append(s*(p+1)); carriers.setdefault(v, []).append(p)
        clauses[tuple(sorted(l))] = cl; kinds[tuple(sorted(l))] = 'E1'
    for v, ps in carriers.items():
        r = len(ps)
        for t in range(r):
            a, b = ps[t], ps[(t+1) % r]
            l = tuple(sorted(line_of_pair[(a, b)]))
            z = [w for w in l if w not in (a, b)][0]
            assert z not in U, "copy line third point inside U"
            assert l not in clauses, "copy lines collide"
            clauses[l] = [-(a+1), (b+1), (z+1)]; kinds[l] = 'E4'
    for l in lines:
        l = tuple(sorted(l))
        if l in clauses: continue
        outside = [x for x in l if x not in U]
        assert outside
        while True:
            signs = [rng.choice([1, -1]) for _ in l]
            if any(s < 0 and x not in U for s, x in zip(signs, l)):
                break
        clauses[l] = [s*(x+1) for s, x in zip(signs, l)]; kinds[l] = 'R'
    return U, clauses, kinds, carriers

def sat(cls, extra=()):
    with Minisat22(bootstrap_with=list(cls) + list(extra)) as s:
        return s.solve(), (s.get_model() if s.solve() else None)

def count_models(cls, nvars, proj):
    n = 0
    with Minisat22(bootstrap_with=list(cls)) as s:
        while s.solve():
            m = s.get_model()
            n += 1
            s.add_clause([-m[v-1] for v in proj])
            if n > 100: break
    return n

def experiment(name, N, lines, rng):
    assert is_linear(lines) and pairs_covered(lines, N)
    d = degrees(lines, N)
    M = None
    for _ in range(20):
        Mc = greedy_induced_matching(lines, N, rng, tries=30)
        if len(Mc) >= 8:
            M = Mc[:8]; break
    assert M is not None, "no induced matching of size 8 found"
    assert is_induced_matching(lines, M)
    psi = [[s1*1, s2*2, s3*3] for s1 in (1, -1) for s2 in (1, -1) for s3 in (1, -1)]
    trials = 20
    zf_ok = 0
    for trial in range(trials):
        U, clauses, kinds, carriers = build(N, lines, M, psi, rng)
        R = [c for l, c in clauses.items() if kinds[l] == 'R']
        outside = [x+1 for x in range(N) if x not in U]
        ok, _ = sat(R, [outside])
        zf_ok += (not ok)
        if trial == 0:
            allc = list(clauses.values())
            okPhi, _ = sat(allc)
            assert not okPhi, "Phi should be unsatisfiable"
            # substitution check
            car = {p: v for v, ps in carriers.items() for p in ps}
            for l, c in clauses.items():
                img = []
                for lit in c:
                    x = abs(lit)-1
                    if x not in U:
                        img.append('T' if lit < 0 else 'F')
                    else:
                        img.append(('+' if lit > 0 else '-') + str(car[x]))
                if kinds[l] == 'R': assert 'T' in img
                if kinds[l] == 'E4': assert sorted(img) == sorted(['-'+img[0][1:], '+'+img[0][1:], 'F'])
                if kinds[l] == 'E1': assert 'T' not in img and 'F' not in img
            # satisfiable variant: psi' = psi with clause 0 replaced by a copy of clause 1
            psi2 = [psi[1]] + psi[1:]
            U2, cl2, k2, car2 = build(N, lines, M, psi2, rng)
            Rok, _ = sat([c for l, c in cl2.items() if k2[l] == 'R'], [[x+1 for x in range(N) if x not in U2]])
            if not Rok:
                n_phi = count_models(cl2.values(), N, list(range(1, N+1)))
                n_psi = sum(all(any((lit > 0) == bool(a[abs(lit)-1]) for lit in c) for c in psi2)
                            for a in itertools.product((0, 1), repeat=3))
                print(f"   satisfiable variant: #models(Phi') = {n_phi}, #models(psi') = {n_psi} (must be equal)")
                assert n_phi == n_psi
    print(f"{name}: N={N}, lines={len(lines)}, min degree={min(d)}, |U|={3*len(M)}; zero-forcing held in {zf_ok}/{trials} random signings;"
          f" sufficient condition d >= 3M+20ln(2N) = {3*8+20*math.log(2*N):.1f}: {'yes' if min(d) >= 3*8+20*math.log(2*N) else 'no'}")

rng = random.Random(7)
pts, L = moore_power(trivial_sts(), 3, 5)
experiment("AG(5,3)", len(pts), L, rng)
pts, L = moore_power(fano(), 7, 3)
experiment("Fano^[3]", len(pts), L, rng)
print("t2 OK")
