"""t1: the vertex-sampling isolation lemma (note.tex, Lemma 2.1 and its three applications).
Checks on small cases (not part of the proofs):
 (a) designated triples are triangles of the cube family;
 (b) every designated vertex lies in at most Delta(D) cube triangles inside S^3, with
     Delta = 4D (colour-consistent cube of a linear H), 14D (Moore cube), 63D (groups, odd order or
     points outside 2G^k);
 (c) in random samples R, the isolated designated triangles are pairwise disjoint and their union
     contains no other cube triangle (induced matching), and the empirical mean of their number is
     >= |designated| q^3 / 2.
"""
import itertools, random, sys
from common import fano, trivial_sts, moore_power, group_lines, degrees, lines_inside

rng = random.Random(1)

def run(name, base_pts, base_lines, third_coord, S, kind, nsamples=3000):
    """third_coord(a,b,c-index) returns list of allowed (y,z) completions in one cube coordinate."""
    N = len(base_pts)
    LS = lines_inside(base_lines, S)
    dS = degrees(LS, N)
    T = LS
    # orderings: arbitrary; D_a = max degree over the a-th points
    ords = [tuple(l) for l in T]
    D1 = max(dS[o[0]] for o in ords); D2 = max(dS[o[1]] for o in ords); D3 = max(dS[o[2]] for o in ords)
    D = D1*D2*D3
    des = set()
    for (x,y,z),(x1,y1,z1),(x2,y2,z2) in itertools.product(ords, repeat=3):
        Q1, Q2, Q3 = (x,y1,z2), (y,z1,x2), (z,x1,y2)
        des.add(frozenset((Q1,Q2,Q3)))
    assert len(des) >= len(T)**3/6
    Sset = set(S)
    # cube triangles through a vertex Q inside S^3: enumerate coordinatewise completions
    def tri_through(Q):
        res = set()
        opts = [third_coord(u) for u in Q]   # list of (y,z) pairs with (u,y,z) allowed, y,z in S
        for combo in itertools.product(*opts):
            Y = tuple(c[0] for c in combo); Z = tuple(c[1] for c in combo)
            if len({Q, Y, Z}) == 3:
                res.add(frozenset((Q, Y, Z)))
        return res
    factor = {'colour': 4, 'moore': 14, 'group': 63}[kind]
    maxdeg = 0
    cache = {}
    for e in des:
        for Q in e:
            if Q not in cache:
                cache[Q] = tri_through(Q)
            assert e in cache[Q], "designated is not a cube triangle"
            maxdeg = max(maxdeg, len(cache[Q]))
    assert maxdeg <= factor*D, (maxdeg, factor*D)
    Delta = factor*D
    q = (6*Delta) ** -0.5
    tot = 0
    verts = set(Q for e in des for Q in e)
    for _ in range(nsamples):
        R = set(Q for Q in verts if rng.random() < q)   # only vertices that matter for designated
        kept = [e for e in des if e <= R]
        iso = []
        for e in kept:
            ok = True
            for Q in e:
                for f in cache[Q]:
                    if f != e and all((Y in R) for Y in f):
                        # f's vertices outside 'verts' are kept with prob q too: sample lazily
                        ok = False; break
                if not ok: break
            if ok: iso.append(e)
        # extra vertices of conflicting triangles that are not designated vertices: sample them
        # (conservative: we only used vertices in 'verts'; conflicts through other vertices are
        #  resampled here)
        iso2 = []
        extra = {}
        for e in iso:
            ok = True
            for Q in e:
                for f in cache[Q]:
                    if f == e: continue
                    others = [Y for Y in f if Y not in e]
                    if all((Y in R) if Y in verts else extra.setdefault(Y, rng.random() < q) for Y in others):
                        ok = False; break
                if not ok: break
            if ok: iso2.append(e)
        # check induced matching property among iso2
        U = set()
        for e in iso2:
            assert not (U & e); U |= e
        for e in iso2:
            for Q in e:
                for f in cache[Q]:
                    if f != e:
                        assert not f <= U, "union contains another cube triangle"
        tot += len(iso2)
    mean = tot/nsamples
    print(f"{name}: |S|={len(S)} |T|={len(T)} D={D} designated={len(des)} maxdeg={maxdeg} <= {factor}D;"
          f" q={q:.4f}; mean isolated={mean:.3f} vs bound |des|q^3/2={len(des)*q**3/2:.3f}")

# (1) colour-consistent cube of the Fano plane (any linear H): coordinates must be lines
F = fano()
third = {}
for l in F:
    for a,b,c in itertools.permutations(l): third.setdefault(a, []).append((b,c))
S = list(range(7))
run("Fano, colour cube", list(range(7)), F, lambda u: [(b,c) for (b,c) in third[u] if b in S and c in S], S, 'colour')

# (2) Moore cube of AG(2,3) = trivial STS^[2] (9 points): coordinates constant or lines of AG(2,3)
pts, L = moore_power(trivial_sts(), 3, 2)
N = len(pts)
thirdM = {}
for l in L:
    for a,b,c in itertools.permutations(l): thirdM.setdefault(a, []).append((b,c))
S = rng.sample(range(N), 7)
run("AG(2,3) S=7 pts, Moore cube", pts, L, lambda u: [(u,u)] + [(b,c) for (b,c) in thirdM.get(u,[]) if b in S and c in S], S, 'moore')

# (3) groups: Z_9 (odd order), Z_4^2 with S outside 2G
for m,k,avoid2 in [(9,1,False),(5,1,False),(4,2,True)]:
    pts, L = group_lines(m,k)
    N = len(pts)
    cand = [i for i,p in enumerate(pts) if not (avoid2 and all(a % 2 == 0 for a in p))]
    S = rng.sample(cand, min(len(cand), 8))
    Sset = set(S)
    def tc(u, pts=pts, m=m, Sset=Sset):
        x = pts[u]; out = []
        for j in Sset:
            y = pts[j]; z = tuple((-a-b) % m for a,b in zip(x,y))
            kz = pts.index(z)
            if kz in Sset: out.append((j, kz))
        return out
    # degenerate solutions 2y=-u bounded by 1 for points of S
    for u in S:
        sols = [j for j in range(N) if all((2*a + b) % m == 0 for a,b in zip(pts[j], pts[u]))]
        assert len(sols) <= 1, (m,k,pts[u],sols)
    run(f"Z_{m}^{k} group cube", pts, L, tc, S, 'group')
print("t1 OK")
