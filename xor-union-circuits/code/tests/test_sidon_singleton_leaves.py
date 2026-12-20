# Check of rem:sidon-singleton: for a C4-free bipartite graph E in [q]x[r] the set
# T_E = { 1_i + 1_{q+j} : (i,j) in E } is a Sidon set, and it is produced by a (cup,xor)-circuit with
# singleton leaves and |E| + q + 2r - 1 nodes.  For the incidence graph of PG(2,p) this is
# (1 + 3/(p+1))|T| - 1 < 2|T| - 1 as soon as p >= 3.
# Also checks the Sidon property on random C4-free graphs and that a 4-cycle destroys it.
import itertools, random

def pg2(p):
    pts = []
    for v in itertools.product(range(p), repeat=3):
        if any(v):
            k = next(x for x in v if x)          # normalise first nonzero coordinate to 1
            inv = pow(k, -1, p)
            w = tuple((x * inv) % p for x in v)
            if w not in pts: pts.append(w)
    E = [(i, j) for i, P in enumerate(pts) for j, Lr in enumerate(pts)
         if sum(a * b for a, b in zip(P, Lr)) % p == 0]
    return len(pts), len(pts), E

def has_c4(E):
    nb = {}
    for i, j in E: nb.setdefault(j, set()).add(i)
    js = list(nb)
    return any(len(nb[a] & nb[b]) >= 2 for a, b in itertools.combinations(js, 2))

def is_sidon(T):
    T = list(T); seen = set()
    for x, y in itertools.combinations(T, 2):
        z = x ^ y
        if z in seen: return False
        seen.add(z)
    return True

def circuit(q, r, E):
    """Evaluates the circuit node by node; returns (produced set, number of nodes)."""
    nodes = 0
    nb = {}
    for i, j in E: nb.setdefault(j, []).append(i)
    used_left = sorted({i for i, _ in E})
    leafL = {i: {1 << i} for i in used_left}; nodes += len(used_left)
    out = None
    for j in sorted(nb):
        leafR = {1 << (q + j)}; nodes += 1
        U = None
        for i in nb[j]:
            if U is None: U = leafL[i]
            else: U = U | leafL[i]; nodes += 1          # union node
        S = {a ^ b for a in U for b in leafR}; nodes += 1  # xor node
        if out is None: out = S
        else: out = out | S; nodes += 1                # union node
    return out, nodes

for p in (2, 3, 5, 7):
    q, r, E = pg2(p)
    assert not has_c4(E)
    T = {(1 << i) ^ (1 << (q + j)) for i, j in E}
    S, nodes = circuit(q, r, E)
    assert S == T and len(T) == len(E) == (p + 1) * (p * p + p + 1)
    assert is_sidon(T)
    assert nodes == len(E) + q + 2 * r - 1
    print(f'PG(2,{p}): q=r={q}, |T|={len(T)}, Sidon=True, circuit with singleton leaves: {nodes} nodes;'
          f' 2|T|-1={2*len(T)-1}; lower bound 2ceil(|T|/2)-1={2*((len(T)+1)//2)-1};'
          f' ratio nodes/|T|={nodes/len(T):.3f}')

random.seed(1)
cnt = 0
for trial in range(2000):
    q, r = random.randint(2, 7), random.randint(2, 7)
    E = []
    cand = [(i, j) for i in range(q) for j in range(r)]; random.shuffle(cand)
    for e in cand:
        if not has_c4(E + [e]) and random.random() < 0.8: E.append(e)
    T = {(1 << i) ^ (1 << (q + j)) for i, j in E}
    assert len(T) == len(E) and is_sidon(T)
    if E:
        S, nodes = circuit(q, r, E); assert S == T
        assert nodes <= len(E) + q + 2 * r - 1
    cnt += 1
print('random C4-free graphs checked:', cnt)
# a 4-cycle gives a non-Sidon set
E = [(0, 0), (0, 1), (1, 0), (1, 1)]
print('4-cycle Sidon?', is_sidon({(1 << i) ^ (1 << (2 + j)) for i, j in E}))
print('ALL CHECKS PASSED')
