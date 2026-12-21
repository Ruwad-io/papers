# Tests of prop:ES, lem:pluck and the approximation step on small cases (exact arithmetic except T4).
# Tests, not proofs. Comments inside are in French.
import itertools, math, random, json
from fractions import Fraction as Fr

random.seed(20261218)
OUT = {}

# ---------- outils ----------
def nu(n, adj):  # adj[i] = masque des voisins de la ligne i ; couplage maximum (Kuhn)
    match = [-1] * n
    def aug(i, seen):
        m = adj[i]
        j = 0
        while m:
            if m & 1 and not seen[j]:
                seen[j] = True
                if match[j] < 0 or aug(match[j], seen):
                    match[j] = i
                    return True
            m >>= 1; j += 1
        return False
    return sum(aug(i, [False] * n) for i in range(n))

# ---------- T1 : Proposition ES ----------
def es_F(n, k, x):  # x[i][j] in {0,1} ; DP monotone de la preuve
    def has(dec):
        Q_prev = None
        for s in range(1, k + 1):
            I = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    jj = (n - 1 - j) if dec else j
                    if not x[i][jj]:
                        continue
                    if s == 1:
                        I[i][j] = 1
                    elif i > 0 and j > 0 and Q_prev[i - 1][j - 1]:
                        I[i][j] = 1
            Q = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    Q[i][j] = I[i][j] or (i > 0 and Q[i - 1][j]) or (j > 0 and Q[i][j - 1])
            Q_prev = Q
        return bool(Q_prev[n - 1][n - 1])
    return has(False) or has(True)

def t1():
    res = {}
    for n in (2, 3, 4, 5, 6, 9):
        k = math.isqrt(n - 1) + 1  # ceil(sqrt(n))
        if n <= 4:
            graphs = range(1 << (n * n)); mode = "exhaustif"
        else:
            graphs = [random.getrandbits(n * n) & random.getrandbits(n * n) if random.random() < .5
                      else random.getrandbits(n * n) for _ in range(4000)]
            # plus : tous les CP si n <= 6, sinon 3000 CP aleatoires, seuls et avec aretes en plus
            perms = list(itertools.permutations(range(n))) if n <= 6 else \
                [tuple(random.sample(range(n), n)) for _ in range(3000)]
            for p in perms:
                g = 0
                for i in range(n):
                    g |= 1 << (i * n + p[i])
                graphs.append(g)
            mode = "tirages + CP"
        bad = 0; npos = 0; nneg = 0; cnt = 0
        for g in graphs:
            cnt += 1
            x = [[(g >> (i * n + j)) & 1 for j in range(n)] for i in range(n)]
            adj = [(g >> (i * n)) & ((1 << n) - 1) for i in range(n)]
            v = nu(n, adj); F = es_F(n, k, x)
            if v == n:
                npos += 1; bad += (not F)
            if v < k:
                nneg += 1; bad += F
        res[n] = dict(k=k, mode=mode, graphes=cnt, positifs=npos, negatifs=nneg, violations=bad)
    # monotonie exhaustive n = 3
    n = 3; k = 2; vals = {}
    for g in range(1 << 9):
        vals[g] = es_F(n, k, [[(g >> (i * n + j)) & 1 for j in range(n)] for i in range(n)])
    mono_bad = sum(1 for g in range(1 << 9) for b in range(9) if not (g >> b) & 1 and vals[g] and not vals[g | (1 << b)])
    res["monotonie_n3_violations"] = mono_bad
    return res

# ---------- mesure mu exacte sur les (S,T) ----------
def all_ST(n, q):
    p = 1 - q
    out = []
    for S in range(1 << n):
        for T in range(1 << n):
            c = bin(S).count("1") + bin(T).count("1")
            out.append((S, T, p ** c * q ** (2 * n - c)))
    return out

def accepts_ST(E, S, T):  # terme E (frozenset d'aretes (i,j)) accepte par N(S,T)
    return all(not ((S >> i) & 1 and (T >> j) & 1) for (i, j) in E)

# ---------- T2 : Lemme G1 (epluchage) ----------
def t2():
    res = []
    for (n, r, q) in ((5, 2, Fr(1, 4)), (6, 2, Fr(1, 8)), (6, 3, Fr(1, 4)), (6, 3, Fr(1, 2))):
        ST = all_ST(n, q)
        worst = Fr(0); nconf = 0; viol = 0
        for _ in range(60):
            # coeur W, couplage Z dans W, petales disjoints
            left = list(range(n)); right = list(range(n))
            random.shuffle(left); random.shuffle(right)
            zsize = random.randint(0, r - 1)
            Z = frozenset((left[a], right[a]) for a in range(zsize))
            usedL = zsize; usedR = zsize
            # sommets de W non couverts par Z (partenaire hors de W)
            wl = random.randint(0, 1); wr = random.randint(0, 1)
            WL = left[usedL:usedL + wl]; usedL += wl
            WR = right[usedR:usedR + wr]; usedR += wr
            Es = []
            while True:
                room = r - zsize
                d = random.randint(1, room) if room >= 1 else 0
                # aretes de D_i : d'abord celles qui partent des sommets libres de W, puis internes au petale
                need_from_W = len(WL) + len(WR)
                if need_from_W > room:
                    break
                d = max(d, need_from_W)
                nl = d - len(WL); nr = d - len(WR)  # sommets de petale necessaires a gauche / a droite
                # aretes : WL[a]-petaleR, petaleL-WR[b], et internes
                internal = d - need_from_W
                needL = len(WR) + internal; needR = len(WL) + internal
                if usedL + needL > n or usedR + needR > n:
                    break
                PL = left[usedL:usedL + needL]; usedL += needL
                PR = right[usedR:usedR + needR]; usedR += needR
                D = set()
                for a, w in enumerate(WL):
                    D.add((w, PR[a]))
                for b, w in enumerate(WR):
                    D.add((PL[b], w))
                for c in range(internal):
                    D.add((PL[len(WR) + c], PR[len(WL) + c]))
                Es.append(frozenset(Z | D))
                if len(Es) >= 4:
                    break
            l = len(Es)
            if l < 2:
                continue
            nconf += 1
            err = sum(w for (S, T, w) in ST if accepts_ST(Z, S, T) and not any(accepts_ST(E, S, T) for E in Es))
            bound = (1 - q ** r) ** l
            worst = max(worst, err / bound)
            viol += err > bound
            assert bound <= math.exp(-l * float(q) ** r) + 1e-15
        res.append(dict(n=n, r=r, q=str(q), configurations=nconf, violations=viol, pire_rapport=float(worst)))
    return res

# ---------- T3 : procedure d'approximation complete ----------
def vset(E):
    return frozenset([("L", i) for (i, j) in E] + [("R", j) for (i, j) in E])

def is_matching(E):
    return len({i for i, j in E}) == len(E) and len({j for i, j in E}) == len(E)

def find_pluck(terms, l):
    # cherche l termes d'ensembles de sommets distincts, tournesol de coeur W, memes aretes internes a W
    T = list(terms)
    for comb in itertools.combinations(range(len(T)), l):
        Xs = [vset(T[c]) for c in comb]
        if len(set(Xs)) < l:
            continue
        W = Xs[0] & Xs[1]
        if any(Xs[a] & Xs[b] != W for a in range(l) for b in range(a + 1, l)):
            continue
        Zs = [frozenset(e for e in T[c] if ("L", e[0]) in W and ("R", e[1]) in W) for c in comb]
        if len(set(Zs)) == 1:
            return [T[c] for c in comb], Zs[0]
    return None

def t3():
    n, r, l, q, m0 = 4, 2, 2, Fr(1, 4), 5
    ST = all_ST(n, q)
    PMs = [frozenset((i, p[i]) for i in range(n)) for p in itertools.permutations(range(n))]
    pos_unit = Fr(math.factorial(n - r - 1), math.factorial(n))
    neg_unit = (1 - q ** r) ** l
    stats = dict(circuits=0, portes=0, epluchages=0, suppressions=0, viol_pos=0, viol_neg=0, viol_G2=0,
                 viol_croissance=0, viol_terme_final=0)
    edges = [(i, j) for i in range(n) for j in range(n)]
    def ev(terms, graph_accepts):
        return any(graph_accepts(E) for E in terms)
    for _ in range(120):
        stats["circuits"] += 1
        gates = [("in", e) for e in edges]
        for _g in range(40):
            a = random.randrange(len(gates)); b = random.randrange(len(gates))
            gates.append((random.choice(("and", "or", "or")), a, b))
        approx = []; exact_pm = []; exact_st = []
        errpos = []; errneg = []
        for g in gates:
            if g[0] == "in":
                approx.append({frozenset([g[1]])})
                exact_pm.append([g[1] in P for P in PMs])
                exact_st.append([accepts_ST([g[1]], S, T) for (S, T, w) in ST])
                errpos.append(set()); errneg.append(set()); continue
            op, a, b = g
            stats["portes"] += 1
            A, B = approx[a], approx[b]
            if op == "or":
                raw = set(A) | set(B); dropped = 0
                exact_pm.append([x or y for x, y in zip(exact_pm[a], exact_pm[b])])
                exact_st.append([x or y for x, y in zip(exact_st[a], exact_st[b])])
            else:
                pairs = {E | E2 for E in A for E2 in B}
                raw0 = pairs
                keep = {E for E in pairs if is_matching(E)}
                big = {E for E in keep if len(E) > r}
                dropped = len(big)
                raw = keep - big
                exact_pm.append([x and y for x, y in zip(exact_pm[a], exact_pm[b])])
                exact_st.append([x and y for x, y in zip(exact_st[a], exact_st[b])])
            stats["suppressions"] += dropped
            cur = set(raw); plucks = 0
            while len(cur) > m0:
                f = find_pluck(cur, l)
                if f is None:
                    break
                Es, Z = f
                before = len(cur)
                cur -= set(Es); cur.add(Z); plucks += 1
                assert len(cur) < before
            stats["epluchages"] += plucks
            approx.append(cur)
            # valeur de (a~ op b~) et de g~ sur les CP et sur les N(S,T)
            def comb(xa, xb):
                return (xa or xb) if op == "or" else (xa and xb)
            ep = set(); en = set(); pos_mass = Fr(0); neg_mass = Fr(0)
            for idx, P in enumerate(PMs):
                va = ev(A, lambda E: E <= P); vb = ev(B, lambda E: E <= P); vg = ev(cur, lambda E: E <= P)
                if comb(va, vb) and not vg:
                    ep.add(idx); pos_mass += Fr(1, len(PMs))
                if op == "or" and vg < comb(va, vb):
                    stats["viol_croissance"] += 1
            for idx, (S, T, w) in enumerate(ST):
                va = ev(A, lambda E: accepts_ST(E, S, T)); vb = ev(B, lambda E: accepts_ST(E, S, T))
                vg = ev(cur, lambda E: accepts_ST(E, S, T))
                if vg and not comb(va, vb):
                    en.add(idx); neg_mass += w
            errpos.append(ep); errneg.append(en)
            if pos_mass > dropped * pos_unit: stats["viol_pos"] += 1
            if neg_mass > plucks * neg_unit: stats["viol_neg"] += 1
        # Lemme G2 a la sortie (derniere porte) et a 5 portes au hasard
        for out in [len(gates) - 1] + [random.randrange(len(edges), len(gates)) for _ in range(5)]:
            # portes en amont de out
            anc = set(); stack = [out]
            while stack:
                gidx = stack.pop()
                if gidx in anc: continue
                anc.add(gidx)
                if gates[gidx][0] != "in":
                    stack += [gates[gidx][1], gates[gidx][2]]
            for idx, P in enumerate(PMs):
                Fx = exact_pm[out][idx]; Ft = ev(approx[out], lambda E: E <= P)
                if Fx and not Ft and not any(idx in errpos[gg] and gates[gg][0] == "and" for gg in anc):
                    stats["viol_G2"] += 1
                # (ii) sur les CP aussi (vrai pour toute entree)
            for idx, (S, T, w) in enumerate(ST):
                Fx = exact_st[out][idx]; Ft = ev(approx[out], lambda E: accepts_ST(E, S, T))
                if (not Fx) and Ft and not any(idx in errneg[gg] for gg in anc):
                    stats["viol_G2"] += 1
            # tout terme accepte une masse >= q^r
            for E in approx[out]:
                mass = sum(w for (S, T, w) in ST if accepts_ST(E, S, T))
                if mass != (1 - (1 - q) ** 2) ** len(E) or mass < q ** r:
                    stats["viol_terme_final"] += 1
    return stats

# ---------- T4 : valeur explicite de la borne du Theoreme G ----------
def bound_log(logn, eps, n_float=None):
    """meilleur min(log A, log B) sur r, lambda ; logn = log n (neperien). Renvoie (log t_min, r, lambda)."""
    q = eps / 4.0
    best = (-1e300, None, None)
    for r in range(1, 400):
        if n_float is not None and r + 1 > n_float:
            break
        logq_r = r * math.log(q)
        # exp(-eps^2 n /4) <= q^r / 2 ?
        if n_float is not None:
            bad = -eps * eps * n_float / 4.0
        else:
            bad = -1e300
        if bad > logq_r - math.log(2):
            continue
        for lam_mult in (0.5, 1, 2, 3, 4, 6, 8):
            lam = lam_mult * (r + 1) * logn
            if lam < 1:
                continue
            # l = ceil(lam q^-r) <= lam q^-r + 1 ; L = l (r+1)^r ; log m = log r! + log (2r)! + 2r log(L-1)
            logl = math.log(lam) - logq_r + math.log1p(math.exp(logq_r) / lam)
            logL = logl + r * math.log(r + 1)
            logm = math.lgamma(r + 1) + math.lgamma(2 * r + 1) + 2 * r * logL
            if n_float is not None:
                logA = (r + 1) * (logn + math.log1p(-r / n_float)) - 2 * logm
            else:
                logA = (r + 1) * (logn - 1e-12) - 2 * logm
            logB = (logq_r - math.log(2)) + lam - 2 * logm
            v = min(logA, logB)
            if v > best[0]:
                best = (v, r, lam_mult)
    return best

def t4():
    rows = []
    for eps in (0.5, 0.1, 0.01):
        for k in (20, 50, 100, 200, 500, 1000, 3000, 10000, 100000, 1000000):
            logn = k * math.log(2)
            nf = 2.0 ** k if k < 1000 else None
            v, r, lm = bound_log(logn, eps, nf)
            rows.append(dict(eps=eps, log2_n=k, r=r, lambda_sur_rplus1_logn=lm,
                             exposant=(v / logn if r else None)))  # t >= n^exposant
    # premier k ou l'exposant depasse 1, 4 (au-dela du facteur c0 n^2), 10
    firsts = {}
    for eps in (0.5, 0.1, 0.01):
        for target in (1, 4, 10):
            lo = None
            for k in list(range(10, 2000, 10)) + list(range(2000, 200000, 500)):
                logn = k * math.log(2)
                nf = 2.0 ** k if k < 1000 else None
                v, r, lm = bound_log(logn, eps, nf)
                if r and v / logn > target:
                    lo = k; break
            firsts[f"eps={eps},exposant>{target}"] = lo
    return dict(table=rows, premier_log2_n=firsts)

OUT["T1_ES"] = t1()
OUT["T2_epluchage"] = t2()
OUT["T3_approximation"] = t3()
OUT["T4_borne_explicite"] = t4()
print(json.dumps(OUT, indent=1, default=str))
