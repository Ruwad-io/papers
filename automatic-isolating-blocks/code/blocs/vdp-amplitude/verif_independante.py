# verif_independante.py -- Seconde verification, ecrite independamment de vdp_amp.py / planar.py.
# Pour chaque intervalle [mu1, mu2] du fichier de couverture et chaque arete [P_k, P_{k+1}] du polygone
# (P_k = rho_k u_k), on forme exactement le polynome g(t) = n_k . V(P_k + t (P_{k+1} - P_k)), ou n_k est la
# normale sortante (perpendiculaire a l'arete, orientee vers l'exterieur), pour mu = mu1 et mu = mu2,
# et on prouve g < 0 sur [0, 1] (coefficients de Bernstein exacts + subdivision de de Casteljau).
# Le champ etant affine en mu, g < 0 aux deux bouts entraine g < 0 pour tout mu de l'intervalle.
# On verifie aussi : rayons en ordre angulaire strict sur un seul tour (polygone etoile autour de 0),
# et max_k x(P_k) <= la borne annoncee.
import sys, json, os
from fractions import Fraction as F
from math import comb

def polymul(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r

def polyadd(a, b):
    n = max(len(a), len(b)); return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]

def scal(c, a): return [c * x for x in a]

def to_bernstein(c):
    """Coefficients monomiaux (degre n) -> Bernstein sur [0,1] : b_i = sum_{j<=i} C(i,j)/C(n,j) c_j."""
    n = len(c) - 1
    return [sum(F(comb(i, j), comb(n, j)) * c[j] for j in range(i + 1)) for i in range(n + 1)]

def neg_on_unit(b, depth=20):
    if max(b) < 0: return True
    if b[0] >= 0 or b[-1] >= 0 or depth == 0: return False
    L, R, cur = [b[0]], [b[-1]], list(b)
    while len(cur) > 1:
        cur = [(cur[i] + cur[i + 1]) / 2 for i in range(len(cur) - 1)]; L.append(cur[0]); R.append(cur[-1])
    return neg_on_unit(L, depth - 1) and neg_on_unit(R[::-1], depth - 1)

def edge_ok(P, Q, mu):
    dx, dy = Q[0] - P[0], Q[1] - P[1]
    n = (dy, -dx)                       # normale a droite du sens direct ; polygone parcouru dans le sens direct -> exterieur
    X = [P[0], dx]; Y = [P[1], dy]      # x(t), y(t)
    # V = (y, -x + mu (1 - x^2) y)
    one_minus_x2 = polyadd([F(1)], scal(F(-1), polymul(X, X)))
    v2 = polyadd(scal(F(-1), X), scal(mu, polymul(one_minus_x2, Y)))
    g = polyadd(scal(n[0], Y), scal(n[1], v2))
    return neg_on_unit(to_bernstein(g))

def check(entry):
    mu1, mu2 = F(entry['mu'][0]), F(entry['mu'][1])
    U = entry['_U']; rho = [F(r) for r in entry['rho']]; p = len(rho)
    pts = [(rho[k] * U[k][0], rho[k] * U[k][1]) for k in range(p)]
    # ordre angulaire strict et un seul tour
    cross = all(U[k][0] * U[(k + 1) % p][1] - U[k][1] * U[(k + 1) % p][0] > 0 for k in range(p))
    tours = sum(1 for k in range(p) if U[k][1] < 0 and U[(k + 1) % p][1] >= 0) == 1
    bad = [k for k in range(p) for mu in (mu1, mu2) if not edge_ok(pts[k], pts[(k + 1) % p], mu)]
    Xmax = max(P[0] for P in pts)
    return {'mu': entry['mu'], 'etoile': cross and tours, 'aretes_en_echec': len(bad), 'Xmax': str(Xmax),
            'Xmax_egal_annonce': Xmax == F(entry['X_frac'])}

if __name__ == '__main__':
    import math
    from multiprocessing import Pool
    data = json.load(open(sys.argv[1])); nproc = int(sys.argv[2])
    p = data[0]['p']; q = 2 ** 24
    U = [(F(round(math.cos(2 * math.pi * k / p) * q), q), F(round(math.sin(2 * math.pi * k / p) * q), q)) for k in range(p)]
    for e in data: e['_U'] = U
    with Pool(nproc) as pool:
        res = pool.map(check, data)
    allok = all(r['etoile'] and r['aretes_en_echec'] == 0 and r['Xmax_egal_annonce'] for r in res)
    worst = max(F(r['Xmax']) for r in res)
    out = {'n_intervalles': len(res), 'tout_valide': allok, 'pire_Xmax': str(worst), 'pire_Xmax_float': float(worst),
           'couverture': [res[0]['mu'][0], res[-1]['mu'][1]], 'details': res}
    json.dump(out, open(sys.argv[3], 'w'), indent=1)
    print(out['n_intervalles'], out['tout_valide'], out['pire_Xmax_float'])
