#!/usr/bin/env python3
"""Contrôle rigoureux (arithmétique d'intervalles mpmath.iv, arrondis dirigés) de nu . V_c > 0 sur chaque h-ensemble
de resume.json : le champ corrigé traverse Sigma dans le sens croissant en tout point des N_i, donc l'application de
premier retour P_c est injective sur leur réunion. Découpage dyadique de [-1,1]^3 si nécessaire.
Usage : python3 verifier_transversalite.py  (lit resume.json et params.txt du même dossier)."""
import json, os, itertools
from fractions import Fraction as F
from mpmath import iv, mpf
iv.prec = 80
ici = os.path.dirname(os.path.abspath(__file__))
p = [float(x) for x in open(os.path.join(ici, 'params.txt')).read().split()]
ws, nu, h, cc, DA, DB = p[0:4], p[4:8], p[8], p[9], p[10:16], p[16:22]
I = lambda x: iv.mpf(mpf(x))  # un double est exact en précision 80
i0 = max(range(4), key=lambda a: abs(nu[a])); J = [a for a in range(4) if a != i0]

def Vc(w):
    e = [iv.exp(t) for t in w]
    sx = 1 + e[0] + e[1]; sy = 1 + e[2] + e[3]
    x = [e[0] / sx, e[1] / sx]; y = [e[2] / sy, e[3] / sy]
    Hm = w[0] + w[1] - 3 * iv.log(sx) + w[2] + w[3] - 3 * iv.log(sy) - I(h)
    V = [(I(DA[0]) * e[2] + I(DA[1]) * e[3] + I(DA[2])) / sy, (I(DA[3]) * e[2] + I(DA[4]) * e[3] + I(DA[5])) / sy,
         (I(DB[0]) * e[0] + I(DB[1]) * e[1] + I(DB[2])) / sx, (I(DB[3]) * e[0] + I(DB[4]) * e[1] + I(DB[5])) / sx]
    g = [1 - 3 * x[0], 1 - 3 * x[1], 1 - 3 * y[0], 1 - 3 * y[1]]
    return [V[k] - I(cc) * Hm * g[k] for k in range(4)]

def point(Hs, box):
    xi = [iv.mpf([mpf(lo), mpf(hi)]) for lo, hi in box]
    v = [I(Hs['z'][a]) + sum(I(Hs['B'][a][b]) * xi[b] for b in range(3)) for a in range(3)]
    w = [None] * 4
    for q in range(3): w[J[q]] = v[q]
    w[i0] = I(ws[i0]) - sum(I(nu[J[q]]) * (v[q] - I(ws[J[q]])) for q in range(3)) / I(nu[i0])
    return w

def check(Hs, box, d=0):
    w = point(Hs, box); s = sum(I(nu[k]) * c for k, c in zip(range(4), Vc(w)))
    if s.a > 0: return 1, float(s.a)
    if d > 12: raise SystemExit('ECHEC')
    k = max(range(3), key=lambda j: box[j][1] - box[j][0]); lo, hi = box[k]; m = (lo + hi) / 2
    b1 = list(box); b2 = list(box); b1[k] = (lo, m); b2[k] = (m, hi)
    n1, m1 = check(Hs, b1, d + 1); n2, m2 = check(Hs, b2, d + 1)
    return n1 + n2, min(m1, m2)

R = json.load(open(os.path.join(ici, 'resume.json')))
res = {}
for k, Hs in R['hsets'].items():
    n, m = check(Hs, [(-1.0, 1.0)] * 3)
    res[k] = {'boites': n, 'min_nu_Vc': m}; print(k, n, 'boites ; nu.V_c >=', round(m, 4))
json.dump({'nu_Vc_positif_sur_tous_les_N': True, 'detail': res}, open(os.path.join(ici, 'transversalite.json'), 'w'), indent=1)
print('TRANSVERSALITE PROUVEE')
