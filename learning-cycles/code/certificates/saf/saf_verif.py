#!/usr/bin/env python3
"""Verification des relations de recouvrement (Zgliczynski-Gidea, dim u = 1, dim s = 2) pour l'application
de retour P du systeme de Sato-Akiyama-Farmer, par appel au calcul rigoureux CAPD (couvre_saf).

Pour N => M par P^K, on verifie, en coordonnees normalisees (x, y1, y2) de N et (x', y1', y2') de M :
  (C2) l'image de la face x = -1 est dans {x' < -1} (ou {x' > 1}), celle de x = +1 du cote oppose ;
  (C1) pour chaque boite de [-1,1]^3 : image dans {x' > 1} ou {x' < -1}, ou bien |y1'| < 1 et |y2'| < 1.
Le decoupage est adaptatif ; toute la rigueur est dans couvre_saf (CAPD, arithmetique d'intervalles).
"""
import subprocess, os
from fractions import Fraction as Fr
from concurrent.futures import ThreadPoolExecutor
import itertools


def hline(H):
    return ' '.join('%.17g' % v for v in list(H['z']) + [b for row in H['B'] for b in row])


def run_par(cbin, params, Hs, Ht, K, boxes, ncpu, order=20):
    if not boxes:
        return []
    n = max(1, min(ncpu, len(boxes)))
    chunks = [boxes[i::n] for i in range(n)]
    head = hline(Hs) + "\n" + hline(Ht) + "\n"

    def parse(out):
        res = []
        for l in out.stdout.splitlines():
            a = l.split()
            if not a: continue
            res.append(('OK', tuple(map(float, a[1:7]))) if a[0] == 'OK' else ('ECHEC', ' '.join(a[1:])))
        return res

    def job(ch):
        inp = head + "".join(' '.join('%.17g' % v for v in b) + "\n" for b in ch)
        out = subprocess.run([cbin, str(K), str(order), params], input=inp, capture_output=True, text=True)
        res = parse(out)
        if len(res) == len(ch):
            return res
        # le calcul s'est arrete (exception non rattrapable, p. ex. debordement de exp) : boite par boite
        res = []
        for b in ch:
            o = subprocess.run([cbin, str(K), str(order), params], input=head + ' '.join('%.17g' % v for v in b) + "\n", capture_output=True, text=True)
            r = parse(o)
            res.append(r[0] if len(r) == 1 else ('ECHEC', 'arret du programme'))
        return res

    with ThreadPoolExecutor(n) as ex:
        rs = list(ex.map(job, chunks))
    full = [None] * len(boxes)
    for i in range(n):
        for k, r in enumerate(rs[i]):
            full[i + k * n] = r
    return full


def split(b, d):
    lo, hi = b[2 * d], b[2 * d + 1]; m = 0.5 * (lo + hi)
    b1 = list(b[:6]); b2 = list(b[:6]); b1[2 * d + 1] = m; b2[2 * d] = m
    return tuple(b1), tuple(b2)


def verify(cbin, params, Hs, Ht, K, weights=(1., 1., 1.), ncpu=4, maxdepth=30, init=(2, 2, 1), log=None):
    nb = 0; worst = {}
    edge_sign = {}
    for xe in (-1.0, 1.0):
        q = [((xe, xe) + tuple(v for pr in (( -1 + 2 * i / init[1], -1 + 2 * (i + 1) / init[1]), (-1 + 2 * j / init[2], -1 + 2 * (j + 1) / init[2])) for v in pr), 0)
             for i in range(init[1]) for j in range(init[2])]
        signs = set()
        while q:
            res = run_par(cbin, params, Hs, Ht, K, [b for b, _ in q], ncpu)
            nq = []
            for (b, dpt), r in zip(q, res):
                if r[0] == 'OK' and (r[1][0] > 1 or r[1][1] < -1):
                    signs.add(1 if r[1][0] > 1 else -1); nb += 1
                else:
                    if dpt >= maxdepth:
                        return False, ('bord', b, r), nb
                    d = 1 if weights[1] * (b[3] - b[2]) >= weights[2] * (b[5] - b[4]) else 2
                    nq += [(c, dpt + 1) for c in split(b, d)]
            q = nq
        if len(signs) != 1:
            return False, ('signe du bord', xe, signs), nb
        edge_sign[xe] = signs.pop()
    if edge_sign[-1.0] == edge_sign[1.0]:
        return False, 'bords du meme cote', nb
    grids = [[(-1 + 2 * i / init[d], -1 + 2 * (i + 1) / init[d]) for i in range(init[d])] for d in range(3)]
    q = [(tuple(v for pr in c for v in pr), 0) for c in itertools.product(*grids)]
    ymax = 0.
    while q:
        res = run_par(cbin, params, Hs, Ht, K, [b for b, _ in q], ncpu)
        nq = []
        for (b, dpt), r in zip(q, res):
            if r[0] == 'OK':
                xl, xh, y1l, y1h, y2l, y2h = r[1]
                if xl > 1 or xh < -1:
                    nb += 1; continue
                if y1l > -1 and y1h < 1 and y2l > -1 and y2h < 1:
                    nb += 1; ymax = max(ymax, abs(y1l), abs(y1h), abs(y2l), abs(y2h)); continue
            if dpt >= maxdepth:
                return False, ('interieur', b, r), nb
            d = max(range(3), key=lambda k: weights[k] * (b[2 * k + 1] - b[2 * k]))
            nq += [(c, dpt + 1) for c in split(b, d)]
        if log: log(f"  niveau : {len(q)} boites, {len(nq)} a redecouper")
        q = nq
    return True, {'signes': edge_sign, 'ymax': ymax}, nb


def corners(H):
    z = [Fr(v) for v in H['z']]; B = [[Fr(v) for v in row] for row in H['B']]
    return [tuple(z[a] + sum(B[a][b] * xi[b] for b in range(3)) for a in range(3)) for xi in itertools.product((-1, 1), repeat=3)]


def inv3(B):
    a, b, c = B[0]; d, e, f = B[1]; g, h, i = B[2]
    det = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    adj = [[e * i - f * h, c * h - b * i, b * f - c * e], [f * g - d * i, a * i - c * g, c * d - a * f], [d * h - e * g, b * g - a * h, a * e - b * d]]
    return [[adj[r][s] / det for s in range(3)] for r in range(3)]


def disjoint(Ha, Hb):
    """Exact : il existe une coordonnee normalisee de l'un ou l'autre ou tous les coins de l'autre sont > 1 ou < -1."""
    for A, Bh in ((Ha, Hb), (Hb, Ha)):
        z = [Fr(v) for v in A['z']]; Bi = inv3([[Fr(v) for v in row] for row in A['B']])
        cs = [[sum(Bi[r][s] * (c[s] - z[s]) for s in range(3)) for r in range(3)] for c in corners(Bh)]
        for k in range(3):
            if all(c[k] > 1 for c in cs) or all(c[k] < -1 for c in cs):
                return True
    return False
