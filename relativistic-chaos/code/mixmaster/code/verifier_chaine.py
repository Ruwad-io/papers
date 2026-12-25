#!/usr/bin/env python3
"""Rejoue la preuve assistée par ordinateur de la chaîne de recouvrements (Bianchi IX de Hořava–Lifshitz, v = 0).

Usage : python3 verifier_chaine.py <dossier_certificat> <binaire_couvre>
  <dossier_certificat> : certif_c1 (Delta = 3, c = 1) ou certif_delta1 (Delta = 1, c = 3^(-3/2))
  <binaire_couvre>     : exécutable compilé depuis couvre.cpp (CAPD 6)

Le script relit les h-ensembles dans resume.json (doubles exacts), redécoupe chaque h-ensemble en boîtes
(découpage adaptatif orienté), appelle couvre (calcul rigoureux en intervalles, CAPD) et vérifie :
  (C2) les images des bords gauche et droit sont dans {x' < -1} et {x' > 1}, de signes opposés ;
  (C1) pour chaque boîte intérieure : image dans {x' > 1} ou {x' < -1}, ou bien |y'| < 1 ;
puis la disjonction des quatre h-ensembles en arithmétique rationnelle exacte.
Toute la rigueur est dans couvre ; ce script ne fait que découper et lire des bornes.
"""
import json, sys, subprocess, os, time
from fractions import Fraction as Fr
from concurrent.futures import ThreadPoolExecutor

RELS = [('N0N0', 'N0', 'N0', 2, 3, 1), ('N0N1', 'N0', 'N1', 2, 600, 1), ('N1M', 'N1', 'M', 12, 5600, 100),
        ('MN2', 'M', 'N2', 12, 3, 1), ('N2N0', 'N2', 'N0', 2, 2, 1)]


def hline(H):
    z, B = H['z'], H['B']
    return f"{z[0]:.17g} {z[1]:.17g} {B[0][0]:.17g} {B[0][1]:.17g} {B[1][0]:.17g} {B[1][1]:.17g}"


def run_par(cbin, cargs, Hs, Ht, K, boxes, ncpu):
    if not boxes:
        return []
    n = max(1, min(ncpu, len(boxes) // 20 + 1))
    chunks = [boxes[i::n] for i in range(n)]
    head = hline(Hs) + "\n" + hline(Ht) + "\n"

    def job(ch):
        inp = head + "".join(f"{b[0]:.17g} {b[1]:.17g} {b[2]:.17g} {b[3]:.17g}\n" for b in ch)
        out = subprocess.run([cbin, cargs[0], cargs[1], str(K), "20"], input=inp, capture_output=True, text=True)
        res = []
        for l in out.stdout.splitlines():
            a = l.split()
            res.append(('OK', tuple(map(float, a[1:5]))) if a[0] == 'OK' else ('ECHEC', ' '.join(a[1:])))
        assert len(res) == len(ch), out.stderr[:300]
        return res

    with ThreadPoolExecutor(n) as ex:
        rs = list(ex.map(job, chunks))
    full = [None] * len(boxes)
    for i in range(n):
        for k, r in enumerate(rs[i]):
            full[i + k * n] = r
    return full


def verify(cbin, cargs, Hs, Ht, K, gx, gy, ncpu, maxsplit=40):
    edge_sign = {}
    nb = 0
    for xe in (-1.0, 1.0):
        q = [(xe, xe, -1 + 2 * i / 4, -1 + 2 * (i + 1) / 4, 0) for i in range(4)]
        signs = set()
        while q:
            res = run_par(cbin, cargs, Hs, Ht, K, [b[:4] for b in q], ncpu)
            nq = []
            for b, r in zip(q, res):
                if r[0] == 'OK' and (r[1][0] > 1 or r[1][1] < -1):
                    signs.add(1 if r[1][0] > 1 else -1); nb += 1
                else:
                    if b[4] >= maxsplit:
                        return False, ('bord', b, r), nb
                    ym = (b[2] + b[3]) / 2
                    nq += [(b[0], b[1], b[2], ym, b[4] + 1), (b[0], b[1], ym, b[3], b[4] + 1)]
            q = nq
        if len(signs) != 1:
            return False, ('signe du bord', xe, signs), nb
        edge_sign[xe] = signs.pop()
    if edge_sign[-1.0] == edge_sign[1.0]:
        return False, 'bords du même côté', nb
    q = [(-1 + i, i, -1 + j, j, 0) for i in range(2) for j in range(2)]
    while q:
        res = run_par(cbin, cargs, Hs, Ht, K, [b[:4] for b in q], ncpu)
        nq = []
        for b, r in zip(q, res):
            if r[0] == 'OK':
                xl, xh, yl, yh = r[1]
                if xl > 1 or xh < -1 or (yl > -1 and yh < 1):
                    nb += 1; continue
            if b[4] >= maxsplit:
                return False, ('intérieur', b, r), nb
            if gx * (b[1] - b[0]) >= gy * (b[3] - b[2]):
                xm = (b[0] + b[1]) / 2
                nq += [(b[0], xm, b[2], b[3], b[4] + 1), (xm, b[1], b[2], b[3], b[4] + 1)]
            else:
                ym = (b[2] + b[3]) / 2
                nq += [(b[0], b[1], b[2], ym, b[4] + 1), (b[0], b[1], ym, b[3], b[4] + 1)]
        q = nq
    return True, edge_sign, nb


def corners(H):
    z = [Fr(v) for v in H['z']]; B = [[Fr(v) for v in row] for row in H['B']]
    return [(z[0] + B[0][0] * x + B[0][1] * y, z[1] + B[1][0] * x + B[1][1] * y) for x in (-1, 1) for y in (-1, 1)]


def normc(H, pt):
    z = [Fr(v) for v in H['z']]; B = [[Fr(v) for v in row] for row in H['B']]
    det = B[0][0] * B[1][1] - B[0][1] * B[1][0]
    dx, dy = pt[0] - z[0], pt[1] - z[1]
    return ((B[1][1] * dx - B[0][1] * dy) / det, (-B[1][0] * dx + B[0][0] * dy) / det)


def disjoint(Ha, Hb):
    for A, Bh in ((Ha, Hb), (Hb, Ha)):
        cs = [normc(A, c) for c in corners(Bh)]
        for k in (0, 1):
            if all(c[k] > 1 for c in cs) or all(c[k] < -1 for c in cs):
                return True
    return False


if __name__ == '__main__':
    d, cbin = sys.argv[1], sys.argv[2]
    R = json.load(open(os.path.join(d, 'resume.json')))
    H = R['hsets']
    if R.get('c') == '1' and 'Delta' not in R:
        cargs = ('1', '1')
    elif R.get('Delta') == '1' and R.get('c') == '3^(-3/2)':
        cargs = ('D1', '1')
    else:
        sys.exit('valeur de c / Delta inconnue dans resume.json')
    ncpu = os.cpu_count() or 1
    allok = True
    for name, a, b, K, gx, gy in RELS:
        t = time.time()
        ok, info, nb = verify(cbin, cargs, H[a], H[b], K, gx, gy, ncpu)
        print(f"{name}: P^{K} {'OK' if ok else 'ECHEC'} {info} boîtes={nb} ({time.time() - t:.1f} s)")
        allok &= ok
    names = ['N0', 'N1', 'M', 'N2']
    dis = all(disjoint(H[names[i]], H[names[j]]) for i in range(4) for j in range(i + 1, 4))
    print('h-ensembles deux à deux disjoints (exact) :', dis)
    print('CHAINE PROUVEE' if (allok and dis) else 'ECHEC')
