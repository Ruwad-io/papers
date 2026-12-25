"""Contrôle indépendant du tube translaté : on FIGE s ∈ {−1, 0, +1} (r = rc + h s), on construit le maillage
P + s h d_k (d_k arrondi à 2^-24, comme les vérificateurs du tube) et les faces g0 + s g1 (coefficients à 2^-34),
puis on relance le vérificateur RELU de lorenz-preuve-s10 (lorenz_preuve.py : lio, face, theta, tranches, orient)
avec le champ de Lorenz à r exact, dans une COPIE du dossier (les fichiers de preuve d'origine ne sont pas touchés).
Ce contrôle ne couvre que trois valeurs de s ; la preuve pour tout s est donnée par verif_tube_*.py / injectivite_tube.py.
Usage : python3 controle_tube.py <copie_s10> <s_num> <s_den> <tache> ; tache = lio:<face> | face:<face> | theta | tranches | orient
"""
import sys, os, json
from fractions import Fraction as F
import numpy as np

OUT = os.path.dirname(os.path.abspath(__file__))
d10, sn, sd, tache = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
s = F(sn, sd); rc = F(18); h = F(1, 2); R = rc + h * s
os.chdir(d10); sys.path.insert(0, d10)
import lorenz_orbit as lo
sys.path.insert(0, OUT); import orbite_continuee  # noqa : germe de Newton continué en r
lo.Rr = 18.0
import lorenz_maillage_conforme  # noqa
import lorenz_exact as E
dk = np.load(os.path.join(OUT, 'faces_tube', 'd_k_rc18.0.npy'))
DQ = np.round(dk * 2 ** 24) / 2 ** 24
_build = E.build


def build(p=E.PSLABS):
    fr, P, tets, quad, dims = _build(p)
    _, na, nb = dims
    shift = float(h * s) * np.repeat(DQ, na * nb, axis=0)
    P2 = P + shift
    assert np.all(np.round(P2 * 2 ** 30) == P2 * 2 ** 30)          # exact en double
    return fr, P2, tets, quad, dims


E.build = build
E.Vq = lambda x: (10 * (x[1] - x[0]), x[0] * (R - x[2]) - x[1], x[0] * x[1] - F(8, 3) * x[2])
# faces figées en s
import lorenz_global as G
J = json.load(open('faces_globales_exactes.json'))
for name, d in (('u+', 4), ('u-', 4), ('s+', 3), ('s-', 3)):
    x = np.load(os.path.join(OUT, 'faces_tube', f'{name}_d{d}_rc18.0_h0.5.npy'))
    ex = G.monos(d); n = len(ex)
    q = lambda c: int(round(float(c) * 2 ** 34))
    num = [q(a) + s * q(b) for a, b in zip(x[:n], x[n:])]
    assert all(F(v).denominator == 1 for v in num)
    J['faces'][name]['monomes'] = [dict(exposants=list(e), numerateur=int(v)) for e, v in zip(ex, num)]
tmp = f'faces_globales_exactes.json.{os.getpid()}'
json.dump(J, open(tmp, 'w')); os.replace(tmp, 'faces_globales_exactes.json')   # écriture atomique (tâches parallèles)
import lorenz_preuve as P
if tache.startswith('lio:'): out = P.faces_LIO(tache[4:])
elif tache.startswith('face:'): out = P.face(tache[5:])
elif tache == 'theta': out = P.theta()
elif tache == 'tranches': out = P.tranches([0, 34, 67])
else: out = P.orient()
os.makedirs(os.path.join(OUT, 'controles_tube'), exist_ok=True)
json.dump(dict(s=f'{sn}/{sd}', r=f'{R.numerator}/{R.denominator}', tache=tache, resultat=out),
          open(os.path.join(OUT, 'controles_tube', f'controle_s{sn}_{sd}_{tache.replace(":", "_")}.json'), 'w'), indent=1, default=str)
