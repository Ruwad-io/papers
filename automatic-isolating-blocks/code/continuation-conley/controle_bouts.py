"""Controle independant de lorenz_intervalle_r.py : relance le verificateur RELU de lorenz-preuve-s10 (lorenz_preuve.py :
lio, theta, tranches) avec le champ de Lorenz a r = num/den (rationnel exact), dans une COPIE du dossier (les fichiers
de preuve d'origine ne sont pas touches). Par affinite en r, la validite aux deux bouts r = 4499/250 et 4501/250
entraine la validite sur tout l'intervalle entre eux.
Usage : python3 controle_bouts.py <copie_du_dossier_s10> <num> <den> <tache> ; tache = u+ | u- | s+ | s- | theta | tranches"""
import sys, os, json
from fractions import Fraction as F
d, num, den, tache = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
os.chdir(d); sys.path.insert(0, d)
import lorenz_maillage_conforme  # noqa
import lorenz_exact as E
R = F(num, den)
E.Vq = lambda x: (10 * (x[1] - x[0]), x[0] * (R - x[2]) - x[1], x[0] * x[1] - F(8, 3) * x[2])
import lorenz_preuve as P
if tache in ('u+', 'u-', 's+', 's-'): out = P.faces_LIO(tache)
elif tache == 'theta': out = P.theta()
else: out = P.tranches([0, 34, 67])
json.dump(dict(r=f'{num}/{den}', tache=tache, resultat=out), open(f'controle_{num}_{den}_{tache}.json', 'w'), indent=1, default=str)
