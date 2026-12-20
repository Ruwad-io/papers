"""Controles complementaires du bloc de Lorenz a faces polynomiales globales.
1. export  : coefficients rationnels exacts des quatre faces (ceux que verifie lorenz_global.exact_global_face) -> faces_globales_exactes.json
2. axe     : aucun tetraedre du maillage ne rencontre l'axe des secteurs (test exact : l'origine n'est dans aucun des quatre
             triangles projetes sur le plan orthogonal a l'axe) -> axe_exact.json
3. mutation: le verificateur exact doit rejeter trois certificats faux (signe inverse, un coefficient deplace, r = 28) -> mutations_globales.json
Usage : python lorenz_global_controle.py export|axe|mutation   (dans le dossier qui contient global_<face>_d<d>.npy)
"""
import sys, json, os, shutil
from fractions import Fraction as F
import numpy as np
import lorenz_orbit as lo
import lorenz_exact as E
import lorenz_global as G

FACES = [('u+', 4), ('u-', 4), ('s+', 3), ('s-', 3)]

def export():
    out = dict(variable='y = (x - centre)/echelle', centre=list(G.CEN), echelle=G.SC, denominateur=f'2^{G.QB}', faces={})
    for name, d in FACES:
        co = np.load(f'global_{name}_d{d}.npy'); ex = G.monos(d)
        out['faces'][name] = dict(degre=d, epsilon=E.FACES[name][5],
                                  monomes=[dict(exposants=list(e), numerateur=int(round(float(c) * 2 ** G.QB))) for c, e in zip(co, ex)])
    json.dump(out, open('faces_globales_exactes.json', 'w'), indent=1)
    print({n: len(v['monomes']) for n, v in out['faces'].items()})

def axe():
    fr, P, tets, quad, dims = E.build()
    x0, T, M, sol, err = lo.find_orbit()
    X = sol.sol(np.linspace(0, T, 4001))[:3].T
    c = X.mean(axis=0); U, S, Vt = np.linalg.svd(X - c)
    rq = lambda v, den: tuple(F(int(round(float(t) * den)), den) for t in v)
    cq = rq(c, 16); a = rq(Vt[2], 1024); e1 = rq(Vt[0], 1024)       # memes arrondis que lorenz_secteurs.run
    cross = lambda u, v: (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])
    dot = lambda u, v: u[0] * v[0] + u[1] * v[1] + u[2] * v[2]
    aa = dot(a, a); e1 = tuple(e1[k] - dot(e1, a) / aa * a[k] for k in range(3)); e2 = cross(a, e1)
    Q = []
    for row in P:
        r = tuple(F(float(row[k])) - cq[k] for k in range(3)); Q.append((dot(e1, r), dot(e2, r)))
    def inside(p, q, r):                                            # origine dans le triangle ferme pqr ?
        s = [p[0] * q[1] - p[1] * q[0], q[0] * r[1] - q[1] * r[0], r[0] * p[1] - r[1] * p[0]]
        return (min(s) >= 0) or (max(s) <= 0)
    bad = 0
    for tet in tets:
        q = [Q[int(v)] for v in tet]
        if any(inside(q[i], q[j], q[k]) for i, j, k in ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3))): bad += 1
    out = dict(tetraedres=len(tets), tetraedres_rencontrant_l_axe=bad, ok=bad == 0)
    print(out); json.dump(out, open('axe_exact.json', 'w'))

def mutation(name='s+', d=3):
    os.makedirs('mut', exist_ok=True); base = np.load(f'global_{name}_d{d}.npy'); os.chdir('mut')
    res = {}
    def run(tag, co, Vq=None):
        np.save(f'global_{name}_d{d}.npy', co)
        old = E.Vq
        if Vq is not None: E.Vq = Vq
        try: r = G.exact_global_face(name, d)
        finally: E.Vq = old
        res[tag] = dict(ok=r['ok'], marge_L=r['marge_L'], marge_signe_interieur=r['marge_signe_interieur'], marge_signe_exterieur=r['marge_signe_exterieur'])
        json.dump(res, open('../mutations_globales.json', 'w'), indent=1)
    run('signe_inverse', -base)
    m = base.copy(); k = int(np.argmax(np.abs(base))); m[k] += 0.5
    run('un_coefficient_deplace_de_0.5', m)
    run('r_28_dans_le_verificateur', base, Vq=lambda x: (10 * (x[1] - x[0]), x[0] * (28 - x[2]) - x[1], x[0] * x[1] - F(8, 3) * x[2]))
    print(res)

if __name__ == '__main__':
    {'export': export, 'axe': axe, 'mutation': mutation}[sys.argv[1]]()
