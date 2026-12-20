"""Maillage conforme du tube de Lorenz : meme sommets que lorenz3d.mesh, mais chaque prisme est coupe selon l'ordre
global (i*nb + j) de ses sommets de grille (Freudenthal) : la diagonale de chaque face laterale ne depend que de l'arete,
donc deux prismes voisins utilisent la meme diagonale (le decoupage d'origine ne l'assurait pas pour les triangles
superieurs (a, c, d) des carres). A importer AVANT lorenz_exact.build : remplace lorenz3d.mesh."""
import numpy as np
import lorenz3d as L

def mesh_conforme(fr, alphas, betas):
    p = len(fr['O']); na, nb = len(alphas), len(betas)
    A, Bt = np.meshgrid(alphas, betas, indexing='ij')
    P = fr['O'][:, None, None, :] + A[None, :, :, None] * fr['EU'][:, None, None, :] + Bt[None, :, :, None] * fr['ES'][:, None, None, :]
    vid = lambda k, i, j: (k % p) * na * nb + i * nb + j
    tets, quad = [], []
    for k in range(p):
        for i in range(na - 1):
            for j in range(nb - 1):
                for tri in (((i, j), (i + 1, j), (i + 1, j + 1)), ((i, j), (i, j + 1), (i + 1, j + 1))):   # sommets tries par i*nb+j
                    a, b, c = [vid(k, *t) for t in tri]
                    a2, b2, c2 = [vid(k + 1, *t) for t in tri]
                    for tet in ((a, b, c, c2), (a, b, b2, c2), (a, a2, b2, c2)):
                        tets.append(tet); quad.append((k, i, j))
    return P.reshape(-1, 3), np.array(tets), np.array(quad), (p, na, nb)

L.mesh = mesh_conforme
