
import numpy as np, sys, json, time
from multiprocessing import Pool
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lorenz_maillage_conforme
import lorenz_exact as E
fr, P, tets, quad, dims = E.build()
PI = [tuple(int(c) for c in row) for row in np.round(P * 2**30).astype(np.int64)]
assert np.all(np.round(P*2**30) == P*2**30)
T = [tuple(int(v) for v in t) for t in tets]
X = P[tets]; lo_ = X.min(1); hi_ = X.max(1)
from scipy.spatial import cKDTree
ctr=(lo_+hi_)/2; rad=np.linalg.norm(hi_-lo_,axis=1)/2
pairs=cKDTree(ctr).query_pairs(2*rad.max()+1e-9, output_type='ndarray')
i,j=pairs[:,0],pairs[:,1]
ov=np.all((lo_[i]<=hi_[j])&(lo_[j]<=hi_[i]),axis=1)
pairs=pairs[ov]
sub=lambda a,b:(a[0]-b[0],a[1]-b[1],a[2]-b[2])
cr=lambda u,v:(u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0])
dt=lambda u,v:u[0]*v[0]+u[1]*v[1]+u[2]*v[2]
FACES=[(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
def axes(A,B,shared):
    pts=[PI[v] for v in A]; qts=[PI[v] for v in B]
    for tt in (pts,qts):
        for f in FACES: yield cr(sub(tt[f[1]],tt[f[0]]),sub(tt[f[2]],tt[f[0]]))
    if shared:
        s0=PI[shared[0]]; vs=[sub(PI[v],s0) for v in set(A)|set(B) if v!=shared[0]]
        for a in range(len(vs)):
            for b in range(a+1,len(vs)): yield cr(vs[a],vs[b])
    ea=[sub(pts[b],pts[a]) for a in range(4) for b in range(a+1,4)]
    eb=[sub(qts[b],qts[a]) for a in range(4) for b in range(a+1,4)]
    for u in ea:
        for v in eb: yield cr(u,v)

def sep_ok(n, Av, Bv, shared):
    """n : normale candidate. Vrai si conv(A) et conv(B) ne se rencontrent que dans conv(shared), prouve par le plan n.x=c
    et, pour les sommets poses sur ce plan, recursivement dans le plan (axes de la forme n x d)."""
    if n == (0, 0, 0): return False
    if shared:
        cs = {dt(n, PI[v]) for v in shared}
        if len(cs) != 1: return False
        c = cs.pop()
        pa = [dt(n, PI[v]) for v in Av if v not in shared]; pb = [dt(n, PI[v]) for v in Bv if v not in shared]
        if (pa and max(pa) <= c) and (pb and min(pb) >= c): pass
        elif (pa and min(pa) >= c) and (pb and max(pb) <= c): pass
        else: return False
    else:
        pa = [dt(n, PI[v]) for v in Av]; pb = [dt(n, PI[v]) for v in Bv]
        if max(pa) < min(pb) or min(pa) > max(pb): return True
        if max(pa) == min(pb): c = max(pa)
        elif min(pa) == max(pb): c = min(pa)
        else: return False
    Ah = [v for v in Av if dt(n, PI[v]) == c]; Bh = [v for v in Bv if dt(n, PI[v]) == c]
    if not [v for v in Ah if v not in shared] or not [v for v in Bh if v not in shared]:
        return True   # l'une des deux traces sur le plan est contenue dans conv(shared)
    return sep_rec(n, Ah, Bh, shared, depth=1)
def sep_rec(n, Ah, Bh, shared, depth):
    vs = list(set(Ah) | set(Bh)); dirs = [sub(PI[b], PI[a]) for a in vs for b in vs if a < b]
    for d in dirs:
        m = cr(n, d)
        if m == (0, 0, 0): continue
        if shared:
            cs = {dt(m, PI[v]) for v in shared}
            if len(cs) != 1: continue
            c = cs.pop()
            pa = [dt(m, PI[v]) for v in Ah if v not in shared]; pb = [dt(m, PI[v]) for v in Bh if v not in shared]
            if not ((max(pa) <= c and min(pb) >= c) or (min(pa) >= c and max(pb) <= c)): continue
        else:
            pa = [dt(m, PI[v]) for v in Ah]; pb = [dt(m, PI[v]) for v in Bh]
            if max(pa) < min(pb) or min(pa) > max(pb): return True
            if max(pa) == min(pb): c = max(pa)
            elif min(pa) == max(pb): c = min(pa)
            else: continue
        Ah2 = [v for v in Ah if dt(m, PI[v]) == c and v not in shared]; Bh2 = [v for v in Bh if dt(m, PI[v]) == c and v not in shared]
        if not Ah2 or not Bh2: return True
        # en dimension 1 : traces sur une droite ; on accepte si les intervalles non partages sont disjoints de facon stricte
        if depth >= 1:
            e = d; qa = [dt(e, PI[v]) for v in Ah2]; qb = [dt(e, PI[v]) for v in Bh2]
            if max(qa) < min(qb) or min(qa) > max(qb):
                if not shared: return True
    return False
def check(pair):
    A = T[pair[0]]; B = T[pair[1]]
    shared = sorted(set(A) & set(B))
    if len(shared) == 4: return 0
    for n in axes(A, B, shared):
        if sep_ok(n, A, B, shared): return len(shared) + 1
    return -1 - len(shared)
if __name__=='__main__':
    t0=time.time()
    with Pool(4) as pool:
        res=pool.map(check,[tuple(p) for p in pairs],chunksize=2000)
    res=np.array(res)
    bad=pairs[res<0]
    out=dict(paires_testees=int(len(pairs)), separees_sans_sommet_commun=int((res==1).sum()),
             par_sommets_communs={str(k):int((res==k+1).sum()) for k in (1,2,3)},
             echecs=int(len(bad)), echecs_exemples=bad[:20].tolist(), echecs_types=[int(r) for r in res[res<0][:20]], t=round(time.time()-t0,1))
    json.dump(out,open('injectivite_exacte.json','w'),indent=1); print(out)
