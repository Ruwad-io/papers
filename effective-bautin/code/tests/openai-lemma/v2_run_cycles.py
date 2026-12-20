"""Run v2 (variational D_mu vs closed formula (11.8)) at the three cycles of K's example and at two non-cycle radii."""
import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import mpmath as mp
from multiprocessing import Pool
import v2_rotation_numeric as V

def job(r0):
    mp.mp.dps = 50
    D, v, vf, T = V.run(mp.mpf(r0))
    return r0, mp.nstr(D, 10), mp.nstr(v, 25), mp.nstr(vf, 25), mp.nstr(abs(v - vf)/abs(v), 3), mp.nstr(-v/(2*mp.pi*mp.mpf(r0)), 12), mp.nstr(T, 15)

if __name__ == "__main__":
    rs = ['0.00039997866', '0.00079991412', '0.0011998085', '0.0006', '0.002']
    with Pool(4) as p:
        for r0, D, v, vf, rel, ratio, T in p.map(job, rs):
            print(f"r0={r0}: D={D}  D_mu(variational)={v}  D_mu(formula 11.8)={vf}  rel.diff={rel}  -D_mu/(2 pi r0)={ratio}  T={T}")
