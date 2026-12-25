"""Pilote : certifie une liste d'intervalles [mu1, mu2] en parallèle (flottant + vérification exacte).
Usage : python run_arcs.py intervals.json out_dir [Xt] [nproc]
Chaque intervalle écrit out_dir/iv_<mu1>_<mu2>.json : bornes, X, verdict exact, points de contrôle exacts (num/den)."""
import sys, os, json, time
from multiprocessing import Pool
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vdp_arcs as va, verif_arcs as vx

def rays_exact(K):
    a = 2 * np.pi * np.arange(K) / K
    return [(Fr(int(round(np.cos(t) * 2 ** 24)), 2 ** 24), Fr(int(round(np.sin(t) * 2 ** 24)), 2 ** 24)) for t in a]

def to_exact(c, K, bits=40):
    A = [[Fr(int(round(v * 2 ** bits)), 2 ** bits) for v in row] for row in c]
    for k in range(K):
        A[k][-1] = A[(k + 1) % K][0]
    return A

def job(args):
    mu1s, mu2s, Xts, K, out_dir, alpha = args
    fn = os.path.join(out_dir, f"iv_{mu1s}_{mu2s}.json".replace("/", "s"))
    if os.path.exists(fn):
        return json.load(open(fn))["resume"]
    t = time.time()
    mu1, mu2, Xt = float(Fr(mu1s)), float(Fr(mu2s)), float(Fr(Xts))
    U = va.rays(K) if alpha == 0 else va.rays_adaptive((mu1 + mu2) / 2, K, alpha)
    K = len(U)
    ok, best, (cA, cB) = va.certify_iv2(mu1, mu2, K=K, Xt=Xt, U=U)
    tf = time.time() - t
    rec = {"mu1": mu1s, "mu2": mu2s, "X": Xts, "K": K, "p": 3, "flottant_ok": bool(ok), "X_atteint": float(best) if best else None,
           "t_flottant_s": tf}
    if ok:
        A, B = to_exact(cA, K), to_exact(cB, K)
        t2 = time.time()
        Uex = [(Fr(int(round(u[0] * 2 ** 24)), 2 ** 24), Fr(int(round(u[1] * 2 ** 24)), 2 ** 24)) for u in U]
        v = vx.verify(Uex, A, B, Fr(mu1s), Fr(mu2s), Fr(Xts))
        rec.update({"exact_ok": bool(v[0]), "exact_info": v[1], "profondeur": v[2], "t_exact_s": time.time() - t2,
                    "rayons": [[str(x) for x in u] for u in Uex], "cA": [[str(x) for x in r] for r in A], "cB": [[str(x) for x in r] for r in B]})
    else:
        rec.update({"exact_ok": False})
    rec["resume"] = {k: rec[k] for k in ("mu1", "mu2", "flottant_ok", "exact_ok", "X_atteint", "t_flottant_s")}
    json.dump(rec, open(fn + ".tmp", "w"))
    os.replace(fn + ".tmp", fn)
    print(json.dumps(rec["resume"]), flush=True)
    return rec["resume"]

if __name__ == "__main__":
    ivs = json.load(open(sys.argv[1]))
    out_dir = sys.argv[2]
    Xt = sys.argv[3] if len(sys.argv) > 3 else "202349/100000"
    nproc = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    K = int(sys.argv[5]) if len(sys.argv) > 5 else 1000
    alpha = float(sys.argv[6]) if len(sys.argv) > 6 else 0.5
    os.makedirs(out_dir, exist_ok=True)
    with Pool(nproc) as pool:
        res = pool.map(job, [(a, b, Xt, K, out_dir, alpha) for a, b in ivs], chunksize=1)
    json.dump(res, open(os.path.join(out_dir, "resume.json"), "w"), indent=1)
