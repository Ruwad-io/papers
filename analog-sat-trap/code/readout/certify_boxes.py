#!/usr/bin/env python3
"""COMPUTER-ASSISTED PROOF (interval arithmetic) of Theorem 1.2 of addendum2.

For the tetrahedron formula (4 parity equations x_a+x_b+x_c = 1 on the triples of {1,2,3,4}), for
each box  s(0) in c + [-rad, rad]^4,  a_m(0) in [1-da, 1+da] (all 16 clauses):
 (i)  validated integration (lohner.py / lohner2.py: Taylor models in the 4 initial parameters,
      orthogonal error frame for (s,D), Lagrange remainders, outward rounding) from x = 1 to X0;
 (ii) on every step, the a priori enclosure of s over the step is checked to have a coordinate with
      upper end <= 0 (so the unique model (+,+,+,+) is not read on that step);
 (iii) at X0 the enclosures of (s, D, alpha, B) are passed to late.check (explicit late-phase lemma,
      Theorem 3.1 of addendum2), which certifies sign(s(x)) = -p for all x >= X0.
Usage: certify_boxes.py c1,c2,c3,c4 rad n_per_dim da X0
  (the box c +- rad*n_per_dim is split into n_per_dim^4 sub-boxes of radius rad).
"""
import sys, time, json
import numpy as np
from ia import I
import lohner as L
import lohner2 as L2
from late import check

EQS = [((0, 1, 2), 1), ((0, 1, 3), 1), ((0, 2, 3), 1), ((1, 2, 3), 1)]


def sign_ok(Ys):
    # model (+,+,+,+) excluded on the step iff some s_i <= 0 throughout
    return np.any(Ys.hi <= 0.0, axis=0)


def main():
    c = np.array([float(v) for v in sys.argv[1].split(',')])
    rad = float(sys.argv[2]); n = int(sys.argv[3]); da = float(sys.argv[4]); X0 = float(sys.argv[5])
    tag = sys.argv[6] if len(sys.argv) > 6 else "run"
    S = L.System(EQS, 4)
    # sub-box centres: c + rad*(2k - (n-1)), k = 0..n-1 in each coordinate (exact in binary if rad is)
    spacing = float(sys.argv[7]) if len(sys.argv) > 7 else 2 * rad      # sub-boxes overlap if spacing < 2 rad
    ks = np.arange(n) - (n - 1) / 2.0
    grid = np.array(np.meshgrid(*[c[i] + spacing * ks for i in range(4)], indexing='ij')).reshape(4, -1)
    nb = grid.shape[1]
    p = -np.sign(c)                  # expected: final spin signs -p... see below
    # Z = P D > 0 with P = diag(p), p = sign of initial spins (D(1) = s(0) for a = 1)
    p = np.sign(c)
    z = L2.to_err_form(S, L.initial(S, grid, np.full(4, rad), da), 4)
    t0 = time.time()
    hfun = lambda x: (0.002 if 1.45 <= x <= 1.85 else 0.01 * x) if x < 3 else 0.02 * x
    z, good, nsteps, x = L2.run(S, z, X0, hfun, 4, 4, sign_ok=sign_ok, verbose=50)
    hs, hD, ha, hB = [b.hull() for b in z[:4]]
    np.savez(f"enclosures_{tag}.npz", X0=X0, grid=grid, rad=rad, da=da, good=good,
             s_lo=hs.lo, s_hi=hs.hi, D_lo=hD.lo, D_hi=hD.hi, al_lo=ha.lo, al_hi=ha.hi, B_lo=hB.lo, B_hi=hB.hi)
    res = []
    for b in range(nb):
        try:
            out = check(EQS, 4, X0, hs[:, b], hD[:, b], ha[:, b], hB[:, b], p)
        except AssertionError as ex:
            out = dict(ok=False, why=f'assertion: {ex}')
        ok = bool(good[b]) and bool(out.get('ok'))
        res.append(dict(centre=grid[:, b].tolist(), transit_ok=bool(good[b]), late_ok=bool(out.get('ok')),
                        why=out.get('why'), sign_margin=out.get('sign_margin'), dhat=out.get('dhat'),
                        kappa=out.get('kappa'), cmin=out.get('cmin'), IE=out.get('IE'), numax=out.get('numax')))
    ncert = sum(1 for r_ in res if r_['transit_ok'] and r_['late_ok'])
    vol = ncert * (2 * rad) ** 4
    summary = dict(c=c.tolist(), rad=rad, n=n, da=da, X0=X0, boxes=nb, certified=ncert, steps=nsteps,
                   seconds=round(time.time() - t0, 1), volume_s=vol, cube_fraction=vol / 16.0,
                   max_width=dict(s=float(hs.width().max()), D=float(hD.width().max()),
                                  alpha=float(ha.width().max()), B=float(hB.width().max())))
    print(json.dumps(summary, indent=1))
    for r_ in res[:5]:
        print(r_)
    fails = [r_ for r_ in res if not (r_['transit_ok'] and r_['late_ok'])]
    for r_ in fails[:5]:
        print("FAIL", r_)
    with open(f"certify_{tag}.json", "w") as fh:
        json.dump(dict(summary=summary, boxes=res), fh, indent=1)


if __name__ == "__main__":
    main()
