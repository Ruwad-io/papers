
"""Replay of a stored certificate.  Nothing is designed here: every object is read from the file and only the
rigorous checks are run (Arb ball arithmetic for the chain, late_strict.check for the gate).

Checked, for the initial set  B0 = { |s_i - s0_i| <= r_s, |a_m - 1| <= d_a }:
 (1) B0 is inside the first section;
 (2) on every segment the inward conditions hold (Segment.verify);
 (3) at every junction the end section is inside the next start section;
 (4) on every segment (cell by cell if needed) some spin is <= 0 on the whole tube;
 (5) the section at t* = 8 log X0 (cell by cell if needed) is inside a box accepted by late_strict.check.
Usage: python check_cert.py CERT.npz
"""
import sys, time, numpy as np
import certio, gate, driver
from segcert import Segment, junction, arb

def check(path, verbose=True):
    z, meta = certio.load(path)
    ts, C, Dv = z['ts'], z['C'], z['Dv']
    n = len(ts) - 1
    assert np.all(C[0] == np.concatenate([meta['s0'], np.ones(16)])) and ts[0] == 0.0
    X0 = meta['X0']; tstar = 8 * arb(X0).log()
    # meta-data are validated: the statement proved is the one displayed
    GE = [[0], [1], [2], [3], list(range(4, 20))]; GL = [list(range(4)), [4], [5], [6], [7], list(range(8, 20))]
    assert meta['groups_early'] == GE and meta['groups_late'] == GL
    assert isinstance(X0, (int, float)) and X0 >= 2
    assert isinstance(meta['r_s'], float) and meta['r_s'] > 0 and isinstance(meta['d_a'], float) and meta['d_a'] >= 0
    pg = meta['p_gate']
    assert len(pg) == 4 and all(v in (-1, 1) for v in pg) and any(v == 1 for v in pg)     # final signs -p: some spin < 0
    assert len(meta['s0']) == 4 and len(meta['ngroups']) == n and len(meta['ncell_read']) == n
    assert all(g in (5, 6) for g in meta['ngroups']) and all(isinstance(c, int) and c >= 0 for c in meta['ncell_read'])
    assert isinstance(meta['ncell_gate'], int) and meta['ncell_gate'] >= 1
    for key in ('C', 'Dv'): assert z[key].shape == (n + 1, 20)
    for key in ('M0', 'M1', 'D0', 'D1'): assert z[key].shape == (n, 20, 20)
    assert z['rho_s'].shape == (n, 6) and z['rho_e'].shape == (n, 6) and np.all(np.diff(ts) > 0)
    assert arb(float(ts[n - 1])) < tstar and tstar < arb(float(ts[n]))
    prev = None; t0 = time.time()
    for k in range(n):
        ng = meta['ngroups'][k]
        groups = meta['groups_early'] if ng == 5 else meta['groups_late']
        seg = Segment(ts[k], ts[k + 1], C[k], C[k + 1], Dv[k], Dv[k + 1], z['M0'][k], z['M1'][k], z['D0'][k], z['D1'][k], groups)
        rs = [float(v) for v in z['rho_s'][k][:ng]]; re = [float(v) for v in z['rho_e'][k][:ng]]
        need = driver.initial_radii(seg, meta['r_s'], meta['d_a']) if prev is None else junction(prev, re_prev, seg)
        assert all(a <= b for a, b in zip(need, rs)), ('inclusion fails', k)            # (1), (3)
        ok, info = seg.verify(rs, re)
        assert ok, ('inward condition fails', k, info)                                  # (2)
        rmax = [max(a, b) for a, b in zip(rs, re)]
        nr = meta['ncell_read'][k]
        assert (len(info['nonpos']) > 0) if nr == 0 else driver.spin_nonpos(seg, rmax, nr), ('no-read fails', k)   # (4)
        prev, re_prev = seg, re
    rows = gate.coord_rows(X0); worst = None
    for cell in gate.cells(prev, rmax, meta['ncell_gate']):
        box = gate.section_box(prev, rmax, tstar, rows, cell)
        out = gate.gate_check(box, X0, np.array(meta['p_gate']))
        assert out.get('ok'), ('gate fails', out.get('why'))                            # (5)
        worst = out['sign_margin'] if worst is None else min(worst, out['sign_margin'])
    res = dict(path=path, ok=True, segments=n, sign_margin=float(worst), seconds=time.time() - t0)
    if verbose: print(res)
    return res

def check_safe(path):
    try:
        return check(path, verbose=False)
    except Exception as ex:
        import traceback
        return dict(path=path, ok=False, why=repr(ex)[:300], tb=traceback.format_exc()[-500:])

def check_many(paths, procs=4):
    import multiprocessing as mp
    with mp.get_context('fork').Pool(procs) as pool:
        return pool.map(check_safe, paths, chunksize=1)

if __name__ == '__main__':
    check(sys.argv[1])
