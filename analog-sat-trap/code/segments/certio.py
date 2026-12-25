
"""Storage of a certificate (all floats exactly, npz) and its meta-data."""
import json, numpy as np

def save(res, path):
    S = res['segments']
    n = len(S)
    ts = np.array([S[0]['t0']] + [d['t1'] for d in S])
    C = np.array([S[0]['c0']] + [d['c1'] for d in S]); Dv = np.array([S[0]['d0']] + [d['d1'] for d in S])
    for k in range(n - 1):
        assert S[k]['t1'] == S[k + 1]['t0'] and S[k]['c1'] == S[k + 1]['c0'] and S[k]['d1'] == S[k + 1]['d0']
    nlate = [len(d['groups']) for d in S]
    meta = dict(s0=res['s0'], r_s=res['r_s'], d_a=res['d_a'], X0=res['X0'], p_gate=res['p_gate'], ncell_gate=res['ncell_gate'],
                ngroups=nlate, ncell_read=[d['ncell_read'] for d in S],
                groups_early=[[0], [1], [2], [3], list(range(4, 20))],
                groups_late=[list(range(4)), [4], [5], [6], [7], list(range(8, 20))])
    for d in S:
        assert d['groups'] == (meta['groups_early'] if len(d['groups']) == 5 else meta['groups_late'])
    np.savez_compressed(path, ts=ts, C=C, Dv=Dv,
                        M0=np.array([d['M0'] for d in S]), M1=np.array([d['M1'] for d in S]),
                        D0=np.array([d['D0'] for d in S]), D1=np.array([d['D1'] for d in S]),
                        rho_s=np.array([d['rho_s'] + [0.0] * (6 - len(d['rho_s'])) for d in S]),
                        rho_e=np.array([d['rho_e'] + [0.0] * (6 - len(d['rho_e'])) for d in S]),
                        meta=np.array(json.dumps(meta)))

def load(path):
    with np.load(path, allow_pickle=False) as f:
        z = {k: f[k] for k in f.files}          # decompress every array once
    meta = json.loads(str(z['meta']))
    return z, meta
