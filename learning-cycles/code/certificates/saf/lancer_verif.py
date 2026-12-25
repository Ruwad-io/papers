#!/usr/bin/env python3
"""Pilote de la certification rigoureuse de la chaine de h-ensembles SAF (resume.json).

Pour chaque relation (S, C, K) de resume.json : saf_verif.verify (conditions C1, C2 par CAPD, decoupage adaptatif).
Puis disjonction exacte (rationnels) des h-ensembles deux a deux. Resultat : verif_resume.json, journal verif_log.txt.

Usage : python3 lancer_verif.py [--ncpu 4] [--ordre 20] [--relation N6:N7]
"""
import json, os, sys, time, itertools, argparse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import saf_verif as sv

ici = os.path.dirname(os.path.abspath(__file__))
ap = argparse.ArgumentParser()
ap.add_argument('--ncpu', type=int, default=os.cpu_count() or 4)
ap.add_argument('--ordre', type=int, default=20)
ap.add_argument('--relation', default=None, help='ne verifier que S:C')
ap.add_argument('--maxdepth', type=int, default=30)
a = ap.parse_args()

R = json.load(open(os.path.join(ici, 'resume.json')))
H = R['hsets']
cbin = os.path.join(ici, 'couvre_saf')
params = os.path.join(ici, 'params.txt')
logf = open(os.path.join(ici, 'verif_log.txt'), 'a')


def log(m):
    s = time.strftime('%Y-%m-%d %H:%M:%S ') + m
    print(s, flush=True); logf.write(s + '\n'); logf.flush()


sortie = os.path.join(ici, 'verif_resume.json')
res = json.load(open(sortie)) if os.path.exists(sortie) else {'relations': {}, 'disjonction': None}
res['capd'] = 'CAPD 6.1.0, github.com/CAPDGroup/CAPD, sans multiprecision'
res['ordre_taylor'] = a.ordre

# l'appel de run_par dans verify utilise order=20 par defaut ; on le fixe ici
_rp = sv.run_par
sv.run_par = lambda cbin_, p, Hs, Ht, K, boxes, ncpu, order=a.ordre: _rp(cbin_, p, Hs, Ht, K, boxes, ncpu, order)

for S, C, K in R['relations']:
    nom = f'{S}=>{C}'
    if a.relation and a.relation != f'{S}:{C}':
        continue
    if res['relations'].get(nom, {}).get('prouve'):
        log(f'{nom} deja prouve, saute'); continue
    log(f'{nom} (P^{K}) : debut')
    t0 = time.time()
    ok, info, nb = sv.verify(cbin, params, H[S], H[C], K, ncpu=a.ncpu, maxdepth=a.maxdepth, log=log)
    dt = time.time() - t0
    log(f'{nom} : {"PROUVE" if ok else "ECHEC"} ; {nb} boites ; {dt:.0f} s ; {info}')
    res['relations'][nom] = {'prouve': bool(ok), 'boites': nb, 'secondes': round(dt),
                             'info': {str(k): v for k, v in info.items()} if isinstance(info, dict) and ok else repr(info)}
    if ok:
        res['relations'][nom]['info']['signes'] = {str(k): v for k, v in info['signes'].items()}
    json.dump(res, open(sortie, 'w'), indent=1, default=str)

if not a.relation:
    noms = sorted(H)
    paires = {f'{p}|{q}': sv.disjoint(H[p], H[q]) for p, q in itertools.combinations(noms, 2)}
    res['disjonction'] = {'toutes': all(paires.values()), 'paires': paires}
    log(f'disjonction exacte : {sum(paires.values())}/{len(paires)} paires disjointes')
    toutes = len(res['relations']) == len(R['relations']) and all(v['prouve'] for v in res['relations'].values())
    res['chaine_prouvee'] = bool(toutes and res['disjonction']['toutes'])
    log('CHAINE PROUVEE' if res['chaine_prouvee'] else 'chaine NON prouvee')
    json.dump(res, open(sortie, 'w'), indent=1, default=str)
