"""Vérificateur indépendant du rapporteur (écrit sans reprendre le code de verif_chaine.py).

Usage : python3 -I rap_verif.py certificat.json binaire ordre mode nu nv ncotes sortie.json [tests_negatifs]
  - (E) : grille initiale nu x nv sur X, découpage 2x2 des boîtes en échec, profondeur <= 12 ;
  - (X) : chaque côté {u = u0}, {u = u1} découpé en ncotes segments, redécoupage en v ;
  - recouvrement vérifié en rationnels exacts (fractions.Fraction) ;
  - comparaisons faites en rationnels exacts sur les doubles renvoyés ;
  - disjonction N0 / A0 vérifiée par axe séparateur exact (sans supposer même repère).
Le binaire reçoit la variable d'environnement héritée (RAP_HULL=1 pour la version corrigée).
"""
import json, subprocess, sys, os, copy
from fractions import Fraction as Fr
from concurrent.futures import ThreadPoolExecutor

def lire(path):
    C = json.load(open(path))
    fx = float.fromhex
    S = {k: dict(c=[fx(x) for x in v["c"]], M=[[fx(x) for x in r] for r in v["M"]],
                 u=[fx(x) for x in v["u"]], v=[fx(x) for x in v["v"]]) for k, v in C["sets"].items()}
    # contrôle : la relecture hexadécimale est exacte (aller-retour)
    for k, v in C["sets"].items():
        for a, b in zip(v["c"], S[k]["c"]): assert float.fromhex(a).hex() == b.hex()
    return C, S

def repere(s):
    c, M = s["c"], s["M"]
    return " ".join(repr(x) for x in (c[0], c[1], M[0][0], M[0][1], M[1][0], M[1][1]))

def decoupe(lo, hi, n):
    pts = [lo] + [lo + (hi - lo) * k / n for k in range(1, n)] + [hi]
    for a, b in zip(pts, pts[1:]): assert Fr(a) <= Fr(b)
    return list(zip(pts, pts[1:]))

def appel(binaire, entete, mode, boites, src, dst, nproc=4):
    """boites : liste (u0,u1,v0,v1). Renvoie liste de résultats (tuple de 6 floats ou chaîne d'échec)."""
    lignes = [f"k{i} 0 1 1 0 1 1 {b[0]!r} {b[1]!r} {b[2]!r} {b[3]!r} {repere(src)} {repere(dst)}\n" for i, b in enumerate(boites)]
    paquets = [lignes[j::nproc] for j in range(nproc)]
    def run(p):
        if not p: return ""
        return subprocess.run([binaire, mode], input=entete + "\n" + "".join(p), capture_output=True, text=True).stdout
    sortie = {}
    with ThreadPoolExecutor(nproc) as ex:
        for txt in ex.map(run, paquets):
            for ln in txt.splitlines():
                t = ln.split()
                if not t: continue
                assert t[0] not in sortie, "identifiant dupliqué"
                if len(t) == 8 and t[1] == "OK":
                    vals = tuple(float(x) for x in t[2:8])
                    assert vals[0] <= vals[1] and vals[2] <= vals[3]
                    sortie[t[0]] = vals
                else:
                    sortie[t[0]] = "ECHEC " + " ".join(t[1:])
    return [sortie.get(f"k{i}", "ECHEC absent") for i in range(len(boites))]

def verifie_relation(binaire, entete, mode, X, Y, nu, nv, ncotes, pmax=12):
    U0, U1 = Fr(Y["u"][0]), Fr(Y["u"][1]); V0, V1 = Fr(Y["v"][0]), Fr(Y["v"][1])
    rap = dict(boites_E=0, boites_X=0, Vmax=0.0, echecs=[])
    # ---- (E)
    acceptees = []
    file = [(a, b, c, d) for (a, b) in decoupe(*X["u"], nu) for (c, d) in decoupe(*X["v"], nv)]
    prof = 0; okE = True
    while file:
        res = appel(binaire, entete, mode, file, X, Y)
        suivant = []
        for b, r in zip(file, res):
            bon = False
            if isinstance(r, tuple):
                ul, uh, vl, vh = (Fr(x) for x in r[:4])
                if uh < U0 or ul > U1: bon = True
                elif V0 < vl and vh < V1:
                    bon = True; rap["Vmax"] = max(rap["Vmax"], abs(r[2]), abs(r[3]))
            if bon: acceptees.append(b)
            else: suivant.append((b, r))
        if not suivant: break
        if prof >= pmax:
            okE = False; rap["echecs"] += [("E", b, r) for b, r in suivant[:3]]; break
        file = []
        for (a, b2, c, d), _ in suivant:
            um, vm = 0.5 * (a + b2), 0.5 * (c + d)
            assert a <= um <= b2 and c <= vm <= d
            file += [(a, um, c, vm), (um, b2, c, vm), (a, um, vm, d), (um, b2, vm, d)]
        prof += 1
    rap["boites_E"] = len(acceptees)
    # recouvrement exact : somme des aires = aire de X et pas de chevauchement d'intérieurs (boîtes issues d'un
    # découpage dyadique d'une grille : on vérifie l'aire totale et les inclusions)
    if okE:
        aire = sum((Fr(b[1]) - Fr(b[0])) * (Fr(b[3]) - Fr(b[2])) for b in acceptees)
        aireX = (Fr(X["u"][1]) - Fr(X["u"][0])) * (Fr(X["v"][1]) - Fr(X["v"][0]))
        assert all(Fr(X["u"][0]) <= Fr(b[0]) and Fr(b[1]) <= Fr(X["u"][1]) and Fr(X["v"][0]) <= Fr(b[2]) and Fr(b[3]) <= Fr(X["v"][1]) for b in acceptees)
        rap["recouvrement_aire_exacte"] = (aire == aireX)
        okE = okE and rap["recouvrement_aire_exacte"]
    # ---- (X)
    signes = {}
    okX = True
    for cote, uc in (("gauche", X["u"][0]), ("droite", X["u"][1])):
        file = [(uc, uc, c, d) for (c, d) in decoupe(*X["v"], ncotes)]
        signes[cote] = set(); prof = 0; couverts = []
        while file:
            res = appel(binaire, entete, mode, file, X, Y)
            suivant = []
            for b, r in zip(file, res):
                if isinstance(r, tuple) and Fr(r[1]) < U0: signes[cote].add(-1); couverts.append(b)
                elif isinstance(r, tuple) and Fr(r[0]) > U1: signes[cote].add(+1); couverts.append(b)
                else: suivant.append((b, r))
            if not suivant: break
            if prof >= pmax:
                okX = False; rap["echecs"] += [("X", b, r) for b, r in suivant[:3]]; break
            file = []
            for (a, a2, c, d), _ in suivant:
                vm = 0.5 * (c + d); file += [(a, a2, c, vm), (a, a2, vm, d)]
            prof += 1
        longueur = sum(Fr(b[3]) - Fr(b[2]) for b in couverts)
        okX = okX and (longueur == Fr(X["v"][1]) - Fr(X["v"][0]))
        rap["boites_X"] += len(couverts)
    okX = okX and len(signes["gauche"]) == 1 and len(signes["droite"]) == 1 and signes["gauche"] != signes["droite"]
    rap.update(E=okE, X=okX, signes={k: sorted(v) for k, v in signes.items()}, marge_V=float(min(V1, -V0)) - rap["Vmax"])
    return rap

def sommets(s):
    c, M = [Fr(x) for x in s["c"]], [[Fr(x) for x in r] for r in s["M"]]
    out = []
    for u in s["u"]:
        for v in s["v"]:
            out.append((c[0] + M[0][0] * Fr(u) + M[0][1] * Fr(v), c[1] + M[1][0] * Fr(u) + M[1][1] * Fr(v)))
    return [out[0], out[1], out[3], out[2]]

def disjoints(A, B):
    """Axe séparateur exact pour deux parallélogrammes (polygones convexes) : True si disjoints."""
    PA, PB = sommets(A), sommets(B)
    for P in (PA, PB):
        for i in range(4):
            (x1, y1), (x2, y2) = P[i], P[(i + 1) % 4]
            n = (y2 - y1, x1 - x2)
            pa = [n[0] * x + n[1] * y for x, y in PA]; pb = [n[0] * x + n[1] * y for x, y in PB]
            if max(pa) < min(pb) or max(pb) < min(pa): return True
    return False

def main():
    cert, binaire, ordre, mode, nu, nv, nc, sortie = sys.argv[1:9]
    negatifs = len(sys.argv) > 9 and sys.argv[9] == "negatifs"
    C, S = lire(cert)
    p = C["parametres"]
    entete = f"{p['L'][0]} {p['L'][1]} {p['b'][0]} {p['b'][1]} {p['E2'][0]} {p['E2'][1]} {ordre}"
    J = dict(entete=entete, mode=mode, grille=[int(nu), int(nv), int(nc)], RAP_HULL=os.environ.get("RAP_HULL", "0"), relations={})
    tout = True
    rels = [tuple(r) for r in C["relations"]]
    # les deux boucles du certificat doivent être formées de relations du certificat
    for bcl in C["boucles"]:
        for a, b in zip(bcl, bcl[1:]): assert (a, b) in rels
    for a, b in rels:
        r = verifie_relation(binaire, entete, mode, S[a], S[b], int(nu), int(nv), int(nc))
        J["relations"][f"{a}=>{b}"] = r; ok = r["E"] and r["X"]; tout &= ok
        print(f"{a}=>{b}: {'OK' if ok else 'ECHEC'} E={r['E']} X={r['X']} boitesE={r['boites_E']} Vmax={r['Vmax']:.3e} marge_V={r['marge_V']:.3e}", flush=True)
    J["N0_A0_disjoints"] = disjoints(S["N0"], S["A0"]); tout &= J["N0_A0_disjoints"]
    J["verdict"] = tout
    print("N0/A0 disjoints (axe séparateur exact):", J["N0_A0_disjoints"], "| VERDICT:", tout, flush=True)
    if negatifs:
        T = {}
        # (a) cible A1 avec bande V décalée de +3e-8 : (E) doit échouer
        Y = copy.deepcopy(S["A1"]); Y["v"] = [1e-8, 5e-8]
        T["A0=>A1_V_decale"] = verifie_relation(binaire, entete, mode, S["A0"], Y, int(nu), int(nv), int(nc), pmax=4)
        # (b) cible N0 avec U élargi x100 : (X) doit échouer
        Y = copy.deepcopy(S["N0"]); Y["u"] = [100 * Y["u"][0], 100 * Y["u"][1]]
        T["N0=>N0_U_x100"] = verifie_relation(binaire, entete, mode, S["N0"], Y, int(nu), int(nv), int(nc), pmax=4)
        # (c) relation fausse A0 => A2 (saute A1)
        T["A0=>A2_saut"] = verifie_relation(binaire, entete, mode, S["A0"], S["A2"], int(nu), int(nv), int(nc), pmax=4)
        # (d) cible A3 avec V rétréci d'un facteur 2 (demandé ; peut passer ou non)
        Y = copy.deepcopy(S["A3"]); Y["v"] = [0.5 * Y["v"][0], 0.5 * Y["v"][1]]
        T["A2=>A3_V_sur_2"] = verifie_relation(binaire, entete, mode, S["A2"], Y, int(nu), int(nv), int(nc), pmax=6)
        # (e) A0 déplacé pour recouper N0 : la disjonction doit échouer
        A = copy.deepcopy(S["A0"]); A["u"] = [-3e-8, 1e-7]
        T["A0_deplace_disjoint"] = disjoints(S["N0"], A)
        for k, r in T.items():
            if isinstance(r, dict): print(f"TEST NEGATIF {k}: E={r['E']} X={r['X']} signes={r['signes']} Vmax={r['Vmax']:.3e}", flush=True)
            else: print(f"TEST NEGATIF {k}: disjoints={r}", flush=True)
        J["tests_negatifs"] = T
    json.dump(J, open(sortie, "w"), indent=1, default=str)

if __name__ == "__main__":
    main()
