"""Vérification rigoureuse (CAPD) d'une chaîne de recouvrements pour l'application de premier retour P.

Système : particule chargée (masse 1) autour d'un trou noir de Schwarzschild (M = 1) dans le champ
uniforme de Wald, b = qB/2, moment L, énergie E ; niveau H = -1/2.
Section Sigma+ = {theta = pi/2, p_theta > 0}, coordonnées (r, p_r).

Un « h-ensemble » X est un parallélogramme {c + M (u, v) : u dans [u0, u1], v dans [v0, v1]}
(c, M, bornes : doubles exacts, lus en hexadécimal dans le certificat JSON).
Pour chaque relation X => Y du certificat on vérifie, avec wald_seg (CAPD, arithmétique d'intervalles) :
  (X) les deux côtés {u = u0} et {u = u1} de X ont des images P(.) de coordonnée U (dans le repère de Y)
      strictement à gauche de [U0, U1] pour l'un et strictement à droite pour l'autre ;
  (E) pour toute boîte de X : si U(P(boîte)) rencontre [U0, U1], alors V(P(boîte)) est dans ]V0, V1[.
Ces deux conditions entraînent que P étire X sur Y le long des chemins (lemme 1 de THEORIE.md).
Toutes les comparaisons se font entre bornes d'intervalles (doubles) et bornes du certificat (doubles) :
pas d'arrondi. Les subdivisions sont déterministes (moitiés exactes en binaire).

Usage : python3 verif_chaine.py certificat.json chemin/vers/wald_seg [ordre] [mode c0|c1] [journal.json]
"""
import json, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

def fx(s): return float.fromhex(s)

def load(path):
    C = json.load(open(path))
    sets = {}
    for k, v in C["sets"].items():
        sets[k] = dict(c=[fx(x) for x in v["c"]], M=[[fx(x) for x in row] for row in v["M"]],
                       u=[fx(x) for x in v["u"]], v=[fx(x) for x in v["v"]])
    return C, sets

def frstr(S):
    c, M = S["c"], S["M"]
    return f"{c[0]!r} {c[1]!r} {M[0][0]!r} {M[0][1]!r} {M[1][0]!r} {M[1][1]!r}"

def run_boxes(binary, header, mode, lines, nproc=4):
    chunks = [lines[k::nproc] for k in range(nproc)]
    def work(ch):
        if not ch: return {}
        out = subprocess.run([binary, mode], input=header + "\n" + "".join(ch), capture_output=True, text=True).stdout
        res = {}
        for ln in out.splitlines():
            t = ln.split()
            res[t[0]] = tuple(float(x) for x in t[2:8]) if (len(t) >= 8 and t[1] == "OK") else " ".join(t[1:])
        return res
    res = {}
    with ThreadPoolExecutor(nproc) as ex:
        for r in ex.map(work, chunks): res.update(r)
    return res

def grid(lo, hi, n):
    return [(lo + (hi - lo) * k / n if k > 0 else lo, lo + (hi - lo) * (k + 1) / n if k < n - 1 else hi) for k in range(n)]

def check_relation(binary, header, mode, S, T, nu=4, nv=4, max_depth=10):
    (ul, uh), (vl, vh) = S["u"], S["v"]
    (tul, tuh), (tvl, tvh) = T["u"], T["v"]
    fS, fT = frstr(S), frstr(T)
    st = {"boites": 0, "Vmax": 0.0, "ecarts_X": [], "echecs": []}
    signs = {"L": set(), "R": set()}
    def run(kind, boxes, depth):
        if not boxes: return True
        lines = [f"{kind}{k} 0 1 1 0 1 1 {b[0]!r} {b[1]!r} {b[2]!r} {b[3]!r} {fS} {fT}\n" for k, b in enumerate(boxes)]
        res = run_boxes(binary, header, mode, lines)
        bad = []
        for k, b in enumerate(boxes):
            r = res.get(f"{kind}{k}")
            ok = False
            if isinstance(r, tuple):
                Ulo, Uhi, Vlo, Vhi = r[:4]
                if kind == "E":
                    if Uhi < tul or Ulo > tuh: ok = True
                    elif tvl < Vlo and Vhi < tvh:
                        ok = True; st["Vmax"] = max(st["Vmax"], abs(Vlo), abs(Vhi))
                else:
                    if Uhi < tul: signs[kind].add(-1); ok = True; st["ecarts_X"].append(tul - Uhi)
                    elif Ulo > tuh: signs[kind].add(1); ok = True; st["ecarts_X"].append(Ulo - tuh)
            if ok: st["boites"] += 1
            else: bad.append((b, r))
        if not bad: return True
        if depth >= max_depth:
            st["echecs"] += [(kind, b, r) for b, r in bad[:3]]
            return False
        nb = []
        for (a, b2, c, d), _ in bad:
            um, vm = 0.5 * (a + b2), 0.5 * (c + d)
            if kind == "E": nb += [(a, um, c, vm), (um, b2, c, vm), (a, um, vm, d), (um, b2, vm, d)]
            else: nb += [(a, b2, c, vm), (a, b2, vm, d)]
        return run(kind, nb, depth + 1)
    t0 = time.time()
    okE = run("E", [(a, b, c, d) for (a, b) in grid(ul, uh, nu) for (c, d) in grid(vl, vh, nv)], 0)
    okL = run("L", [(ul, ul, c, d) for (c, d) in grid(vl, vh, nv)], 0)
    okR = run("R", [(uh, uh, c, d) for (c, d) in grid(vl, vh, nv)], 0)
    okX = okL and okR and len(signs["L"]) == 1 and len(signs["R"]) == 1 and signs["L"] != signs["R"]
    st["ecart_X_min"] = min(st["ecarts_X"]) if st["ecarts_X"] else None
    del st["ecarts_X"]
    st.update(E=okE, X=okX, signes={k: sorted(v) for k, v in signs.items()}, secondes=round(time.time() - t0, 1),
              marge_V=(min(tvh, -tvl) - st["Vmax"]))
    return st

def disjoint_same_frame(A, B):
    """Deux h-ensembles de même centre et même repère sont disjoints si leurs boîtes (u, v) le sont."""
    if A["c"] != B["c"] or A["M"] != B["M"]: return None
    return A["u"][1] < B["u"][0] or B["u"][1] < A["u"][0] or A["v"][1] < B["v"][0] or B["v"][1] < A["v"][0]

def main():
    cert, binary = sys.argv[1], sys.argv[2]
    C, sets = load(cert)
    p = C["parametres"]
    order = int(sys.argv[3]) if len(sys.argv) > 3 else p["ordre_taylor"]
    mode = sys.argv[4] if len(sys.argv) > 4 else "c0"
    header = f"{p['L'][0]} {p['L'][1]} {p['b'][0]} {p['b'][1]} {p['E2'][0]} {p['E2'][1]} {order}"
    journal = {"en_tete": header, "mode": mode, "relations": {}}
    tout = True
    for (a, b) in C["relations"]:
        r = check_relation(binary, header, mode, sets[a], sets[b])
        journal["relations"][f"{a}=>{b}"] = r
        ok = r["E"] and r["X"]
        tout &= ok
        print(f"{a} => {b} : {'OK' if ok else 'ECHEC'}  boîtes={r['boites']}  Vmax={r['Vmax']:.3e}  marge_V={r['marge_V']:.3e}  écart_X_min={r['ecart_X_min']}  ({r['secondes']} s)", flush=True)
    dj = disjoint_same_frame(sets["N0"], sets["A0"])
    journal["N0_A0_disjoints"] = dj
    print("N0 et A0 disjoints :", dj)
    tout &= bool(dj)
    journal["verdict"] = tout
    print("VERDICT :", "toutes les relations sont vérifiées" if tout else "ÉCHEC")
    if len(sys.argv) > 5:
        json.dump(journal, open(sys.argv[5], "w"), indent=1, default=str)
    sys.exit(0 if tout else 1)

if __name__ == "__main__":
    main()
