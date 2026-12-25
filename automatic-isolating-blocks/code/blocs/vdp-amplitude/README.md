# Van der Pol : borne haute certifiée de l'amplitude (18 déc. 2026)

- `THEORIE_s11.md` : énoncés et preuve (aussi ajouté à ../THEORIE.md, §11).
- `vdp_amp.py` (LP, vérification exacte), `planar.py` (Bernstein, rayons), `vdp_intervalles.py` (recherche + certification par intervalle, parallèle).
- `verif_independante.py` : second vérificateur exact, indépendant. Relancer :
  `python verif_independante.py certificats/couverture_1_10.json 4 sortie.json` (~30 s sur 4 cœurs) → `100 True 2.0597940009…`
- Recalculer la couverture : `python vdp_intervalles.py 1 2 1/20 8000 2.06 4 a.json` puis `python vdp_intervalles.py 2 10 1/10 8000 2.06 4 b.json` (~77 min sur 4 cœurs).
- `certificats/` : couverture_1_10.json (100 polygones, SHA-256 e6fa095771ba43723fddebd6067b2aadd8127a0b1d5451256ccdcc8223d2181c), verif_independante_1_10.json, vdp_mu3.3_ext.json (A(3,3) ≤ 2,02893), test_intervalles*.json.
- `vdp_sweep.py` : balayage local (prototype, non concluant).
- `ha-qh/` : essai HA = QH sur Lorenz (résultat négatif, flottant).
