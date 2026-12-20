# Preuve de l'orbite périodique de Lorenz r = 18 (THEORIE.md §10)

Fil Opus du 18 déc. 2026, soir. Tout est en rationnels exacts ; calculs faits via Claude Science (cloud), rapatriés ici.

Ordre de relance (dans ce dossier, PYTHONPATH = ce dossier ; ~10 min sur 4 cœurs) :
1. `python lorenz_injectivite.py`                → injectivite_exacte.json (plongement du tube, 919 624 paires)
2. `python lorenz_preuve.py orient`              → preuve_orientation.json
3. `python lorenz_preuve.py theta`               → preuve_theta.json (θ̇ ≥ 33,36)
4. `python lorenz_preuve.py tranches 0,25,34,50,67,75` → preuve_tranches.json
5. `python lorenz_preuve.py lio <face>` pour u+, u−, s+, s− → exactg_*.json ((L), (I), (O) sur le maillage conforme)
6. `python lorenz_preuve.py face <face>`         → preuve_face_*.json (monotonie, pentes)
7. `python lorenz_cone.py <face>` (facultatif)   → cone_*.json (pentes locales)
Synthèse : preuve_synthese.json (λ_u λ_s exact, tout_ok = true, SHA-256 du maillage).

lorenz_maillage_conforme.py doit être importé avant lorenz_exact.build (il remplace lorenz3d.mesh, dont le découpage
n'était pas conforme). maillage_conforme.npz : sommets (entiers / 2^30), tétraèdres, couches.
Rapport du rapporteur IA : RAPPORT-RAPPORTEUR-S10.md (aucune erreur invalidante ; corrections intégrées).
