# tests (dernier tour, article J)

Scripts exécutés avec l'outil de calcul Claude Science (noyau Python neuf), 18 déc. 2026.
Les scripts d'origine de l'article (`test_rs_template.py`, etc.) ne figuraient pas dans la copie
en lecture seule fournie ; ils ne sont donc ni repris ni ré-exécutés ici.

- `test_closure_general.py` → `test_closure_general.out` : procédure du lemme `lem:invariant` exécutée
  exactement (220 circuits réels croissants aléatoires, univers de 5 à 7 éléments, arité 2–3) ; vérifie
  l'invariant, l'absence de tournesol robuste parmi les certificats, la masse retirée, la borne raffinée
  Pr[Y ∈ E_D] < ε·2^{-|D|}, et les deux branches de `thm:closure`(a) à chaque seuil de chaque porte
  (922 cas avec κ empirique > 1).
- `test_odd_expander.py` → `.out` : lemme `lem:odd` (un sommet de plus), exhaustif sur 39 multigraphes
  bipartis réguliers aléatoires (ordres 8 à 14) ; inégalités de coupe, ε(G') ≥ min(ε(G)/2, d), borne
  ε(G) ≥ (d − θ₂)/2.
- `test_amplitude_promise.py` → `.out` : (1) gabarit du lemme `lem:or` construit en 3-CNF stricte pour
  q = 4 (partie Reed–Solomon remplacée par des chaînes de XOR), modèles comptés par DPLL : nombre de
  modèles = Σ_b #{P : Γ(P) ⊆ X_b}, et « un bloc = un graphe, les autres sans graphe ⇒ exactement un
  modèle » ; (2) forme « promesse » du lemme d'accumulation par programmation linéaire (160 instances
  réalisables, minimum du rapport = 1,0000, donc borne atteinte) ; (3) arithmétique du choix de q dans la
  preuve de `thm:amplitude` et constantes du lemme `lem:graphbound`.

Ces tests ne prouvent ni les asymptotiques ni les résultats cités (CKR, PR17, MSS).
