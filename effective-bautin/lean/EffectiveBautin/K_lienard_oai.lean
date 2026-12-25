import EffectiveBautin.K_lienard
import EffectiveBautin.OAI.Analysis.LienardCycles.Main

/-!
# Article K — section `sec:lienard`, énoncés sur les orbites (vocabulaire OAI)

Ce fichier relie la section Liénard de l'article K à l'infrastructure EDO portée depuis
`github.com/openai/math` (`EffectiveBautin.OAI.Analysis.LienardCycles.*`, licence Apache 2.0) :
`vectorField F z = (y - F(x), -x)`, `IsSolution`, `IsPeriodicOrbit` (orbite non constante d'une
solution globale `T`-périodique), `IsLimitCycle` (orbite périodique isolée parmi les orbites
périodiques), `OAI.QuinticLienard.main`.

Conventions : `F : Polynomial ℝ`, le système est `ẋ = y - F(x)`, `ẏ = -x` (`eq:lie-system`).
L'article suppose `F(0) = 0` (`F = a₁x + … + a_m x^m`) : c'est l'hypothèse `F.coeff 0 = 0`.

Contenu :
* `lie_energy_orbit` : **`lie:energy`** dans le vocabulaire OAI (aucune orbite périodique ne
  rencontre le disque fermé `D̄(ρ)` quand `|a₁| ≥ ρ/(1-ρ)`), et ses conséquences de comptage
  (`lie_energy_count`, `lie_energy_limitCycles`) : c'est la dernière clause de `thm:lienardA(2)`
  et de `thm:lienardB`.
* `even_reflect`, `even_mirror`, `even_periodic_of_two_crossings`,
  `even_isPeriodicOrbit_of_two_crossings` : l'argument de réversibilité de la preuve de
  **`lie:weights(2)`** (et de `thm:lienardA(1)`) : si `F` est pair, `(x,y)(t) ↦ (-x(-t), y(-t))`
  envoie solutions sur solutions, et une solution qui rencontre deux fois l'axe `x = 0` est
  périodique (de période `2(t₁ - t₀)`).
* `limitCycles_meeting_disc_le_two` : conséquence directe du théorème cité `[OAIquintic]`
  (porté et vérifié ici) pour `deg F ≤ 5`.
-/

namespace EffectiveBautin.LienardOAI

open OAI.QuinticLienard Set

/-- Le disque fermé `D̄(ρ) = {x² + y² ≤ ρ²}`. -/
def closedDisc (ρ : ℝ) : Set Plane := {p | p.1 ^ 2 + p.2 ^ 2 ≤ ρ ^ 2}

/-- Si `F(0) = 0`, alors `F(x) = x · G(x)` avec `G(x) = Σ_{k < deg F + 1} a_{k+1} x^k`. -/
lemma eval_eq_mul_sum (F : Polynomial ℝ) (h0 : F.coeff 0 = 0) (x : ℝ) :
    F.eval x = x * ∑ k ∈ Finset.range (F.natDegree + 1), F.coeff (k + 1) * x ^ k := by
  rw [Polynomial.eval_eq_sum_range' (n := F.natDegree + 1 + 1) (by omega), Finset.sum_range_succ',
    h0, Finset.mul_sum]
  simp only [zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **`lie:energy`** (vocabulaire OAI). Soit `F` un polynôme réel avec `F(0) = 0`,
`|a_k| ≤ 1` pour `k ≥ 2`, `0 < ρ < 1` et `|a₁| ≥ ρ/(1-ρ)`. Alors toute orbite périodique de
`ẋ = y - F(x)`, `ẏ = -x` reste hors du disque fermé `D̄(ρ)`.

Énoncé de l'article : « no periodic orbit of (eq:lie-system) meets the closed disc `D̄(ρ)` ».
Écart : aucun (le degré `m` est quelconque ; `F(0) = 0` est la convention de l'article). -/
theorem lie_energy_orbit (F : Polynomial ℝ) (h0 : F.coeff 0 = 0)
    (ha : ∀ k, 2 ≤ k → |F.coeff k| ≤ 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ha1 : ρ / (1 - ρ) ≤ |F.coeff 1|) {C : Set Plane} (hC : IsPeriodicOrbit F C) :
    ∀ p ∈ C, ρ ^ 2 < p.1 ^ 2 + p.2 ^ 2 := by
  obtain ⟨z, T, hz, hT, hp, hn, rfl⟩ := hC
  rintro _ ⟨t, rfl⟩
  refine lie_energy (F.natDegree + 1) (by omega) F.coeff ρ ha hρ0 hρ1 ha1
    (fun t => (z t).1) (fun t => (z t).2) T hT (fun t => ?_) (fun t => hz.y_deriv t)
    (fun t => congrArg Prod.fst (hp t)) (fun t => congrArg Prod.snd (hp t)) ?_ t
  · have h := hz.x_deriv t
    rwa [eval_eq_mul_sum F h0] at h
  · by_contra hcon
    push Not at hcon
    obtain ⟨s, u, hsu⟩ := hn
    exact hsu ((Prod.ext (hcon s).1 (hcon s).2).trans (Prod.ext (hcon u).1 (hcon u).2).symm)

/-- `lie:energy`, forme « disque » : une orbite périodique ne rencontre pas `D̄(ρ)`. -/
theorem lie_energy_disjoint (F : Polynomial ℝ) (h0 : F.coeff 0 = 0)
    (ha : ∀ k, 2 ≤ k → |F.coeff k| ≤ 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ha1 : ρ / (1 - ρ) ≤ |F.coeff 1|) {C : Set Plane} (hC : IsPeriodicOrbit F C) :
    C ∩ closedDisc ρ = ∅ := by
  ext p
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hp hd
  have := lie_energy_orbit F h0 ha hρ0 hρ1 ha1 hC p hp
  change p.1 ^ 2 + p.2 ^ 2 ≤ ρ ^ 2 at hd
  linarith

/-- Clause finale de `thm:lienardA(2)` / `thm:lienardB` : si `|a₁| ≥ ρ/(1-ρ)`, l'ensemble des
orbites périodiques qui rencontrent `D̄(ρ)` est vide (son cardinal est `0`). -/
theorem lie_energy_count (F : Polynomial ℝ) (h0 : F.coeff 0 = 0)
    (ha : ∀ k, 2 ≤ k → |F.coeff k| ≤ 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ha1 : ρ / (1 - ρ) ≤ |F.coeff 1|) :
    {C : Set Plane | IsPeriodicOrbit F C ∧ (C ∩ closedDisc ρ).Nonempty}.encard = 0 := by
  rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  rintro C ⟨hC, hne⟩
  rw [lie_energy_disjoint F h0 ha hρ0 hρ1 ha1 hC] at hne
  exact Set.not_nonempty_empty hne

/-- Idem pour les cycles limites. -/
theorem lie_energy_limitCycles (F : Polynomial ℝ) (h0 : F.coeff 0 = 0)
    (ha : ∀ k, 2 ≤ k → |F.coeff k| ≤ 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ha1 : ρ / (1 - ρ) ≤ |F.coeff 1|) :
    {C : Set Plane | IsLimitCycle F C ∧ (C ∩ closedDisc ρ).Nonempty}.encard = 0 := by
  apply le_antisymm _ zero_le
  rw [← lie_energy_count F h0 ha hρ0 hρ1 ha1]
  exact Set.encard_le_encard fun C hC => ⟨hC.1.1, hC.2⟩

/-! ### Réversibilité dans le cas pair (`lie:weights(2)`, `thm:lienardA(1)`) -/

/-- `F` est pair : tous ses coefficients d'indice impair sont nuls. -/
def IsEvenPoly (F : Polynomial ℝ) : Prop := ∀ k, Odd k → F.coeff k = 0

/-- Si `F` est pair, `F(-x) = F(x)`, i.e. `polynomialReflect F = F` (notation OAI). -/
lemma even_reflect {F : Polynomial ℝ} (hF : IsEvenPoly F) : polynomialReflect F = F := by
  apply Polynomial.funext
  intro x
  simp only [polynomialReflect, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_pow]
  · rw [hF k hk, zero_mul, zero_mul]

/-- Miroir (preuve de `lie:weights(2)`) : si `F` est pair et si la solution `z` coupe l'axe
`x = 0` au temps `c`, alors `z(c + u) = (-x(c - u), y(c - u))` pour tout `u`. -/
theorem even_mirror {F : Polynomial ℝ} (hF : IsEvenPoly F) {z : ℝ → Plane}
    (hz : IsSolution F z) {c : ℝ} (hc : (z c).1 = 0) (u : ℝ) :
    z (c + u) = (-(z (c - u)).1, (z (c - u)).2) := by
  have hs := hz.shift c
  have hw : IsSolution F (reverseX fun s => z (s + c)) := by
    have := hs.reverseX
    rwa [even_reflect hF] at this
  have h0 : (reverseX fun s => z (s + c)) 0 = (fun s => z (s + c)) 0 := by
    simp only [reverseX, neg_zero, zero_add, hc]
    exact Prod.ext (by simp [hc]) rfl
  have he := hw.eq_of_eq hs h0
  have := congrFun he u
  simp only [reverseX] at this
  rw [show c + u = u + c by ring, ← this, show c - u = -u + c by ring]

/-- **Réversibilité, cas pair** : si `F` est pair et si une solution coupe l'axe `x = 0` à deux
instants `t₀ < t₁`, elle est périodique de période `2(t₁ - t₀)`. C'est l'argument « its mirror
image closes it » de la preuve de `lie:weights(2)`. -/
theorem even_periodic_of_two_crossings {F : Polynomial ℝ} (hF : IsEvenPoly F) {z : ℝ → Plane}
    (hz : IsSolution F z) {t₀ t₁ : ℝ} (h₀ : (z t₀).1 = 0) (h₁ : (z t₁).1 = 0) :
    Function.Periodic z (2 * (t₁ - t₀)) := by
  intro t
  have e1 := even_mirror hF hz h₁ (t + t₁ - 2 * t₀)
  have e0 := even_mirror hF hz h₀ (t₀ - t)
  rw [show t₁ + (t + t₁ - 2 * t₀) = t + 2 * (t₁ - t₀) by ring,
    show t₁ - (t + t₁ - 2 * t₀) = t₀ + (t₀ - t) by ring, e0,
    show t₀ - (t₀ - t) = t by ring] at e1
  rw [e1]
  simp

/-- Conséquence : une solution non constante qui coupe deux fois l'axe `x = 0` décrit une orbite
périodique (`IsPeriodicOrbit`, au sens OAI). -/
theorem even_isPeriodicOrbit_of_two_crossings {F : Polynomial ℝ} (hF : IsEvenPoly F)
    {z : ℝ → Plane} (hz : IsSolution F z) (hn : ∃ s t, z s ≠ z t) {t₀ t₁ : ℝ} (h01 : t₀ < t₁)
    (h₀ : (z t₀).1 = 0) (h₁ : (z t₁).1 = 0) : IsPeriodicOrbit F (Set.range z) :=
  ⟨z, 2 * (t₁ - t₀), hz, by linarith, even_periodic_of_two_crossings hF hz h₀ h₁, hn, rfl⟩

/-- Unicité (OAI `IsPeriodicOrbit.eq_of_common`) : deux orbites périodiques qui ont un point
commun coïncident ; c'est ce qui rend injective l'application « orbite ↦ point de passage » de
`lie:confinement(3)`. -/
theorem periodicOrbit_eq_of_common {F : Polynomial ℝ} {C D : Set Plane}
    (hC : IsPeriodicOrbit F C) (hD : IsPeriodicOrbit F D) {p : Plane} (hp : p ∈ C)
    (hq : p ∈ D) : C = D :=
  hC.eq_of_common hD hp hq

/-! ### Le théorème cité `[OAIquintic]` -/

/-- Conséquence directe de `OAI.QuinticLienard.main` (porté et vérifié dans ce dépôt) : pour
`deg F ≤ 5`, au plus deux cycles limites rencontrent `D̄(ρ)` (pour tout `ρ`). Pour `N = 2`
(`m = 5`) c'est la borne `N` de `thm:lienardA(2)` restreinte aux cycles limites ; l'article affirme
davantage (toutes les orbites périodiques qui rencontrent `D̄(ρ₂)` sont des cycles limites, en
nombre `≤ N` avec multiplicités). -/
theorem limitCycles_meeting_disc_le_two (F : Polynomial ℝ) (hF : F.degree ≤ 5) (ρ : ℝ) :
    {C : Set Plane | IsLimitCycle F C ∧ (C ∩ closedDisc ρ).Nonempty}.encard ≤ 2 :=
  (Set.encard_le_encard fun C (hC : C ∈ {C : Set Plane | IsLimitCycle F C ∧ (C ∩ closedDisc ρ).Nonempty}) => hC.1).trans (OAI.QuinticLienard.main.1 F hF)

end EffectiveBautin.LienardOAI

#print axioms EffectiveBautin.LienardOAI.lie_energy_orbit
#print axioms EffectiveBautin.LienardOAI.lie_energy_count
#print axioms EffectiveBautin.LienardOAI.lie_energy_limitCycles
#print axioms EffectiveBautin.LienardOAI.even_periodic_of_two_crossings
#print axioms EffectiveBautin.LienardOAI.even_isPeriodicOrbit_of_two_crossings
#print axioms EffectiveBautin.LienardOAI.limitCycles_meeting_disc_le_two
#print axioms OAI.QuinticLienard.main
