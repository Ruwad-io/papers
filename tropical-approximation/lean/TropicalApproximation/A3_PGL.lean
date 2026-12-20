/-
# Article A, partie A3 — `lem:as-pgl` (le groupe `PGL₂(𝔽_q)` sur la droite projective)

Énoncé de l'article : soit `q` une puissance d'un nombre premier et `n = q + 1`.  Il existe un groupe `G` de
permutations de `[n]` avec `|G| ≤ n(n-1)(n-2)`, transitif sur les triples ordonnés de sommets distincts ;
en particulier transitif sur les arêtes et sur les triangles.

Formalisation : `K` corps fini à `q` éléments, `[n]` est identifié à la droite projective
`ℙ¹ = ℙ K (Fin 2 → K)` (qui a `q + 1` points : `card_P1`), `G = pglGroup K` est l'image de
`GL₂(K)` dans `Equiv.Perm ℙ¹`.
* `card_pglGroup_le` : `|G| ≤ n (n-1) (n-2)` ;
* `pgl_triple_transitive` : transitivité sur les triples ordonnés de points distincts ;
* `pgl_edge_transitive`, `pgl_triangle_transitive` : arêtes (`Sym2`, non diagonales) et triangles
  (parties à trois éléments).
Aucun écart (l'identification `[n] ≃ ℙ¹` est une simple bijection).
-/
import Mathlib

open Projectivization Matrix
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false

namespace TropicalApproximation

variable (K : Type) [Field K] [Fintype K] [DecidableEq K]

/-- La droite projective `ℙ¹(K)`. -/
abbrev P1 := ℙ K (Fin 2 → K)

instance : Finite (P1 K) := (finite_iff_of_finite (k := K) (V := Fin 2 → K)).2 inferInstance
noncomputable instance : Fintype (P1 K) := Fintype.ofFinite _
noncomputable instance : DecidableEq (P1 K) := Classical.decEq _

/-- `GL₂(K) → Perm ℙ¹`. -/
noncomputable def pglHom : GL (Fin 2) K →* Equiv.Perm (P1 K) := MulAction.toPermHom _ _

/-- Le groupe `G` de `lem:as-pgl`. -/
noncomputable def pglGroup : Subgroup (Equiv.Perm (P1 K)) := (pglHom K).range

/-- `ℙ¹(K)` a `q + 1` points. -/
theorem card_P1 : Nat.card (P1 K) = Fintype.card K + 1 := by
  rw [card_of_finrank_two]; · simp [Nat.card_eq_fintype_card]
  simp

variable {K}

/-- Deux vecteurs non nuls de `K²` définissent le même point ssi leur déterminant est nul. -/
theorem mk_eq_mk_iff_det (v w : Fin 2 → K) (hv : v ≠ 0) (hw : w ≠ 0) :
    mk K v hv = mk K w hw ↔ v 0 * w 1 = v 1 * w 0 := by
  rw [mk_eq_mk_iff']
  constructor
  · rintro ⟨a, rfl⟩; simp; ring
  · intro h
    by_cases h0 : w 0 = 0
    · have hw1 : w 1 ≠ 0 := by
        intro h1; apply hw; funext i; fin_cases i <;> simp [h0, h1]
      have hv0 : v 0 = 0 := by
        rw [h0, mul_zero] at h
        rcases mul_eq_zero.1 h with h' | h'
        · exact h'
        · exact absurd h' hw1
      refine ⟨v 1 / w 1, ?_⟩
      funext i; fin_cases i
      · simp [h0, hv0]
      · simp [smul_eq_mul]; field_simp
    · refine ⟨v 0 / w 0, ?_⟩
      funext i; fin_cases i
      · simp [smul_eq_mul]; field_simp
      · simp [smul_eq_mul]; rw [div_mul_eq_mul_div, div_eq_iff h0]; linear_combination h

/-- Les trois points standard `[1:0]`, `[0:1]`, `[1:1]`. -/
noncomputable def std0 : P1 K := mk K (![1, 0] : Fin 2 → K) (by intro h; simpa using congrFun h 0)
noncomputable def std1 : P1 K := mk K (![0, 1] : Fin 2 → K) (by intro h; simpa using congrFun h 1)
noncomputable def std2 : P1 K := mk K (![1, 1] : Fin 2 → K) (by intro h; simpa using congrFun h 0)

/-- Tout triple de points deux à deux distincts est l'image du triple standard par un élément de `GL₂`. -/
theorem exists_GL_std (p0 p1 p2 : P1 K) (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2) :
    ∃ g : GL (Fin 2) K, g • std0 = p0 ∧ g • std1 = p1 ∧ g • std2 = p2 := by
  set v0 := p0.rep
  set v1 := p1.rep
  set v2 := p2.rep
  have hv0 : v0 ≠ 0 := p0.rep_ne_zero
  have hv1 : v1 ≠ 0 := p1.rep_ne_zero
  have hv2 : v2 ≠ 0 := p2.rep_ne_zero
  have e0 : mk K v0 hv0 = p0 := p0.mk_rep
  have e1 : mk K v1 hv1 = p1 := p1.mk_rep
  have e2 : mk K v2 hv2 = p2 := p2.mk_rep
  have det01 : v0 0 * v1 1 - v0 1 * v1 0 ≠ 0 := by
    intro h; apply h01; rw [← e0, ← e1, mk_eq_mk_iff_det]; linear_combination h
  have det21 : v2 0 * v1 1 - v2 1 * v1 0 ≠ 0 := by
    intro h; apply h12; rw [← e2, ← e1, mk_eq_mk_iff_det]; linear_combination -h
  have det02 : v0 0 * v2 1 - v0 1 * v2 0 ≠ 0 := by
    intro h; apply h02; rw [← e0, ← e2, mk_eq_mk_iff_det]; linear_combination h
  set d := v0 0 * v1 1 - v0 1 * v1 0
  set a := (v2 0 * v1 1 - v2 1 * v1 0) / d
  set b := (v0 0 * v2 1 - v0 1 * v2 0) / d
  have ha : a ≠ 0 := div_ne_zero det21 det01
  have hb : b ≠ 0 := div_ne_zero det02 det01
  set Mx : Matrix (Fin 2) (Fin 2) K := !![a * v0 0, b * v1 0; a * v0 1, b * v1 1]
  have hdet : Mx.det ≠ 0 := by
    rw [det_fin_two_of]
    have : a * v0 0 * (b * v1 1) - b * v1 0 * (a * v0 1) = a * b * d := by simp only [d]; ring
    rw [this]; exact mul_ne_zero (mul_ne_zero ha hb) det01
  refine ⟨GeneralLinearGroup.mkOfDetNeZero Mx hdet, ?_, ?_, ?_⟩
  · rw [← e0, std0, smul_mk, mk_eq_mk_iff']
    refine ⟨a, ?_⟩
    funext i
    change a * v0 i = (Mx *ᵥ ![1, 0]) i
    fin_cases i <;> simp [Mx, mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp
  · rw [← e1, std1, smul_mk, mk_eq_mk_iff']
    refine ⟨b, ?_⟩
    funext i
    change b * v1 i = (Mx *ᵥ ![0, 1]) i
    fin_cases i <;> simp [Mx, mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp
  · rw [← e2, std2, smul_mk, mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    funext i
    change 1 * v2 i = (Mx *ᵥ ![1, 1]) i
    fin_cases i <;> simp [Mx, mulVec, dotProduct, Fin.sum_univ_two, a, b] <;> field_simp <;> ring

/-- **`lem:as-pgl`, transitivité.**  Pour deux triples ordonnés de points deux à deux distincts il existe
`π ∈ G` envoyant le premier sur le second. -/
theorem pgl_triple_transitive (p0 p1 p2 r0 r1 r2 : P1 K)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (k01 : r0 ≠ r1) (k02 : r0 ≠ r2) (k12 : r1 ≠ r2) :
    ∃ π ∈ pglGroup K, π p0 = r0 ∧ π p1 = r1 ∧ π p2 = r2 := by
  obtain ⟨g, hg0, hg1, hg2⟩ := exists_GL_std p0 p1 p2 h01 h02 h12
  obtain ⟨k, hk0, hk1, hk2⟩ := exists_GL_std r0 r1 r2 k01 k02 k12
  refine ⟨pglHom K (k * g⁻¹), ⟨_, rfl⟩, ?_, ?_, ?_⟩ <;>
    simp only [pglHom, MulAction.toPermHom_apply, MulAction.toPerm_apply, mul_smul]
  · rw [← hg0, inv_smul_smul, hk0]
  · rw [← hg1, inv_smul_smul, hk1]
  · rw [← hg2, inv_smul_smul, hk2]

/-- **`lem:as-pgl`, ordre.**  `|G| ≤ n (n-1) (n-2)` avec `n = q + 1`. -/
theorem card_pglGroup_le :
    Nat.card (pglGroup K) ≤ Nat.card (P1 K) * (Nat.card (P1 K) - 1) * (Nat.card (P1 K) - 2) := by
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  rw [card_P1]
  -- |range| * |ker| = |GL|
  have h1 : Nat.card (GL (Fin 2) K) = Nat.card (pglGroup K) * Nat.card (pglHom K).ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (pglHom K).ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange (pglHom K)).toEquiv]
    rfl
  -- les scalaires sont dans le noyau
  have h2 : q - 1 ≤ Nat.card (pglHom K).ker := by
    have hinj : Function.Injective (fun c : Kˣ => (⟨GeneralLinearGroup.scalar (Fin 2) c, by
        rw [MonoidHom.mem_ker]; ext x
        induction x using Projectivization.ind with
        | h v hv =>
          simp only [pglHom, MulAction.toPermHom_apply, MulAction.toPerm_apply,
            Equiv.Perm.coe_one, id_eq, smul_mk, mk_eq_mk_iff']
          refine ⟨(c : K), ?_⟩
          funext i
          change (c : K) * v i = (((GeneralLinearGroup.scalar (Fin 2) c : GL (Fin 2) K) :
            Matrix (Fin 2) (Fin 2) K) *ᵥ v) i
          simp [GeneralLinearGroup.scalar, mulVec, dotProduct, Matrix.scalar_apply,
            Matrix.diagonal_apply]⟩ : (pglHom K).ker)) := by
      intro c d hcd
      have := congrArg (fun x : (pglHom K).ker => ((x : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 0) hcd
      simp [GeneralLinearGroup.scalar] at this
      exact Units.ext this
    have := Nat.card_le_card_of_injective _ hinj
    rwa [Nat.card_units, Nat.card_eq_fintype_card] at this
  have h3 : Nat.card (GL (Fin 2) K) = (q ^ 2 - 1) * (q ^ 2 - q) := by
    rw [card_GL_field]; simp [Fin.prod_univ_two]; rfl
  have hpos : 0 < q - 1 := by omega
  -- conclusion arithmétique
  have hmul : Nat.card (pglGroup K) * (q - 1) ≤ (q + 1) * q * (q - 1) * (q - 1) := by
    calc Nat.card (pglGroup K) * (q - 1) ≤ Nat.card (pglGroup K) * Nat.card (pglHom K).ker :=
          Nat.mul_le_mul_left _ h2
      _ = (q ^ 2 - 1) * (q ^ 2 - q) := by rw [← h1, h3]
      _ = (q + 1) * q * (q - 1) * (q - 1) := by
          obtain ⟨r, hr⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
          rw [hr]
          have e1 : (r + 2) ^ 2 - 1 = (r + 3) * (r + 1) := by
            rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
          have e2 : (r + 2) ^ 2 - (r + 2) = (r + 2) * (r + 1) := by
            rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
          rw [e1, e2, show r + 2 - 1 = r + 1 by omega]; ring
  have := Nat.le_of_mul_le_mul_right hmul hpos
  calc Nat.card (pglGroup K) ≤ (q + 1) * q * (q - 1) := this
    _ = (q + 1) * (q + 1 - 1) * (q + 1 - 2) := by
        rw [show q + 1 - 1 = q by omega, show q + 1 - 2 = q - 1 by omega]

/-- Il existe un point hors de deux points donnés (`|ℙ¹| = q + 1 ≥ 3`). -/
theorem exists_third (a b : P1 K) : ∃ x : P1 K, x ≠ a ∧ x ≠ b := by
  classical
  have hc : 3 ≤ Fintype.card (P1 K) := by
    have := card_P1 K
    rw [Nat.card_eq_fintype_card] at this
    have : 2 ≤ Fintype.card K := Fintype.one_lt_card
    omega
  by_contra h
  push Not at h
  have : (Finset.univ : Finset (P1 K)) ⊆ {a, b} := by
    intro x _
    by_cases hx : x = a
    · simp [hx]
    · simp [h x hx]
  have := Finset.card_le_card this
  rw [Finset.card_univ] at this
  have := Finset.card_le_two (a := a) (b := b)
  omega

/-- **`lem:as-pgl`, arêtes.**  `G` est transitif sur les arêtes (paires non ordonnées de points distincts). -/
theorem pgl_edge_transitive (a b c d : P1 K) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ π ∈ pglGroup K, Sym2.map π s(a, b) = s(c, d) := by
  obtain ⟨x, hxa, hxb⟩ := exists_third a b
  obtain ⟨y, hyc, hyd⟩ := exists_third c d
  obtain ⟨π, hπ, h0, h1, -⟩ :=
    pgl_triple_transitive a b x c d y hab hxa.symm hxb.symm hcd hyc.symm hyd.symm
  exact ⟨π, hπ, by simp [h0, h1]⟩

/-- **`lem:as-pgl`, triangles.**  `G` est transitif sur les parties à trois éléments. -/
theorem pgl_triangle_transitive (S S' : Finset (P1 K)) (hS : S.card = 3) (hS' : S'.card = 3) :
    ∃ π ∈ pglGroup K, S.image π = S' := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hS
  obtain ⟨a', b', c', hab', hac', hbc', rfl⟩ := Finset.card_eq_three.1 hS'
  obtain ⟨π, hπ, h0, h1, h2⟩ := pgl_triple_transitive a b c a' b' c' hab hac hbc hab' hac' hbc'
  exact ⟨π, hπ, by simp [Finset.image_insert, h0, h1, h2]⟩

end TropicalApproximation

#print axioms TropicalApproximation.card_P1
#print axioms TropicalApproximation.pgl_triple_transitive
#print axioms TropicalApproximation.card_pglGroup_le
#print axioms TropicalApproximation.pgl_edge_transitive
#print axioms TropicalApproximation.pgl_triangle_transitive
