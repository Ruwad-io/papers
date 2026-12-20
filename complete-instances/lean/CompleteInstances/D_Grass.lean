/-
# Article D — counting subspaces (used in `lem:count` / `lem:countfin`)

For a finite vector space `H` over a finite field `K` (`q = |K|`) and `j`, `Gr j` is the finite set
of `j`-dimensional subspaces. `GL(H)` acts transitively on linearly independent families of a given
length, whence, for `v ≠ 0` and linearly independent `(v, w)`:
`(|H| - 1) · #{A ∋ v} = #Gr · (q^j - 1)` and `(|H| - q) · #{A ∋ v, w} = #{A ∋ v} · (q^j - q)`.
These are the probabilities `(q^j-1)/(q^n-1)` and `(q^j-q)/(q^n-q)` of the proof of `lem:count`.
-/
import Mathlib

open Finset Module

set_option linter.unusedSectionVars false

namespace CompleteInstances

noncomputable section

section Grass

open Classical

variable {K : Type*} [Field K] [Fintype K]
  {H : Type*} [AddCommGroup H] [Module K H] [Fintype H]

/-- Two linearly independent families of the same length are related by a linear automorphism. -/
theorem exists_equiv_family {ι : Type*} [Fintype ι] {f g : ι → H} (hf : LinearIndependent K f)
    (hg : LinearIndependent K g) : ∃ e : H ≃ₗ[K] H, ∀ i, e (f i) = g i := by
  classical
  set P := Submodule.span K (Set.range f)
  set Q := Submodule.span K (Set.range g)
  obtain ⟨P', hP⟩ := Submodule.exists_isCompl P
  obtain ⟨Q', hQ⟩ := Submodule.exists_isCompl Q
  let bP := Basis.span hf
  let bQ := Basis.span hg
  let eP : P ≃ₗ[K] Q := bP.equiv bQ (Equiv.refl ι)
  have hr : finrank K P' = finrank K Q' := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hP
    have h2 := Submodule.finrank_add_eq_of_isCompl hQ
    have h3 : finrank K P = finrank K Q := by
      rw [finrank_span_eq_card hf, finrank_span_eq_card hg]
    omega
  let eC : P' ≃ₗ[K] Q' := LinearEquiv.ofFinrankEq _ _ hr
  let e : H ≃ₗ[K] H :=
    (Submodule.prodEquivOfIsCompl P P' hP).symm ≪≫ₗ (eP.prodCongr eC) ≪≫ₗ
      Submodule.prodEquivOfIsCompl Q Q' hQ
  refine ⟨e, fun i => ?_⟩
  have hfi : (bP i : H) = f i := by simp [bP, Basis.span_apply]
  have hgi : (bQ i : H) = g i := by simp [bQ, Basis.span_apply]
  simp only [e, LinearEquiv.trans_apply]
  rw [← hfi, Submodule.prodEquivOfIsCompl_symm_apply_left]
  simp [eP, Basis.equiv_apply, hgi]

/-- The `j`-dimensional subspaces. -/
def Gr (K H : Type*) [Field K] [AddCommGroup H] [Module K H] [Finite H] (j : ℕ) :
    Finset (Submodule K H) :=
  (Set.toFinite {A : Submodule K H | finrank K A = j}).toFinset

lemma mem_Gr {j : ℕ} {A : Submodule K H} : A ∈ Gr K H j ↔ finrank K A = j := by
  simp [Gr]

lemma card_sub_eq (A : Submodule K H) :
    (univ.filter (· ∈ A)).card = Fintype.card K ^ finrank K A := by
  classical
  rw [← Module.card_eq_pow_finrank (K := K) (V := A), Fintype.card_subtype]

/-- Transport of a membership count by a linear automorphism. -/
lemma card_Gr_map {ι : Type*} (e : H ≃ₗ[K] H) (j : ℕ) (f : ι → H) :
    ((Gr K H j).filter (fun A => ∀ i, f i ∈ A)).card =
      ((Gr K H j).filter (fun A => ∀ i, e (f i) ∈ A)).card := by
  refine card_bij (fun A _ => A.map (e : H →ₗ[K] H)) ?_ ?_ ?_
  · intro A hA
    simp only [mem_filter, mem_Gr] at hA ⊢
    refine ⟨by rw [LinearEquiv.finrank_map_eq]; exact hA.1, fun i => ?_⟩
    exact Submodule.mem_map_of_mem (hA.2 i)
  · intro A _ B _ h
    exact Submodule.map_injective_of_injective e.injective h
  · intro B hB
    simp only [mem_filter, mem_Gr] at hB
    refine ⟨B.map (e.symm : H →ₗ[K] H), ?_, ?_⟩
    · simp only [mem_filter, mem_Gr]
      refine ⟨by rw [LinearEquiv.finrank_map_eq]; exact hB.1, fun i => ?_⟩
      have := Submodule.mem_map_of_mem (f := (e.symm : H →ₗ[K] H)) (hB.2 i)
      simpa using this
    · ext x; simp

/-- `#{A ∈ Gr j : v ∈ A}` does not depend on `v ≠ 0`. -/
lemma card_Gr_one {j : ℕ} {v w : H} (hv : v ≠ 0) (hw : w ≠ 0) :
    ((Gr K H j).filter (fun A => v ∈ A)).card = ((Gr K H j).filter (fun A => w ∈ A)).card := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_family (K := K) (f := ![v]) (g := ![w])
    (linearIndependent_unique_iff.2 (by simpa using hv))
    (linearIndependent_unique_iff.2 (by simpa using hw))
  have := card_Gr_map e j ![v]
  simp only [he, Fin.forall_fin_one, Matrix.cons_val_zero] at this
  convert this

/-- `#{A ∈ Gr j : v, w ∈ A}` is the same for all linearly independent pairs. -/
lemma card_Gr_two {j : ℕ} {v w v' w' : H} (h : LinearIndependent K ![v, w])
    (h' : LinearIndependent K ![v', w']) :
    ((Gr K H j).filter (fun A => v ∈ A ∧ w ∈ A)).card =
      ((Gr K H j).filter (fun A => v' ∈ A ∧ w' ∈ A)).card := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_family h h'
  have := card_Gr_map e j ![v, w]
  simp only [he, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  convert this

/-- Double counting of pairs `(A, w)`, `0 ≠ w ∈ A`. -/
theorem Gr_id1 {j : ℕ} {v : H} (hv : v ≠ 0) :
    (Fintype.card H - 1) * ((Gr K H j).filter (fun A => v ∈ A)).card =
      (Gr K H j).card * (Fintype.card K ^ j - 1) := by
  classical
  have key : ∑ w ∈ univ.erase (0 : H), ((Gr K H j).filter (fun A => w ∈ A)).card =
      ∑ A ∈ Gr K H j, ((univ.erase (0 : H)).filter (· ∈ A)).card := by
    simp only [card_filter]
    exact sum_comm
  have l : ∀ w ∈ univ.erase (0 : H), ((Gr K H j).filter (fun A => w ∈ A)).card =
      ((Gr K H j).filter (fun A => v ∈ A)).card :=
    fun w hw => card_Gr_one (ne_of_mem_erase hw) hv
  have r : ∀ A ∈ Gr K H j, ((univ.erase (0 : H)).filter (· ∈ A)).card = Fintype.card K ^ j - 1 := by
    intro A hA
    rw [filter_erase, card_erase_of_mem (by simp), card_sub_eq, (mem_Gr.1 hA)]
  rw [sum_congr rfl l, sum_congr rfl r, sum_const, sum_const, card_erase_of_mem (mem_univ _),
    card_univ, smul_eq_mul, smul_eq_mul] at key
  rw [key, mul_comm]

/-- Double counting of pairs `(A, w)`, `v ∈ A`, `w ∈ A ∖ span{v}`. -/
theorem Gr_id2 {j : ℕ} {v w : H} (h : LinearIndependent K ![v, w]) :
    (Fintype.card H - Fintype.card K) * ((Gr K H j).filter (fun A => v ∈ A ∧ w ∈ A)).card =
      ((Gr K H j).filter (fun A => v ∈ A)).card * (Fintype.card K ^ j - Fintype.card K) := by
  classical
  have hv : v ≠ 0 := h.ne_zero 0
  set X := univ.filter (fun u : H => u ∉ K ∙ v)
  have key : ∑ u ∈ X, ((Gr K H j).filter (fun A => v ∈ A ∧ u ∈ A)).card =
      ∑ A ∈ (Gr K H j).filter (fun A => v ∈ A), (X.filter (· ∈ A)).card := by
    simp only [card_filter]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl (fun A _ => ?_)
    split_ifs with hA
    · simp [hA]
    · simp [hA]
  have l : ∀ u ∈ X, ((Gr K H j).filter (fun A => v ∈ A ∧ u ∈ A)).card =
      ((Gr K H j).filter (fun A => v ∈ A ∧ w ∈ A)).card := by
    intro u hu
    simp only [X, mem_filter, mem_univ, true_and, Submodule.mem_span_singleton, not_exists] at hu
    exact card_Gr_two ((LinearIndependent.pair_iff' hv).2 hu) h
  have hspan : (univ.filter (· ∈ K ∙ v)).card = Fintype.card K := by
    rw [card_sub_eq, finrank_span_singleton hv, pow_one]
  have r : ∀ A ∈ (Gr K H j).filter (fun A => v ∈ A),
      (X.filter (· ∈ A)).card = Fintype.card K ^ j - Fintype.card K := by
    intro A hA
    simp only [mem_filter, mem_Gr] at hA
    have hsub : univ.filter (· ∈ K ∙ v) ⊆ univ.filter (· ∈ A) := by
      intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact (Submodule.span_singleton_le_iff_mem v A).2 hA.2 hu
    have : X.filter (· ∈ A) = univ.filter (· ∈ A) \ univ.filter (· ∈ K ∙ v) := by
      ext u; simp [X, and_comm]
    rw [this, card_sdiff_of_subset hsub, card_sub_eq, hspan, hA.1]
  have hX : X.card = Fintype.card H - Fintype.card K := by
    have : X = univ \ univ.filter (· ∈ K ∙ v) := by ext u; simp [X]
    rw [this, card_sdiff_of_subset (subset_univ _), hspan, card_univ]
  rw [sum_congr rfl l, sum_congr rfl r, sum_const, sum_const, hX, smul_eq_mul, smul_eq_mul] at key
  exact key

/-- There is a `j`-dimensional subspace for every `j ≤ dim H`. -/
lemma Gr_nonempty {j : ℕ} (hj : j ≤ finrank K H) : (Gr K H j).Nonempty := by
  let b := Module.finBasisOfFinrankEq K H rfl
  refine ⟨Submodule.span K (Set.range (b ∘ Fin.castLE hj)), mem_Gr.2 ?_⟩
  rw [finrank_span_eq_card (b.linearIndependent.comp _ (Fin.castLE_injective hj))]
  simp

end Grass

end

end CompleteInstances
