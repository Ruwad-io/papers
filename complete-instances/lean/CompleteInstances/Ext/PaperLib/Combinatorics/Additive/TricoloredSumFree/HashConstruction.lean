-- Ported from google-deepmind/formal-papers (PaperLib), file `PaperLib/Combinatorics/Additive/TricoloredSumFree/HashConstruction.lean`, commit `6fbdced1be1cb1154052f19f5ca64052e32dc819`
-- (11 Dec 2026). License: Apache License 2.0 (see CompleteInstances/Ext/LICENSE-formal-papers-Apache-2.0.txt).
-- Modifications for Lean 4.37.0 / Mathlib v4.37.0: import paths `PaperLib.` -> `CompleteInstances.Ext.PaperLib.`;
-- any other change is marked `-- PORT:` on the line. Original declarations (namespace `PaperLib`) unchanged.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CompleteInstances.Ext.PaperLib.Combinatorics.Additive.BehrendSphere.SharpExponent

/-!
# Behrend-Hashed Construction of Tricolored Sum-Free Families

This module formalizes the Kleinberg--Sawin--Speyer probabilistic construction converting any
probability distribution on integer sum-constrained triples
`T_{p - 1} = {(a, b, c) ∈ {0, ..., p - 1}^3 | a + b + c = p - 1}` with common marginal `μ` into
a tricolored sum-free family in `(ZMod p)^n` of cardinality at least `exp ((H(μ) - δ) * n)` for
all sufficiently large `n`. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Combinatorics.Additive.TricoloredSumFree.shannonEntropy`: natural-logarithm Shannon
  entropy `H(q) = -∑ j, q j * log (q j)` of a weight vector `q : Fin p → ℝ`.
* `PaperLib.Combinatorics.Additive.TricoloredSumFree.typeClass`: empirical type class `A_k` of
  vectors in `Fin n → Fin p` with coordinate count vector `k : Fin p → ℕ`.

## Main results

* `PaperLib.Combinatorics.Additive.TricoloredSumFree.exists_perm_of_mem_typeClass`: transitivity
  of coordinate permutations on an empirical type class.
* `PaperLib.Combinatorics.Additive.TricoloredSumFree.card_typeClass_ge_exp_shannonEntropy`:
  type-class cardinality lower bound `|A_k| ≥ exp (n * H(k / n)) / (n + 1)^p`.
* `PaperLib.Combinatorics.Additive.TricoloredSumFree.card_tripleHypergraph_eq_mul_deg`:
  coordinate-permutation regularity of the type-constrained integer zero-sum hypergraph `E`.
* `PaperLib.Combinatorics.Additive.TricoloredSumFree.exists_tricolored_sumFree_of_counts`:
  affine modular Behrend hashing and isolation deletion from integer triple counts.
* `PaperLib.Combinatorics.Additive.TricoloredSumFree.exists_tricolored_sumFree_of_tripleDist`:
  asymptotic Kleinberg--Sawin--Speyer lower bound from triple probability distributions.

## References

* R. Kleinberg, W. F. Sawin, and D. E. Speyer, "The growth rate of tri-colored sum-free sets",
  *Discrete Analysis* (2018), paper 12, 10 pp.

## Source correspondence

The definitions and theorems correspond to the lower-bound construction in Kleinberg--Sawin--Speyer
(2018), combining empirical type classes, hypergraph regularity, Behrend's three-term arithmetic
progression-free subset bound, and modular affine hashing.
-/

public section

namespace PaperLib.Combinatorics.Additive.TricoloredSumFree

open scoped BigOperators

/-! ### Shannon entropy and empirical type classes -/

/-- Natural-logarithm Shannon entropy `H(q) = -∑ j, q j * log (q j)` of a finite weight function
`q : Fin p → ℝ` (with `0 * log 0 = 0` automatically since `Real.log 0 = 0`). -/
@[expose] noncomputable def shannonEntropy {p : ℕ} (q : Fin p → ℝ) : ℝ :=
  -∑ j : Fin p, q j * Real.log (q j)

/-- Empirical type class `A_k` of vectors `x : Fin n → Fin p` in which each symbol `j : Fin p`
occurs exactly `k j` times. -/
@[expose] def typeClass {p n : ℕ} (k : Fin p → ℕ) : Finset (Fin n → Fin p) :=
  Finset.univ.filter fun x ↦
    ∀ j : Fin p, (Finset.univ.filter fun r : Fin n ↦ x r = j).card = k j

private lemma continuous_shannonEntropy (p : ℕ) :
    Continuous (shannonEntropy (p := p)) := by
  unfold shannonEntropy
  refine continuous_neg.comp ?_
  suffices ∀ s : Finset (Fin p),
      Continuous (fun q : Fin p → ℝ ↦ ∑ j ∈ s, q j * Real.log (q j)) from
    this Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (Real.continuous_mul_log.comp (continuous_apply a)).add ih

private lemma mem_triple_product {α β γ : Type*} {s : Finset α} {t : Finset β} {u : Finset γ}
    {e : α × β × γ} (h : e ∈ s ×ˢ t ×ˢ u) : e.1 ∈ s ∧ e.2.1 ∈ t ∧ e.2.2 ∈ u := by
  have h1 := Finset.mem_product.mp h
  have h2 := Finset.mem_product.mp h1.2
  exact ⟨h1.1, h2.1, h2.2⟩

/-- Any two vectors in the same empirical type class differ by a coordinate permutation. -/
theorem exists_perm_of_mem_typeClass {p n : ℕ} {k : Fin p → ℕ} {x x' : Fin n → Fin p}
    (hx : x ∈ typeClass k) (hx' : x' ∈ typeClass k) :
    ∃ σ : Equiv.Perm (Fin n), ∀ r, x (σ r) = x' r := by
  simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
  have hcard : ∀ j : Fin p,
      Fintype.card {r : Fin n // x' r = j} = Fintype.card {r : Fin n // x r = j} := fun j ↦ by
    rw [Fintype.card_subtype, Fintype.card_subtype, hx' j, hx j]
  let e : ∀ j : Fin p, {r : Fin n // x' r = j} ≃ {r : Fin n // x r = j} :=
    fun j ↦ Fintype.equivOfCardEq (hcard j)
  refine ⟨(Equiv.sigmaFiberEquiv x').symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv x)), fun r ↦ ?_⟩
  exact (e (x' r) ⟨r, rfl⟩).2

private lemma comp_perm_mem_typeClass {p n : ℕ} {k : Fin p → ℕ} {x : Fin n → Fin p}
    (hx : x ∈ typeClass k) (σ : Equiv.Perm (Fin n)) :
    (fun r ↦ x (σ r)) ∈ typeClass k := by
  simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  intro j
  rw [← hx j]
  refine Finset.card_bij (fun r _ ↦ σ r) (fun _ hr ↦ by simpa using hr)
    (fun _ _ _ _ h ↦ σ.injective h) fun r hr ↦ ?_
  refine ⟨σ.symm r, ?_, σ.apply_symm_apply r⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ.apply_symm_apply] at hr ⊢
  exact hr

private lemma exists_fun_fiber_card_eq {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (m : α → ℕ) (hm : ∑ a : α, m a = n) :
    ∃ f : Fin n → α, ∀ a : α, (Finset.univ.filter fun r : Fin n ↦ f r = a).card = m a := by
  have hcard : Fintype.card (Fin n) = Fintype.card (Σ a : α, Fin (m a)) := by
    rw [Fintype.card_fin, Fintype.card_sigma]
    simp [hm]
  let e : Fin n ≃ Σ a : α, Fin (m a) := Fintype.equivOfCardEq hcard
  refine ⟨fun r ↦ (e r).1, fun a ↦ ?_⟩
  trans (Finset.univ : Finset (Fin (m a))).card
  · refine Finset.card_bij
      (fun r hr ↦ cast (congrArg (fun x ↦ Fin (m x)) (by simpa using hr)) (e r).2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ fun i _ ↦ ⟨e.symm ⟨a, i⟩, by simp, by
        have he : e (e.symm ⟨a, i⟩) = ⟨a, i⟩ := e.apply_symm_apply ⟨a, i⟩
        apply eq_of_heq
        refine (cast_heq _ _).trans ?_
        rw [he]⟩
    intro r₁ hr₁ r₂ hr₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    apply e.injective
    refine Sigma.ext (hr₁.trans hr₂.symm) ?_
    have h1 : HEq (cast (congrArg (fun x ↦ Fin (m x)) hr₁) (e r₁).2) (e r₁).2 := cast_heq _ _
    have h2 : HEq (cast (congrArg (fun x ↦ Fin (m x)) hr₂) (e r₂).2) (e r₂).2 := cast_heq _ _
    exact h1.symm.trans (h ▸ h2)
  · simp

private lemma card_typeClass_mul_prod_factorial {p n : ℕ} (m : Fin p → ℕ)
    (hm : ∑ j : Fin p, m j = n) :
    (typeClass (n := n) m).card * ∏ j : Fin p, (m j).factorial = n.factorial := by
  obtain ⟨x₀, hx₀_card⟩ := exists_fun_fiber_card_eq m hm
  have hx₀ : x₀ ∈ typeClass m := by
    simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx₀_card
  let φ : Equiv.Perm (Fin n) → Fin n → Fin p := fun σ r ↦ x₀ (σ r)
  have hstab_card : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ φ σ = x₀).card =
      ∏ j : Fin p, (m j).factorial := by
    let S := {σ : Equiv.Perm (Fin n) // φ σ = x₀}
    let P := ∀ j : Fin p, Equiv.Perm {r : Fin n // x₀ r = j}
    let eSP : S ≃ P :=
      { toFun := fun ⟨σ, hσ⟩ j ↦
          { toFun := fun ⟨r, hr⟩ ↦ ⟨σ r, (congrFun hσ r).trans hr⟩
            invFun := fun ⟨r, hr⟩ ↦ ⟨σ.symm r, by
              have h := congrFun hσ (σ.symm r)
              dsimp only [φ] at h
              rw [σ.apply_symm_apply] at h
              exact h.symm.trans hr⟩
            left_inv := fun ⟨r, _⟩ ↦ Subtype.ext (σ.symm_apply_apply r)
            right_inv := fun ⟨r, _⟩ ↦ Subtype.ext (σ.apply_symm_apply r) }
        invFun := fun g ↦
          ⟨(Equiv.sigmaFiberEquiv x₀).symm.trans
            ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv x₀)),
            funext fun r ↦ (g (x₀ r) ⟨r, rfl⟩).2⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
        right_inv := fun g ↦ funext fun j ↦ Equiv.ext fun ⟨r, hr⟩ ↦ by subst hr; rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr eSP, Fintype.card_pi]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fintype.card_perm, Fintype.card_subtype, hx₀_card j]
  have hfiber : ∀ x ∈ typeClass m,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ φ σ = x).card =
        ∏ j : Fin p, (m j).factorial := by
    intro x hx
    obtain ⟨τ, hτ⟩ := exists_perm_of_mem_typeClass hx₀ hx
    rw [← hstab_card]
    refine Finset.card_bij (fun σ _ ↦ σ * τ⁻¹) ?_ (fun _ _ _ _ h ↦ mul_right_cancel h) ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      funext r
      simpa [φ, Equiv.Perm.mul_apply] using (congrFun hσ (τ⁻¹ r)).trans (hτ (τ⁻¹ r)).symm
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨σ * τ, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      funext r
      simpa [φ, Equiv.Perm.mul_apply] using (congrFun hσ (τ r)).trans (hτ r)
  have hsum := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ)
    (t := typeClass m) (fun σ _ ↦ comp_perm_mem_typeClass hx₀ σ)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
  rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

private lemma factorial_mul_pow_le_aux_ge (a : ℕ) :
    ∀ d : ℕ, a.factorial * a ^ d ≤ (a + d).factorial := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, Nat.factorial_succ, mul_comm (a + d + 1)]
    exact Nat.mul_le_mul ih (by omega)

private lemma factorial_le_factorial_mul_pow (b M : ℕ) :
    ∀ d : ℕ, b + d ≤ M → (b + d).factorial ≤ b.factorial * M ^ d := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hle
    rw [← Nat.add_assoc, Nat.factorial_succ, mul_comm (b + d + 1), pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul (ih (by omega)) (by omega)

private lemma factorial_mul_pow_le (a b : ℕ) :
    a.factorial * a ^ b ≤ b.factorial * a ^ a := by
  rcases le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    calc a.factorial * a ^ (a + d)
        = (a.factorial * a ^ d) * a ^ a := by rw [pow_add]; ring
      _ ≤ (a + d).factorial * a ^ a := Nat.mul_le_mul_right _ (factorial_mul_pow_le_aux_ge a d)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    calc (b + d).factorial * (b + d) ^ b
        ≤ (b.factorial * (b + d) ^ d) * (b + d) ^ b :=
          Nat.mul_le_mul_right _ (factorial_le_factorial_mul_pow b (b + d) d le_rfl)
      _ = b.factorial * (b + d) ^ (b + d) := by rw [pow_add]; ring

/-- Cardinality lower bound for an empirical type class in terms of the Shannon entropy of its
empirical distribution `q j = k j / n`. -/
theorem card_typeClass_ge_exp_shannonEntropy {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {k : Fin p → ℕ} (hk : ∑ j : Fin p, k j = n) :
    Real.exp ((n : ℝ) * shannonEntropy (fun j ↦ (k j : ℝ) / (n : ℝ))) /
        (((n + 1 : ℕ) : ℝ) ^ p) ≤
      ((typeClass (n := n) k).card : ℝ) := by
  let q : Fin p → ℝ := fun j ↦ (k j : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_sum : ∑ j : Fin p, q j = 1 := by
    simp only [q, ← Finset.sum_div]
    rw [← Nat.cast_sum, hk, div_self hn_pos.ne']
  have hterm_le : ∀ m : Fin p → ℕ, ∑ j : Fin p, m j = n →
      ((typeClass (n := n) m).card : ℝ) * ∏ j : Fin p, q j ^ m j ≤
        ((typeClass (n := n) k).card : ℝ) * ∏ j : Fin p, q j ^ k j := by
    intro m hm
    have hprod_div : ∀ c : Fin p → ℕ, ∑ j : Fin p, c j = n →
        ∏ j : Fin p, q j ^ c j = (∏ j : Fin p, (k j : ℝ) ^ c j) / (n : ℝ) ^ n := fun c hc ↦ by
      simp only [q, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hc]
    rw [hprod_div m hm, hprod_div k hk]
    have hfac_m_pos : (0 : ℝ) < ∏ j : Fin p, ((m j).factorial : ℝ) :=
      Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac_k_pos : (0 : ℝ) < ∏ j : Fin p, ((k j).factorial : ℝ) :=
      Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hprod_nat : ∏ j : Fin p, (k j).factorial * k j ^ m j ≤
        ∏ j : Fin p, (m j).factorial * k j ^ k j :=
      Finset.prod_le_prod fun j _ ↦ factorial_mul_pow_le (k j) (m j)
    have hprod_R : ∏ j : Fin p, (((k j).factorial : ℝ) * (k j : ℝ) ^ m j) ≤
        ∏ j : Fin p, (((m j).factorial : ℝ) * (k j : ℝ) ^ k j) := by
      exact_mod_cast hprod_nat
    have hmul_le :
        (((typeClass (n := n) m).card : ℝ) * ∏ j : Fin p, ((m j).factorial : ℝ)) *
            ∏ j : Fin p, (((k j).factorial : ℝ) * (k j : ℝ) ^ m j) ≤
          (((typeClass (n := n) k).card : ℝ) * ∏ j : Fin p, ((k j).factorial : ℝ)) *
            ∏ j : Fin p, (((m j).factorial : ℝ) * (k j : ℝ) ^ k j) := by
      have hm_id : ((typeClass (n := n) m).card : ℝ) * ∏ j : Fin p, ((m j).factorial : ℝ) =
          (n.factorial : ℝ) := by exact_mod_cast card_typeClass_mul_prod_factorial m hm
      have hk_id : ((typeClass (n := n) k).card : ℝ) * ∏ j : Fin p, ((k j).factorial : ℝ) =
          (n.factorial : ℝ) := by exact_mod_cast card_typeClass_mul_prod_factorial k hk
      rw [hm_id, hk_id]
      exact mul_le_mul_of_nonneg_left hprod_R (Nat.cast_nonneg _)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hmul_le
    have hscale : (0 : ℝ) < (∏ j : Fin p, ((m j).factorial : ℝ)) *
        (∏ j : Fin p, ((k j).factorial : ℝ)) := mul_pos hfac_m_pos hfac_k_pos
    have hclean : ((typeClass (n := n) m).card : ℝ) * (∏ j : Fin p, (k j : ℝ) ^ m j) ≤
        ((typeClass (n := n) k).card : ℝ) * (∏ j : Fin p, (k j : ℝ) ^ k j) := by nlinarith
    rw [mul_div_assoc', mul_div_assoc']
    exact div_le_div_of_nonneg_right hclean (pow_pos hn_pos n).le
  let empCount : (Fin n → Fin p) → (Fin p → ℕ) :=
    fun x j ↦ (Finset.univ.filter fun r : Fin n ↦ x r = j).card
  let S : Finset (Fin p → ℕ) := Fintype.piFinset fun _ : Fin p ↦ Finset.range (n + 1)
  let S' : Finset (Fin p → ℕ) := S.filter fun m ↦ ∑ j : Fin p, m j = n
  have hemp_mem : ∀ x ∈ (Finset.univ : Finset (Fin n → Fin p)), empCount x ∈ S' := by
    intro x _
    simp only [S', S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hle : empCount x j ≤ n := le_trans (Finset.card_filter_le _ _) (by simp)
      omega
    · have h := Finset.card_eq_sum_card_fiberwise (f := x) (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin p))) (fun _ _ ↦ Finset.mem_univ _)
      simpa [empCount] using h.symm
  have hgroup : (1 : ℝ) =
      ∑ m ∈ S', ((typeClass (n := n) m).card : ℝ) * ∏ j : Fin p, q j ^ m j := by
    have h1 : (1 : ℝ) = ∑ x : Fin n → Fin p, ∏ r : Fin n, q (x r) := by
      simpa [hq_sum] using Fintype.prod_sum (fun (_ : Fin n) (j : Fin p) ↦ q j)
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := empCount) (t := S') hemp_mem]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hfilt : (Finset.univ.filter fun x : Fin n → Fin p ↦ empCount x = m) = typeClass m := by
      ext x; simp [typeClass, empCount, funext_iff]
    rw [hfilt, Finset.sum_congr rfl (fun x hx ↦ ?_), Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.prod_fiberwise_of_maps_to (g := x) (t := (Finset.univ : Finset (Fin p)))
      (fun _ _ ↦ Finset.mem_univ _)]
    simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hconst : ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ x r = j), q (x r) =
        ∏ _r ∈ Finset.univ.filter (fun r : Fin n ↦ x r = j), q j := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [hr]
    rw [hconst, Finset.prod_const, hx j]
  have hbound : (1 : ℝ) ≤
      (((n + 1 : ℕ) : ℝ) ^ p) *
        (((typeClass (n := n) k).card : ℝ) * ∏ j : Fin p, q j ^ k j) := by
    rw [hgroup]
    calc ∑ m ∈ S', ((typeClass (n := n) m).card : ℝ) * ∏ j : Fin p, q j ^ m j
        ≤ ∑ _m ∈ S', ((typeClass (n := n) k).card : ℝ) * ∏ j : Fin p, q j ^ k j :=
          Finset.sum_le_sum fun m hm ↦ hterm_le m (Finset.mem_filter.mp hm).2
      _ = (S'.card : ℝ) * (((typeClass (n := n) k).card : ℝ) * ∏ j : Fin p, q j ^ k j) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((n + 1 : ℕ) : ℝ) ^ p) *
            (((typeClass (n := n) k).card : ℝ) * ∏ j : Fin p, q j ^ k j) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _)
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le) _))
          have hcard_le : S'.card ≤ (n + 1) ^ p :=
            le_trans (Finset.card_filter_le _ _) (by simp [S, Fintype.card_piFinset])
          exact_mod_cast hcard_le
  have hexp_eq : ∏ j : Fin p, q j ^ k j = Real.exp (-((n : ℝ) * shannonEntropy q)) := by
    rw [shannonEntropy, mul_neg, neg_neg, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hkj : k j = 0
    · simp [hkj, q]
    · have hqj_pos : (0 : ℝ) < q j :=
        div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hkj)) hn_pos
      have hmul : (n : ℝ) * (q j * Real.log (q j)) = (k j : ℝ) * Real.log (q j) := by
        simp only [q]; field_simp [hn_pos.ne']
      rw [hmul, ← Real.log_pow, Real.exp_log (pow_pos hqj_pos _)]
  rw [hexp_eq] at hbound
  have hden_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ p :=
    lt_trans zero_lt_one (one_lt_pow₀ (by exact_mod_cast (by omega : 1 < n + 1)) (by omega))
  rw [div_le_iff₀ hden_pos]
  have hexp_pos : 0 < Real.exp ((n : ℝ) * shannonEntropy q) := Real.exp_pos _
  have hcancel : Real.exp ((n : ℝ) * shannonEntropy q) *
      Real.exp (-((n : ℝ) * shannonEntropy q)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_left hbound hexp_pos.le
  calc Real.exp ((n : ℝ) * shannonEntropy q)
      = Real.exp ((n : ℝ) * shannonEntropy q) * 1 := (mul_one _).symm
    _ ≤ Real.exp ((n : ℝ) * shannonEntropy q) *
          ((((n + 1 : ℕ) : ℝ) ^ p) *
            (((typeClass (n := n) k).card : ℝ) * Real.exp (-((n : ℝ) * shannonEntropy q)))) := hmul
    _ = ((typeClass (n := n) k).card : ℝ) * (((n + 1 : ℕ) : ℝ) ^ p) *
          (Real.exp ((n : ℝ) * shannonEntropy q) * Real.exp (-((n : ℝ) * shannonEntropy q))) := by
        ring
    _ = ((typeClass (n := n) k).card : ℝ) * (((n + 1 : ℕ) : ℝ) ^ p) := by
        rw [hcancel, mul_one]

/-! ### Type-constrained hypergraph regularity and prime modular hashing -/

private lemma max_mul_min_eq_of_eq {D₁ D₂ D₃ A₁ A₂ A₃ E : ℕ}
    (h1 : E = D₁ * A₁) (h2 : E = D₂ * A₂) (h3 : E = D₃ * A₃)
    (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hD₃ : 1 ≤ D₃) :
    max D₁ (max D₂ D₃) * min A₁ (min A₂ A₃) = E := by
  have hle : ∀ {d d' a a' : ℕ}, 1 ≤ d → 1 ≤ d' → d * a = d' * a' → d ≤ d' → a' ≤ a := by
    intro d d' a a' hd hd' heq hdd'
    by_contra hlt; push Not at hlt
    have := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < d')
    have := Nat.mul_le_mul_right a hdd'
    omega
  rcases le_total D₁ D₂ with h12 | h21
  · rcases le_total D₂ D₃ with h23 | h32
    · have h13 := le_trans h12 h23
      rw [max_eq_right h23, max_eq_right h13,
        min_eq_right (hle hD₂ hD₃ (h2.symm.trans h3) h23),
        min_eq_right (hle hD₁ hD₃ (h1.symm.trans h3) h13), ← h3]
    · rw [max_eq_left h32, max_eq_right h12,
        min_eq_left (hle hD₃ hD₂ (h3.symm.trans h2) h32),
        min_eq_right (hle hD₁ hD₂ (h1.symm.trans h2) h12), ← h2]
  · rcases le_total D₁ D₃ with h13 | h31
    · have h23 := le_trans h21 h13
      rw [max_eq_right h23, max_eq_right h13,
        min_eq_right (hle hD₂ hD₃ (h2.symm.trans h3) h23),
        min_eq_right (hle hD₁ hD₃ (h1.symm.trans h3) h13), ← h3]
    · rw [max_eq_left (max_le h21 h31),
        min_eq_left (le_min (hle hD₂ hD₁ (h2.symm.trans h1) h21)
          (hle hD₃ hD₁ (h3.symm.trans h1) h31)), ← h1]

private lemma card_filter_eq_of_perm_inv {p n : ℕ}
    (E : Finset ((Fin n → Fin p) × (Fin n → Fin p) × (Fin n → Fin p)))
    (hperm : ∀ e (σ : Equiv.Perm (Fin n)), e ∈ E →
      ((fun r ↦ e.1 (σ r)), (fun r ↦ e.2.1 (σ r)), (fun r ↦ e.2.2 (σ r))) ∈ E)
    (proj : ((Fin n → Fin p) × (Fin n → Fin p) × (Fin n → Fin p)) → (Fin n → Fin p))
    (hproj : ∀ e (σ : Equiv.Perm (Fin n)),
      proj ((fun r ↦ e.1 (σ r)), (fun r ↦ e.2.1 (σ r)), (fun r ↦ e.2.2 (σ r))) =
        fun r ↦ proj e (σ r))
    {a b : Fin n → Fin p} (σ : Equiv.Perm (Fin n)) (hσ : ∀ r, a (σ r) = b r) :
    (E.filter fun e ↦ proj e = a).card = (E.filter fun e ↦ proj e = b).card := by
  refine Finset.card_bij
    (fun e _ ↦ ((fun r ↦ e.1 (σ r)), (fun r ↦ e.2.1 (σ r)), (fun r ↦ e.2.2 (σ r)))) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter] at he ⊢
    refine ⟨hperm e σ he.1, ?_⟩
    rw [hproj, he.2]
    exact funext hσ
  · intro e₁ _ e₂ _ h
    have h1 : ∀ r, e₁.1 (σ r) = e₂.1 (σ r) := congrFun (congrArg Prod.fst h)
    have h2 : ∀ r, e₁.2.1 (σ r) = e₂.2.1 (σ r) := congrFun (congrArg (fun q ↦ q.2.1) h)
    have h3 : ∀ r, e₁.2.2 (σ r) = e₂.2.2 (σ r) := congrFun (congrArg (fun q ↦ q.2.2) h)
    exact Prod.ext (funext fun r ↦ by simpa using h1 (σ.symm r))
      (Prod.ext (funext fun r ↦ by simpa using h2 (σ.symm r))
        (funext fun r ↦ by simpa using h3 (σ.symm r)))
  · intro e he
    simp only [Finset.mem_filter] at he
    refine ⟨((fun r ↦ e.1 (σ.symm r)), (fun r ↦ e.2.1 (σ.symm r)),
      (fun r ↦ e.2.2 (σ.symm r))), ?_, ?_⟩
    · simp only [Finset.mem_filter]
      refine ⟨hperm e σ.symm he.1, ?_⟩
      rw [hproj, he.2]
      funext r
      rw [← hσ (σ.symm r), σ.apply_symm_apply]
    · exact Prod.ext (funext fun _ ↦ by simp)
        (Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp))

/-- Coordinate-permutation regularity of the type-constrained integer zero-sum hypergraph `E`
associated with a count vector `N` on `T_{p - 1}` summing to `n`. -/
theorem card_tripleHypergraph_eq_mul_deg {p n : ℕ}
    {N : Fin p × Fin p × Fin p → ℕ}
    (hN_supp : ∀ a b c : Fin p, a.val + b.val + c.val ≠ p - 1 → N (a, b, c) = 0)
    (hN_sum : ∑ t, N t = n)
    {k₁ k₂ k₃ : Fin p → ℕ}
    (hk₁ : ∀ j, ∑ b, ∑ c, N (j, b, c) = k₁ j)
    (hk₂ : ∀ j, ∑ a, ∑ c, N (a, j, c) = k₂ j)
    (hk₃ : ∀ j, ∑ a, ∑ b, N (a, b, j) = k₃ j) :
    let E : Finset ((Fin n → Fin p) × (Fin n → Fin p) × (Fin n → Fin p)) :=
      (typeClass (n := n) k₁ ×ˢ typeClass (n := n) k₂ ×ˢ typeClass (n := n) k₃).filter
        fun e ↦ ∀ r : Fin n, (e.1 r).val + (e.2.1 r).val + (e.2.2 r).val = p - 1
    E.Nonempty ∧
      ∃ D_X D_Y D_Z : ℕ,
        1 ≤ D_X ∧ 1 ≤ D_Y ∧ 1 ≤ D_Z ∧
        (∀ x ∈ typeClass (n := n) k₁, (E.filter fun e ↦ e.1 = x).card = D_X) ∧
        (∀ y ∈ typeClass (n := n) k₂, (E.filter fun e ↦ e.2.1 = y).card = D_Y) ∧
        (∀ z ∈ typeClass (n := n) k₃, (E.filter fun e ↦ e.2.2 = z).card = D_Z) ∧
        E.card = D_X * (typeClass (n := n) k₁).card ∧
        E.card = D_Y * (typeClass (n := n) k₂).card ∧
        E.card = D_Z * (typeClass (n := n) k₃).card ∧
        max D_X (max D_Y D_Z) *
          min (typeClass (n := n) k₁).card
            (min (typeClass (n := n) k₂).card (typeClass (n := n) k₃).card) = E.card := by
  intro E
  obtain ⟨f, hf⟩ := exists_fun_fiber_card_eq N hN_sum
  let x₀ : Fin n → Fin p := fun r ↦ (f r).1
  let y₀ : Fin n → Fin p := fun r ↦ (f r).2.1
  let z₀ : Fin n → Fin p := fun r ↦ (f r).2.2
  have hx₀ : x₀ ∈ typeClass k₁ := by
    simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    rw [← hk₁ j, Finset.card_eq_sum_card_fiberwise (f := fun r : Fin n ↦ ((f r).2.1, (f r).2.2))
      (t := (Finset.univ : Finset (Fin p × Fin p))) (fun _ _ ↦ Finset.mem_univ _),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← hf (j, b, c)]; congr 1; ext r; simp [x₀, Prod.ext_iff]
  have hy₀ : y₀ ∈ typeClass k₂ := by
    simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    rw [← hk₂ j, Finset.card_eq_sum_card_fiberwise (f := fun r : Fin n ↦ ((f r).1, (f r).2.2))
      (t := (Finset.univ : Finset (Fin p × Fin p))) (fun _ _ ↦ Finset.mem_univ _),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← hf (a, j, c)]; congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, y₀, Prod.ext_iff]; tauto
  have hz₀ : z₀ ∈ typeClass k₃ := by
    simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    rw [← hk₃ j, Finset.card_eq_sum_card_fiberwise (f := fun r : Fin n ↦ ((f r).1, (f r).2.1))
      (t := (Finset.univ : Finset (Fin p × Fin p))) (fun _ _ ↦ Finset.mem_univ _),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← hf (a, b, j)]; congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, z₀, Prod.ext_iff]; tauto
  have he₀ : (x₀, y₀, z₀) ∈ E := by
    simp only [E, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hx₀, hy₀, hz₀⟩, fun r ↦ ?_⟩
    by_contra hne
    have h0 : N (f r) = 0 := hN_supp (f r).1 (f r).2.1 (f r).2.2 hne
    have hpos : 0 < (Finset.univ.filter fun r' : Fin n ↦ f r' = f r).card :=
      Finset.card_pos.mpr ⟨r, by simp⟩
    rw [hf (f r), h0] at hpos; omega
  have hperm_E : ∀ e (σ : Equiv.Perm (Fin n)), e ∈ E →
      ((fun r ↦ e.1 (σ r)), (fun r ↦ e.2.1 (σ r)), (fun r ↦ e.2.2 (σ r))) ∈ E := by
    intro e σ he
    simp only [E, Finset.mem_filter, Finset.mem_product] at he ⊢
    exact ⟨⟨comp_perm_mem_typeClass he.1.1 σ, comp_perm_mem_typeClass he.1.2.1 σ,
      comp_perm_mem_typeClass he.1.2.2 σ⟩, fun r ↦ he.2 (σ r)⟩
  let D_X := (E.filter fun e ↦ e.1 = x₀).card
  let D_Y := (E.filter fun e ↦ e.2.1 = y₀).card
  let D_Z := (E.filter fun e ↦ e.2.2 = z₀).card
  have hDX_pos : 1 ≤ D_X := Finset.card_pos.mpr ⟨(x₀, y₀, z₀), by simp [he₀]⟩
  have hDY_pos : 1 ≤ D_Y := Finset.card_pos.mpr ⟨(x₀, y₀, z₀), by simp [he₀]⟩
  have hDZ_pos : 1 ≤ D_Z := Finset.card_pos.mpr ⟨(x₀, y₀, z₀), by simp [he₀]⟩
  have hDX_eq : ∀ x ∈ typeClass (n := n) k₁, (E.filter fun e ↦ e.1 = x).card = D_X := fun x hx ↦ by
    obtain ⟨σ, hσ⟩ := exists_perm_of_mem_typeClass hx hx₀
    exact card_filter_eq_of_perm_inv E hperm_E (fun e ↦ e.1) (fun _ _ ↦ rfl) σ hσ
  have hDY_eq : ∀ y ∈ typeClass (n := n) k₂, (E.filter fun e ↦ e.2.1 = y).card = D_Y :=
    fun y hy ↦ by
      obtain ⟨σ, hσ⟩ := exists_perm_of_mem_typeClass hy hy₀
      exact card_filter_eq_of_perm_inv E hperm_E (fun e ↦ e.2.1) (fun _ _ ↦ rfl) σ hσ
  have hDZ_eq : ∀ z ∈ typeClass (n := n) k₃, (E.filter fun e ↦ e.2.2 = z).card = D_Z :=
    fun z hz ↦ by
      obtain ⟨σ, hσ⟩ := exists_perm_of_mem_typeClass hz hz₀
      exact card_filter_eq_of_perm_inv E hperm_E (fun e ↦ e.2.2) (fun _ _ ↦ rfl) σ hσ
  have hE_X : E.card = D_X * (typeClass (n := n) k₁).card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun e ↦ e.1) (s := E)
      (t := typeClass (n := n) k₁) (fun e he ↦ (mem_triple_product (Finset.mem_filter.mp he).1).1)
    rw [h, Finset.sum_congr rfl hDX_eq, Finset.sum_const, smul_eq_mul, mul_comm]
  have hE_Y : E.card = D_Y * (typeClass (n := n) k₂).card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun e ↦ e.2.1) (s := E)
      (t := typeClass (n := n) k₂)
      (fun e he ↦ (mem_triple_product (Finset.mem_filter.mp he).1).2.1)
    rw [h, Finset.sum_congr rfl hDY_eq, Finset.sum_const, smul_eq_mul, mul_comm]
  have hE_Z : E.card = D_Z * (typeClass (n := n) k₃).card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun e ↦ e.2.2) (s := E)
      (t := typeClass (n := n) k₃)
      (fun e he ↦ (mem_triple_product (Finset.mem_filter.mp he).1).2.2)
    rw [h, Finset.sum_congr rfl hDZ_eq, Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨⟨(x₀, y₀, z₀), he₀⟩, D_X, D_Y, D_Z, hDX_pos, hDY_pos, hDZ_pos,
    hDX_eq, hDY_eq, hDZ_eq, hE_X, hE_Y, hE_Z,
    max_mul_min_eq_of_eq hE_X hE_Y hE_Z hDX_pos hDY_pos hDZ_pos⟩

private lemma card_hash_conflict_le {p n M : ℕ} [Fact M.Prime] (hMp : p < M)
    (B : Finset ℕ) (x y u u' : Fin n → Fin p) (hu : u ≠ u') :
    (Finset.univ.filter fun ω : (Fin n → ZMod M) × ZMod M × ZMod M ↦
      ∃ b ∈ B,
        ω.2.1 + ∑ r : Fin n, ω.1 r * ((x r).val : ZMod M) = (b : ZMod M) ∧
        ω.2.2 + ∑ r : Fin n, ω.1 r * ((y r).val : ZMod M) = (b : ZMod M) ∧
        ∑ r : Fin n, ω.1 r * (((u' r).val : ZMod M) - ((u r).val : ZMod M)) = 0).card ≤
      B.card * M ^ (n - 1) := by
  have hne_exists : ∃ r₀ : Fin n, u r₀ ≠ u' r₀ := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  obtain ⟨r₀, hr₀⟩ := hne_exists
  let d : Fin n → ZMod M := fun r ↦ ((u' r).val : ZMod M) - ((u r).val : ZMod M)
  have hd_ne : d r₀ ≠ 0 := by
    intro h0
    have hval := congrArg ZMod.val (sub_eq_zero.mp h0)
    rw [ZMod.val_natCast_of_lt (lt_trans (u' r₀).isLt hMp),
      ZMod.val_natCast_of_lt (lt_trans (u r₀).isLt hMp)] at hval
    exact hr₀ (Fin.ext hval.symm)
  let Φ' : ({r : Fin n // r ≠ r₀} → ZMod M) × ℕ → (Fin n → ZMod M) × ZMod M × ZMod M :=
    fun ⟨w', b⟩ ↦
      let w : Fin n → ZMod M := fun r ↦
        if h : r = r₀ then
          -((d r₀)⁻¹ * ∑ s : {r : Fin n // r ≠ r₀}, w' s * d s.1)
        else w' ⟨r, h⟩
      (w, (b : ZMod M) - ∑ r : Fin n, w r * ((x r).val : ZMod M),
          (b : ZMod M) - ∑ r : Fin n, w r * ((y r).val : ZMod M))
  have hsub :
      (Finset.univ.filter fun ω : (Fin n → ZMod M) × ZMod M × ZMod M ↦
        ∃ b ∈ B,
          ω.2.1 + ∑ r : Fin n, ω.1 r * ((x r).val : ZMod M) = (b : ZMod M) ∧
          ω.2.2 + ∑ r : Fin n, ω.1 r * ((y r).val : ZMod M) = (b : ZMod M) ∧
          ∑ r : Fin n, ω.1 r * d r = 0) ⊆
      ((Finset.univ : Finset ({r : Fin n // r ≠ r₀} → ZMod M)) ×ˢ B).image Φ' := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    obtain ⟨b, hbB, hx_eq, hy_eq, hlin⟩ := hω
    refine Finset.mem_image.mpr ⟨(fun s ↦ ω.1 s.1, b),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, hbB⟩, ?_⟩
    have hw_app : ∀ r : Fin n,
        (if h : r = r₀ then
          -((d r₀)⁻¹ * ∑ s : {r : Fin n // r ≠ r₀}, ω.1 s.1 * d s.1)
        else ω.1 r) = ω.1 r := by
      intro r
      split_ifs with h
      · rw [h]
        have hsplit : ω.1 r₀ * d r₀ + ∑ s : {r : Fin n // r ≠ r₀}, ω.1 s.1 * d s.1 = 0 := by
          rw [← hlin, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
          congr 1
          exact (Finset.sum_subtype (Finset.univ.erase r₀)
            (fun _ ↦ by simp) (fun s ↦ ω.1 s * d s)).symm
        have h1 : ω.1 r₀ * d r₀ = -(∑ s : {r : Fin n // r ≠ r₀}, ω.1 s.1 * d s.1) :=
          eq_neg_of_add_eq_zero_left hsplit
        calc -((d r₀)⁻¹ * ∑ s : {r : Fin n // r ≠ r₀}, ω.1 s.1 * d s.1)
            = (d r₀)⁻¹ * (ω.1 r₀ * d r₀) := by rw [← mul_neg, ← h1]
          _ = ω.1 r₀ * ((d r₀)⁻¹ * d r₀) := by ring
          _ = ω.1 r₀ := by rw [inv_mul_cancel₀ hd_ne, mul_one]
      · rfl
    refine Prod.ext (funext hw_app) (Prod.ext ?_ ?_)
    · dsimp only [Φ']
      simp only [hw_app]
      rw [← hx_eq]; ring
    · dsimp only [Φ']
      simp only [hw_app]
      rw [← hy_eq]; ring
  have hcard_compl : Fintype.card {r : Fin n // r ≠ r₀} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {r : Fin n // r = r₀} = 1 := Fintype.card_unique
    rw [h1]
  calc (Finset.univ.filter _).card
      ≤ (((Finset.univ : Finset ({r : Fin n // r ≠ r₀} → ZMod M)) ×ˢ B).image Φ').card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.univ : Finset ({r : Fin n // r ≠ r₀} → ZMod M)) ×ˢ B).card :=
        Finset.card_image_le
    _ = B.card * M ^ (n - 1) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          ZMod.card, Finset.card_univ, hcard_compl, mul_comm]

private lemma sum_val_of_mem_typeClass {p n : ℕ} {k : Fin p → ℕ} {x : Fin n → Fin p}
    (hx : x ∈ typeClass k) :
    ∑ r : Fin n, (x r).val = ∑ j : Fin p, j.val * k j := by
  simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rw [← Finset.sum_fiberwise_of_maps_to (g := x) (t := (Finset.univ : Finset (Fin p)))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ x r = j), (x r).val =
      ∑ _r ∈ Finset.univ.filter (fun r : Fin n ↦ x r = j), j.val := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [hr]
  rw [hconst, Finset.sum_const, smul_eq_mul, hx j, mul_comm]

private lemma sum_diff_mul_eq_zero_of_affine_eq {p n M : ℕ}
    (w : Fin n → ZMod M) (c : ZMod M) (u u' : Fin n → Fin p)
    (h : c + ∑ r : Fin n, w r * ((u' r).val : ZMod M) =
      c + ∑ r : Fin n, w r * ((u r).val : ZMod M)) :
    ∑ r : Fin n, w r * (((u' r).val : ZMod M) - ((u r).val : ZMod M)) = 0 := by
  have hsub : ∑ r : Fin n, w r * ((u' r).val : ZMod M) -
      ∑ r : Fin n, w r * ((u r).val : ZMod M) = 0 := sub_eq_zero.mpr (add_left_cancel h)
  rw [← hsub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma card_pairs_sharing_proj_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset α) (proj : α → β) {D : ℕ}
    (hD : ∀ e ∈ E, (E.filter fun e' ↦ proj e' = proj e).card ≤ D) :
    ((E ×ˢ E).filter fun q ↦ q.1 ≠ q.2 ∧ proj q.1 = proj q.2).card ≤ E.card * D := by
  have hsub : ((E ×ˢ E).filter fun q ↦ q.1 ≠ q.2 ∧ proj q.1 = proj q.2) ⊆
      (E ×ˢ E).filter fun q ↦ proj q.1 = proj q.2 :=
    fun _ hq ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.2⟩
  calc ((E ×ˢ E).filter fun q ↦ q.1 ≠ q.2 ∧ proj q.1 = proj q.2).card
      ≤ ((E ×ˢ E).filter fun q ↦ proj q.1 = proj q.2).card := Finset.card_le_card hsub
    _ = ∑ e ∈ E, (E.filter fun e' ↦ proj e' = proj e).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun e _ ↦ by simp only [Finset.card_filter, eq_comm]
    _ ≤ ∑ _e ∈ E, D := Finset.sum_le_sum hD
    _ = E.card * D := by simp

/-- Modular Behrend hashing and isolation deletion: given a prime `p`, integer count vector `N` on
`T_{p - 1}` summing to `n`, prime `M > max(p, 6 * D)` where `D` upper-bounds all vertex degrees of
the type-constrained hypergraph `E`, and a three-term arithmetic progression-free set
`B ⊆ {1, ..., ⌊(M - 1) / 2⌋}`, there exists a tricolored sum-free family in `(ZMod p)^n` of
cardinality at least `|E| * |B| / (2 * M^2)`. -/
theorem exists_tricolored_sumFree_of_counts {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {N : Fin p × Fin p × Fin p → ℕ}
    (hN_supp : ∀ a b c : Fin p, a.val + b.val + c.val ≠ p - 1 → N (a, b, c) = 0)
    (hN_sum : ∑ t, N t = n)
    {k₁ k₂ k₃ : Fin p → ℕ}
    (hk₁ : ∀ j, ∑ b, ∑ c, N (j, b, c) = k₁ j)
    (hk₂ : ∀ j, ∑ a, ∑ c, N (a, j, c) = k₂ j)
    (hk₃ : ∀ j, ∑ a, ∑ b, N (a, b, j) = k₃ j)
    {D M : ℕ} (hM_prime : M.Prime) (hMp : p < M) (hMD : 6 * D < M)
    {B : Finset ℕ} (hB_sub : B ⊆ Finset.Icc 1 ((M - 1) / 2))
    (hB_ap : ThreeAPFree (B : Set ℕ)) :
    let E : Finset ((Fin n → Fin p) × (Fin n → Fin p) × (Fin n → Fin p)) :=
      (typeClass (n := n) k₁ ×ˢ typeClass (n := n) k₂ ×ˢ typeClass (n := n) k₃).filter
        fun e ↦ ∀ r : Fin n, (e.1 r).val + (e.2.1 r).val + (e.2.2 r).val = p - 1
    (∀ x ∈ typeClass (n := n) k₁, (E.filter fun e ↦ e.1 = x).card ≤ D) →
    (∀ y ∈ typeClass (n := n) k₂, (E.filter fun e ↦ e.2.1 = y).card ≤ D) →
    (∀ z ∈ typeClass (n := n) k₃, (E.filter fun e ↦ e.2.2 = z).card ≤ D) →
    ∃ (m : ℕ) (x y z : Fin m → Fin n → ZMod p),
      (∀ i j k : Fin m, x i + y j + z k = 0 ↔ i = j ∧ j = k) ∧
      (E.card : ℝ) * (B.card : ℝ) / (2 * (M : ℝ) ^ 2) ≤ (m : ℝ) := by
  intro E hDX hDY hDZ
  have : Fact M.Prime := ⟨hM_prime⟩
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hM_gt2 : 2 < M := by omega
  have hB_lt : ∀ b ∈ B, b < M := fun b hb ↦ by
    have := Finset.mem_Icc.mp (hB_sub hb); omega
  have hB_inj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, (b₁ : ZMod M) = (b₂ : ZMod M) → b₁ = b₂ :=
    fun b₁ hb₁ b₂ hb₂ h ↦ by
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (hB_lt b₁ hb₁), ZMod.val_natCast_of_lt (hB_lt b₂ hb₂)] at hv
  let hX : ((Fin n → ZMod M) × ZMod M × ZMod M) → (Fin n → Fin p) → ZMod M :=
    fun ω x ↦ ω.2.1 + ∑ r : Fin n, ω.1 r * ((x r).val : ZMod M)
  let hY : ((Fin n → ZMod M) × ZMod M × ZMod M) → (Fin n → Fin p) → ZMod M :=
    fun ω y ↦ ω.2.2 + ∑ r : Fin n, ω.1 r * ((y r).val : ZMod M)
  let hZ : ((Fin n → ZMod M) × ZMod M × ZMod M) → (Fin n → Fin p) → ZMod M :=
    fun ω z ↦ ω.2.1 + ω.2.2 + ∑ r : Fin n, ω.1 r * ((p - 1 - (z r).val : ℕ) : ZMod M)
  have hhash_add : ∀ ω e, e ∈ E → hX ω e.1 + hY ω e.2.1 = hZ ω e.2.2 := by
    intro ω e he
    have hsum := (Finset.mem_filter.mp he).2
    simp only [hX, hY, hZ]
    have hcoord : ∑ r : Fin n, ω.1 r * ((e.1 r).val : ZMod M) +
        ∑ r : Fin n, ω.1 r * ((e.2.1 r).val : ZMod M) =
        ∑ r : Fin n, ω.1 r * ((p - 1 - (e.2.2 r).val : ℕ) : ZMod M) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr : (e.1 r).val + (e.2.1 r).val = p - 1 - (e.2.2 r).val := by have := hsum r; omega
      rw [← mul_add, ← Nat.cast_add, hr]
    linear_combination hcoord
  let Egood : ((Fin n → ZMod M) × ZMod M × ZMod M) →
      Finset ((Fin n → Fin p) × (Fin n → Fin p) × (Fin n → Fin p)) :=
    fun ω ↦ E.filter fun e ↦ ∃ b ∈ B, hX ω e.1 = (b : ZMod M) ∧ hY ω e.2.1 = (b : ZMod M)
  let C : ((Fin n → ZMod M) × ZMod M × ZMod M) → Finset _ :=
    fun ω ↦ (Egood ω ×ˢ Egood ω).filter fun q ↦
      q.1 ≠ q.2 ∧ (q.1.1 = q.2.1 ∨ q.1.2.1 = q.2.2.1 ∨ q.1.2.2 = q.2.2.2)
  let F : ((Fin n → ZMod M) × ZMod M × ZMod M) →
      Finset ((Fin n → Fin p) × (Fin n → Fin p) × (Fin n → Fin p)) :=
    fun ω ↦ (Egood ω).filter fun e ↦
      ∀ e' ∈ Egood ω, (e.1 = e'.1 ∨ e.2.1 = e'.2.1 ∨ e.2.2 = e'.2.2) → e' = e
  have hdel : ∀ ω, (Egood ω).card ≤ (F ω).card + (C ω).card := by
    intro ω
    have hsdiff : (Egood ω \ F ω) ⊆ (C ω).image Prod.fst := by
      intro e he
      rw [Finset.mem_sdiff] at he
      have hnot : ¬ ∀ e' ∈ Egood ω, (e.1 = e'.1 ∨ e.2.1 = e'.2.1 ∨ e.2.2 = e'.2.2) → e' = e :=
        fun hall ↦ he.2 (Finset.mem_filter.mpr ⟨he.1, hall⟩)
      push Not at hnot
      obtain ⟨e', he', hshare, hne⟩ := hnot
      exact Finset.mem_image.mpr ⟨(e, e'), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨he.1, he'⟩, hne.symm, hshare⟩, rfl⟩
    have hFsub : F ω ⊆ Egood ω := fun _ he ↦ (Finset.mem_filter.mp he).1
    have h1 := le_trans (Finset.card_le_card hsdiff) Finset.card_image_le
    have h2 := Finset.card_sdiff_add_card_eq_card hFsub
    omega
  have hsum_good : ∑ ω : (Fin n → ZMod M) × ZMod M × ZMod M, (Egood ω).card =
      E.card * B.card * M ^ n := by
    have hswap : ∑ ω : (Fin n → ZMod M) × ZMod M × ZMod M, (Egood ω).card =
        ∑ e ∈ E, (Finset.univ.filter fun ω : (Fin n → ZMod M) × ZMod M × ZMod M ↦
          e ∈ Egood ω).card := by
      calc ∑ ω : (Fin n → ZMod M) × ZMod M × ZMod M, (Egood ω).card
          = ∑ ω, ∑ e ∈ E, if ∃ b ∈ B, hX ω e.1 = (b : ZMod M) ∧ hY ω e.2.1 = (b : ZMod M)
              then 1 else 0 := by simp only [Egood, Finset.card_filter]
        _ = ∑ e ∈ E, ∑ ω, if ∃ b ∈ B, hX ω e.1 = (b : ZMod M) ∧ hY ω e.2.1 = (b : ZMod M)
              then 1 else 0 := Finset.sum_comm
        _ = ∑ e ∈ E, (Finset.univ.filter fun ω : (Fin n → ZMod M) × ZMod M × ZMod M ↦
              e ∈ Egood ω).card := by
            refine Finset.sum_congr rfl fun e he ↦ ?_
            simp only [Finset.card_filter, Egood, Finset.mem_filter, he, true_and]
    rw [hswap]
    have heach : ∀ e ∈ E,
        (Finset.univ.filter fun ω : (Fin n → ZMod M) × ZMod M × ZMod M ↦ e ∈ Egood ω).card =
          B.card * M ^ n := by
      intro e he
      let ψ : (Fin n → ZMod M) × ℕ → (Fin n → ZMod M) × ZMod M × ZMod M :=
        fun ⟨w, b⟩ ↦ (w, (b : ZMod M) - ∑ r : Fin n, w r * ((e.1 r).val : ZMod M),
          (b : ZMod M) - ∑ r : Fin n, w r * ((e.2.1 r).val : ZMod M))
      trans ((Finset.univ : Finset (Fin n → ZMod M)) ×ˢ B).card
      · refine (Finset.card_bij (fun p _ ↦ ψ p) ?_ ?_ ?_).symm
        · intro ⟨w, b⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Egood, he, ψ, hX, hY]
          exact ⟨b, (Finset.mem_product.mp hp).2, by ring, by ring⟩
        · intro ⟨w₁, b₁⟩ hp₁ ⟨w₂, b₂⟩ hp₂ heq
          have hw : w₁ = w₂ := congrArg Prod.fst heq; subst hw
          have hb_eq : (b₁ : ZMod M) = (b₂ : ZMod M) :=
            sub_left_inj.mp (congrArg (fun ω ↦ ω.2.1) heq)
          exact Prod.ext rfl (hB_inj b₁ (Finset.mem_product.mp hp₁).2
            b₂ (Finset.mem_product.mp hp₂).2 hb_eq)
        · intro ω hω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Egood, he] at hω
          obtain ⟨b, hb, hx_eq, hy_eq⟩ := hω
          refine ⟨(ω.1, b), Finset.mem_product.mpr ⟨Finset.mem_univ _, hb⟩,
            Prod.ext rfl (Prod.ext ?_ ?_)⟩
          · dsimp only [ψ]; rw [← hx_eq]; simp [hX]
          · dsimp only [ψ]; rw [← hy_eq]; simp [hY]
      · rw [Finset.card_product, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          ZMod.card, Finset.card_univ, Fintype.card_fin, mul_comm]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_assoc]
  have hsum_C : ∑ ω : (Fin n → ZMod M) × ZMod M × ZMod M, (C ω).card ≤
      3 * E.card * D * B.card * M ^ (n - 1) := by
    let P1 := (E ×ˢ E).filter fun q ↦ q.1 ≠ q.2 ∧ q.1.1 = q.2.1
    let P2 := (E ×ˢ E).filter fun q ↦ q.1 ≠ q.2 ∧ q.1.2.1 = q.2.2.1
    let P3 := (E ×ˢ E).filter fun q ↦ q.1 ≠ q.2 ∧ q.1.2.2 = q.2.2.2
    have hP1_card : P1.card ≤ E.card * D := card_pairs_sharing_proj_le E (fun e ↦ e.1)
      fun e he ↦ hDX e.1 (mem_triple_product (Finset.mem_filter.mp he).1).1
    have hP2_card : P2.card ≤ E.card * D := card_pairs_sharing_proj_le E (fun e ↦ e.2.1)
      fun e he ↦ hDY e.2.1 (mem_triple_product (Finset.mem_filter.mp he).1).2.1
    have hP3_card : P3.card ≤ E.card * D := card_pairs_sharing_proj_le E (fun e ↦ e.2.2)
      fun e he ↦ hDZ e.2.2 (mem_triple_product (Finset.mem_filter.mp he).1).2.2
    have hC_sub : ∀ ω, (C ω).card ≤
        (P1.filter fun q ↦ q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω).card +
        (P2.filter fun q ↦ q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω).card +
        (P3.filter fun q ↦ q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω).card := by
      intro ω
      have hsub : C ω ⊆ (P1.filter fun q ↦ q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω) ∪
          (P2.filter fun q ↦ q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω) ∪
          (P3.filter fun q ↦ q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω) := by
        intro q hq
        simp only [C, P1, P2, P3, Finset.mem_filter, Finset.mem_product, Finset.mem_union] at hq ⊢
        have hq1E := (Finset.mem_filter.mp hq.1.1).1
        have hq2E := (Finset.mem_filter.mp hq.1.2).1
        rcases hq.2.2 with h1 | h2 | h3
        · left; left; exact ⟨⟨⟨hq1E, hq2E⟩, hq.2.1, h1⟩, hq.1.1, hq.1.2⟩
        · left; right; exact ⟨⟨⟨hq1E, hq2E⟩, hq.2.1, h2⟩, hq.1.1, hq.1.2⟩
        · right; exact ⟨⟨⟨hq1E, hq2E⟩, hq.2.1, h3⟩, hq.1.1, hq.1.2⟩
      exact le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hS1 : ∑ ω : (Fin n → ZMod M) × ZMod M × ZMod M,
        (P1.filter fun q ↦ q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω).card ≤
        E.card * D * (B.card * M ^ (n - 1)) := by
      have hswap : ∑ ω : (Fin n → ZMod M) × ZMod M × ZMod M,
          (P1.filter fun q ↦ q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω).card =
          ∑ q ∈ P1, (Finset.univ.filter fun ω : (Fin n → ZMod M) × ZMod M × ZMod M ↦
            q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      rw [hswap]
      calc ∑ q ∈ P1, (Finset.univ.filter fun ω : (Fin n → ZMod M) × ZMod M × ZMod M ↦
            q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω).card
          ≤ ∑ _q ∈ P1, (B.card * M ^ (n - 1)) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            simp only [P1, Finset.mem_filter, Finset.mem_product] at hq
            have hy_ne : q.1.2.1 ≠ q.2.2.1 := fun hy_eq ↦ hq.2.1 (Prod.ext hq.2.2
              (Prod.ext hy_eq (funext fun r ↦ Fin.ext (by
                have h1 := (Finset.mem_filter.mp hq.1.1).2 r
                have h2 := (Finset.mem_filter.mp hq.1.2).2 r
                rw [hq.2.2, hy_eq] at h1; omega))))
            refine le_trans (Finset.card_le_card fun ω hω ↦ ?_)
              (card_hash_conflict_le hMp B q.1.1 q.1.2.1 q.1.2.1 q.2.2.1 hy_ne)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Egood] at hω ⊢
            obtain ⟨b₁, hb₁, hx₁, hy₁⟩ := hω.1.2
            obtain ⟨b₂, _, hx₂, hy₂⟩ := hω.2.2
            have hb_eq : (b₁ : ZMod M) = (b₂ : ZMod M) := by rw [← hx₁, hq.2.2, hx₂]
            exact ⟨b₁, hb₁, hx₁, hy₁, sum_diff_mul_eq_zero_of_affine_eq ω.1 ω.2.2
              q.1.2.1 q.2.2.1 (by simpa [hY] using hy₂.trans (hb_eq.symm.trans hy₁.symm))⟩
        _ = P1.card * (B.card * M ^ (n - 1)) := by simp
        _ ≤ E.card * D * (B.card * M ^ (n - 1)) := Nat.mul_le_mul_right _ hP1_card
    have hS2 : ∑ ω : (Fin n → ZMod M) × ZMod M × ZMod M,
        (P2.filter fun q ↦ q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω).card ≤
        E.card * D * (B.card * M ^ (n - 1)) := by
      have hswap : ∑ ω : (Fin n → ZMod M) × ZMod M × ZMod M,
          (P2.filter fun q ↦ q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω).card =
          ∑ q ∈ P2, (Finset.univ.filter fun ω : (Fin n → ZMod M) × ZMod M × ZMod M ↦
            q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      rw [hswap]
      calc ∑ q ∈ P2, (Finset.univ.filter fun ω : (Fin n → ZMod M) × ZMod M × ZMod M ↦
            q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω).card
          ≤ ∑ _q ∈ P2, (B.card * M ^ (n - 1)) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            simp only [P2, Finset.mem_filter, Finset.mem_product] at hq
            have hx_ne : q.1.1 ≠ q.2.1 := fun hx_eq ↦ hq.2.1 (Prod.ext hx_eq
              (Prod.ext hq.2.2 (funext fun r ↦ Fin.ext (by
                have h1 := (Finset.mem_filter.mp hq.1.1).2 r
                have h2 := (Finset.mem_filter.mp hq.1.2).2 r
                rw [hx_eq, hq.2.2] at h1; omega))))
            refine le_trans (Finset.card_le_card fun ω hω ↦ ?_)
              (card_hash_conflict_le hMp B q.1.1 q.1.2.1 q.1.1 q.2.1 hx_ne)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Egood] at hω ⊢
            obtain ⟨b₁, hb₁, hx₁, hy₁⟩ := hω.1.2
            obtain ⟨b₂, _, hx₂, hy₂⟩ := hω.2.2
            have hb_eq : (b₁ : ZMod M) = (b₂ : ZMod M) := by rw [← hy₁, hq.2.2, hy₂]
            exact ⟨b₁, hb₁, hx₁, hy₁, sum_diff_mul_eq_zero_of_affine_eq ω.1 ω.2.1
              q.1.1 q.2.1 (by simpa [hX] using hx₂.trans (hb_eq.symm.trans hx₁.symm))⟩
        _ = P2.card * (B.card * M ^ (n - 1)) := by simp
        _ ≤ E.card * D * (B.card * M ^ (n - 1)) := Nat.mul_le_mul_right _ hP2_card
    have hS3 : ∑ ω : (Fin n → ZMod M) × ZMod M × ZMod M,
        (P3.filter fun q ↦ q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω).card ≤
        E.card * D * (B.card * M ^ (n - 1)) := by
      have hswap : ∑ ω : (Fin n → ZMod M) × ZMod M × ZMod M,
          (P3.filter fun q ↦ q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω).card =
          ∑ q ∈ P3, (Finset.univ.filter fun ω : (Fin n → ZMod M) × ZMod M × ZMod M ↦
            q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      rw [hswap]
      calc ∑ q ∈ P3, (Finset.univ.filter fun ω : (Fin n → ZMod M) × ZMod M × ZMod M ↦
            q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω).card
          ≤ ∑ _q ∈ P3, (B.card * M ^ (n - 1)) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            simp only [P3, Finset.mem_filter, Finset.mem_product] at hq
            have hx_ne : q.1.1 ≠ q.2.1 := fun hx_eq ↦ hq.2.1 (Prod.ext hx_eq
              (Prod.ext (funext fun r ↦ Fin.ext (by
                have h1 := (Finset.mem_filter.mp hq.1.1).2 r
                have h2 := (Finset.mem_filter.mp hq.1.2).2 r
                rw [hx_eq, hq.2.2] at h1; omega)) hq.2.2))
            refine le_trans (Finset.card_le_card fun ω hω ↦ ?_)
              (card_hash_conflict_le hMp B q.1.1 q.1.2.1 q.1.1 q.2.1 hx_ne)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Egood] at hω ⊢
            obtain ⟨b₁, hb₁, hx₁, hy₁⟩ := hω.1.2
            obtain ⟨b₂, _, hx₂, hy₂⟩ := hω.2.2
            have h2_ne : (2 : ZMod M) ≠ 0 := fun h20 ↦ by
              have hv := congrArg ZMod.val h20
              rw [show (2 : ZMod M) = ((2 : ℕ) : ZMod M) by norm_num,
                ZMod.val_natCast_of_lt hM_gt2, ZMod.val_zero] at hv; omega
            have h2b : (2 : ZMod M) * (b₁ : ZMod M) = (2 : ZMod M) * (b₂ : ZMod M) := by
              have hz1 := hhash_add ω q.1 hq.1.1
              have hz2 := hhash_add ω q.2 hq.1.2
              rw [hx₁, hy₁, hq.2.2] at hz1; rw [hx₂, hy₂] at hz2
              linear_combination hz1 - hz2
            have hb_eq := mul_left_cancel₀ h2_ne h2b
            exact ⟨b₁, hb₁, hx₁, hy₁, sum_diff_mul_eq_zero_of_affine_eq ω.1 ω.2.1
              q.1.1 q.2.1 (by simpa [hX] using hx₂.trans (hb_eq.symm.trans hx₁.symm))⟩
        _ = P3.card * (B.card * M ^ (n - 1)) := by simp
        _ ≤ E.card * D * (B.card * M ^ (n - 1)) := Nat.mul_le_mul_right _ hP3_card
    calc ∑ ω : (Fin n → ZMod M) × ZMod M × ZMod M, (C ω).card
        ≤ (∑ ω, (P1.filter fun q ↦ q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω).card) +
          (∑ ω, (P2.filter fun q ↦ q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω).card) +
          (∑ ω, (P3.filter fun q ↦ q.1 ∈ Egood ω ∧ q.2 ∈ Egood ω).card) := by
          simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum fun ω _ ↦ hC_sub ω
      _ ≤ 3 * E.card * D * B.card * M ^ (n - 1) := by
          have : E.card * D * (B.card * M ^ (n - 1)) + E.card * D * (B.card * M ^ (n - 1)) +
              E.card * D * (B.card * M ^ (n - 1)) = 3 * E.card * D * B.card * M ^ (n - 1) := by
            ring
          omega
  have hsum_F : (E.card : ℝ) * (B.card : ℝ) * (M : ℝ) ^ n ≤
      2 * ∑ ω : (Fin n → ZMod M) × ZMod M × ZMod M, ((F ω).card : ℝ) := by
    have hdelR : (E.card : ℝ) * (B.card : ℝ) * (M : ℝ) ^ n ≤
        (∑ ω : (Fin n → ZMod M) × ZMod M × ZMod M, ((F ω).card : ℝ)) +
          3 * (E.card : ℝ) * (D : ℝ) * (B.card : ℝ) * (M : ℝ) ^ (n - 1) := by
      have h1 : (E.card * B.card * M ^ n : ℕ) ≤
          (∑ ω : (Fin n → ZMod M) × ZMod M × ZMod M, (F ω).card) +
            3 * E.card * D * B.card * M ^ (n - 1) := by
        rw [← hsum_good]
        exact le_trans (by rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun ω _ ↦ hdel ω)
          (Nat.add_le_add_left hsum_C _)
      exact_mod_cast h1
    have hMpow : (M : ℝ) ^ n = (M : ℝ) * (M : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    have h6D : 6 * (D : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMD.le
    rw [hMpow] at hdelR ⊢
    nlinarith [mul_le_mul_of_nonneg_right h6D
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg E.card) (Nat.cast_nonneg B.card))
        (pow_nonneg (Nat.cast_nonneg M) (n - 1)))]
  have hex_ω : ∃ ω : (Fin n → ZMod M) × ZMod M × ZMod M,
      (E.card : ℝ) * (B.card : ℝ) / (2 * (M : ℝ) ^ 2) ≤ ((F ω).card : ℝ) := by
    by_contra hall; push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty (α := (Fin n → ZMod M) × ZMod M × ZMod M)) fun ω _ ↦ hall ω
    have hΩ_card : (Finset.univ : Finset ((Fin n → ZMod M) × ZMod M × ZMod M)).card =
        M ^ n * M * M := by simp [Fintype.card_pi, ZMod.card]; ring
    rw [Finset.sum_const, nsmul_eq_mul, hΩ_card] at hlt
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_prime.pos
    have hM2_ne : (M : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hM_pos.ne'
    have hsimp : ((M ^ n * M * M : ℕ) : ℝ) *
        ((E.card : ℝ) * (B.card : ℝ) / (2 * (M : ℝ) ^ 2)) =
        (E.card : ℝ) * (B.card : ℝ) * (M : ℝ) ^ n / 2 := by
      push_cast
      calc (M : ℝ) ^ n * (M : ℝ) * (M : ℝ) *
            ((E.card : ℝ) * (B.card : ℝ) / (2 * (M : ℝ) ^ 2))
          = ((E.card : ℝ) * (B.card : ℝ) * (M : ℝ) ^ n / 2) * ((M : ℝ) ^ 2 / (M : ℝ) ^ 2) := by
            ring
        _ = (E.card : ℝ) * (B.card : ℝ) * (M : ℝ) ^ n / 2 := by rw [div_self hM2_ne, mul_one]
    linarith
  obtain ⟨ω, hω_card⟩ := hex_ω
  let m := (F ω).card
  let eFin : Fin m ≃ {e // e ∈ F ω} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (F ω))).symm
  let x : Fin m → Fin n → ZMod p := fun i r ↦ (((eFin i).1.1 r).val : ZMod p)
  let y : Fin m → Fin n → ZMod p := fun i r ↦ (((eFin i).1.2.1 r).val : ZMod p)
  let z : Fin m → Fin n → ZMod p := fun i r ↦ (((eFin i).1.2.2 r).val : ZMod p) + 1
  refine ⟨m, x, y, z, fun i j k ↦ ⟨?_, ?_⟩, hω_card⟩
  · intro hsum0
    let ei := (eFin i).1; let ej := (eFin j).1; let ek := (eFin k).1
    have hei_F : ei ∈ F ω := (eFin i).2
    have hej_F : ej ∈ F ω := (eFin j).2
    have hek_F : ek ∈ F ω := (eFin k).2
    have hei_g : ei ∈ Egood ω := (Finset.mem_filter.mp hei_F).1
    have hej_g : ej ∈ Egood ω := (Finset.mem_filter.mp hej_F).1
    have hek_g : ek ∈ Egood ω := (Finset.mem_filter.mp hek_F).1
    have hei_E : ei ∈ E := (Finset.mem_filter.mp hei_g).1
    have hej_E : ej ∈ E := (Finset.mem_filter.mp hej_g).1
    have hek_E : ek ∈ E := (Finset.mem_filter.mp hek_g).1
    have hcoord_ge : ∀ r : Fin n, p - 1 ≤ (ei.1 r).val + (ej.2.1 r).val + (ek.2.2 r).val := by
      intro r
      have hcast0 : (((ei.1 r).val + (ej.2.1 r).val + (ek.2.2 r).val + 1 : ℕ) : ZMod p) = 0 := by
        push_cast; simpa [x, y, z, ei, ej, ek, add_assoc] using congrFun hsum0 r
      have hge := Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ _).mp hcast0)
      omega
    have htot : ∑ r : Fin n, ((ei.1 r).val + (ej.2.1 r).val + (ek.2.2 r).val) =
        ∑ _r : Fin n, (p - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        sum_val_of_mem_typeClass (mem_triple_product (Finset.mem_filter.mp hei_E).1).1,
        sum_val_of_mem_typeClass (mem_triple_product (Finset.mem_filter.mp hej_E).1).2.1,
        sum_val_of_mem_typeClass (mem_triple_product (Finset.mem_filter.mp hek_E).1).2.2]
      have h1 : ∑ a : Fin p, a.val * k₁ a = ∑ t : Fin p × Fin p × Fin p, t.1.val * N t := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← hk₁ a, Finset.mul_sum, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      have h2 : ∑ b : Fin p, b.val * k₂ b = ∑ t : Fin p × Fin p × Fin p, t.2.1.val * N t := by
        rw [Fintype.sum_prod_type]
        conv_rhs => arg 2; ext a; rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← hk₂ b, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      have h3 : ∑ c : Fin p, c.val * k₃ c = ∑ t : Fin p × Fin p × Fin p, t.2.2.val * N t := by
        rw [Fintype.sum_prod_type]
        conv_rhs => arg 2; ext a; rw [Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← hk₃ c, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      calc ∑ t : Fin p × Fin p × Fin p, (t.1.val * N t + t.2.1.val * N t + t.2.2.val * N t)
          = ∑ t : Fin p × Fin p × Fin p, (p - 1) * N t := by
            refine Finset.sum_congr rfl fun ⟨a, b, c⟩ _ ↦ ?_
            by_cases hsum_t : a.val + b.val + c.val = p - 1
            · rw [← add_mul, ← add_mul, hsum_t]
            · simp [hN_supp a b c hsum_t]
        _ = (p - 1) * ∑ t, N t := (Finset.mul_sum _ _ _).symm
        _ = ∑ _r : Fin n, (p - 1) := by
            rw [hN_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hcoord_eq : ∀ r : Fin n, (ei.1 r).val + (ej.2.1 r).val + (ek.2.2 r).val = p - 1 := by
      have hiff := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun _ : Fin n ↦ p - 1)
        (g := fun r : Fin n ↦ (ei.1 r).val + (ej.2.1 r).val + (ek.2.2 r).val)
        (fun r _ ↦ hcoord_ge r)).mp htot.symm
      exact fun r ↦ (hiff r (Finset.mem_univ r)).symm
    let estar := (ei.1, ej.2.1, ek.2.2)
    have hestar_E : estar ∈ E := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(mem_triple_product (Finset.mem_filter.mp hei_E).1).1,
        Finset.mem_product.mpr ⟨(mem_triple_product (Finset.mem_filter.mp hej_E).1).2.1,
          (mem_triple_product (Finset.mem_filter.mp hek_E).1).2.2⟩⟩, hcoord_eq⟩
    obtain ⟨bi, hbi, hxi, _⟩ := (Finset.mem_filter.mp hei_g).2
    obtain ⟨bj, hbj, _, hyj⟩ := (Finset.mem_filter.mp hej_g).2
    obtain ⟨bk, hbk, hxk, hyk⟩ := (Finset.mem_filter.mp hek_g).2
    have hmod : ((bi + bj : ℕ) : ZMod M) = ((bk + bk : ℕ) : ZMod M) := by
      push_cast
      calc (bi : ZMod M) + (bj : ZMod M)
          = hX ω ei.1 + hY ω ej.2.1 := by rw [hxi, hyj]
        _ = hZ ω ek.2.2 := hhash_add ω estar hestar_E
        _ = hX ω ek.1 + hY ω ek.2.1 := (hhash_add ω ek hek_E).symm
        _ = (bk : ZMod M) + (bk : ZMod M) := by rw [hxk, hyk]
    have hbi_le := (Finset.mem_Icc.mp (hB_sub hbi)).2
    have hbj_le := (Finset.mem_Icc.mp (hB_sub hbj)).2
    have hbk_le := (Finset.mem_Icc.mp (hB_sub hbk)).2
    have hnat_ap : bi + bj = bk + bk := by
      have hv := congrArg ZMod.val hmod
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    have hbi_eq_bk : bi = bk := hB_ap hbi hbk hbj hnat_ap
    have hbj_eq_bi : bj = bi := by omega
    have hestar_g : estar ∈ Egood ω :=
      Finset.mem_filter.mpr ⟨hestar_E, bi, hbi, hxi, by rw [← hbj_eq_bi]; exact hyj⟩
    have hestar_eq_ei : estar = ei :=
      (Finset.mem_filter.mp hei_F).2 estar hestar_g (Or.inl rfl)
    have hej_eq_ei : ei = ej := (Finset.mem_filter.mp hej_F).2 ei hei_g
      (Or.inr (Or.inl (congrArg (fun e ↦ e.2.1) hestar_eq_ei)))
    have hek_eq_ei : ei = ek := (Finset.mem_filter.mp hek_F).2 ei hei_g
      (Or.inr (Or.inr (congrArg (fun e ↦ e.2.2) hestar_eq_ei)))
    have hij := eFin.injective (Subtype.ext hej_eq_ei)
    exact ⟨hij, hij.symm.trans (eFin.injective (Subtype.ext hek_eq_ei))⟩
  · rintro ⟨rfl, rfl⟩
    funext r
    have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp (eFin i).2).1).1).2 r
    have hadd : ((eFin i).1.1 r).val + ((eFin i).1.2.1 r).val + ((eFin i).1.2.2 r).val + 1 = p := by
      omega
    simp only [Pi.add_apply, Pi.zero_apply, x, y, z]
    calc (((eFin i).1.1 r).val : ZMod p) + (((eFin i).1.2.1 r).val : ZMod p) +
          ((((eFin i).1.2.2 r).val : ZMod p) + 1)
        = ((((eFin i).1.1 r).val + ((eFin i).1.2.1 r).val + ((eFin i).1.2.2 r).val + 1 : ℕ) :
            ZMod p) := by push_cast; ring
      _ = (p : ZMod p) := by rw [hadd]
      _ = 0 := ZMod.natCast_self p

/-! ### Asymptotic Kleinberg--Sawin--Speyer lower bound -/

private lemma abs_double_sum_sub_le {p : ℕ} {f g : Fin p → Fin p → ℝ} {B : ℝ}
    (h : ∀ a b, |f a b - g a b| ≤ B) :
    |∑ a : Fin p, ∑ b : Fin p, f a b - ∑ a : Fin p, ∑ b : Fin p, g a b| ≤
      (p : ℝ) ^ 2 * B := by
  simp only [← Finset.sum_sub_distrib]
  calc |∑ a : Fin p, ∑ b : Fin p, (f a b - g a b)|
      ≤ ∑ a : Fin p, |∑ b : Fin p, (f a b - g a b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin p, ∑ b : Fin p, |f a b - g a b| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin p, ∑ _b : Fin p, B :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ h a b
    _ = (p : ℝ) ^ 2 * B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma exists_integer_rounding_of_tripleDist {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n)
    {μ : Fin p → ℝ} {π : Fin p × Fin p × Fin p → ℝ}
    (hπ_nonneg : ∀ t, 0 ≤ π t)
    (hπ_supp : ∀ a b c : Fin p, a.val + b.val + c.val ≠ p - 1 → π (a, b, c) = 0)
    (hπ_sum : ∑ t, π t = 1)
    (hπ_m1 : ∀ j, ∑ b, ∑ c, π (j, b, c) = μ j)
    (hπ_m2 : ∀ j, ∑ a, ∑ c, π (a, j, c) = μ j)
    (hπ_m3 : ∀ j, ∑ a, ∑ b, π (a, b, j) = μ j) :
    ∃ N : Fin p × Fin p × Fin p → ℕ,
      (∀ a b c : Fin p, a.val + b.val + c.val ≠ p - 1 → N (a, b, c) = 0) ∧
      ∑ t, N t = n ∧
      (∀ j, |((∑ b, ∑ c, N (j, b, c) : ℕ) : ℝ) - (n : ℝ) * μ j| ≤ ((p ^ 5 : ℕ) : ℝ)) ∧
      (∀ j, |((∑ a, ∑ c, N (a, j, c) : ℕ) : ℝ) - (n : ℝ) * μ j| ≤ ((p ^ 5 : ℕ) : ℝ)) ∧
      (∀ j, |((∑ a, ∑ b, N (a, b, j) : ℕ) : ℝ) - (n : ℝ) * μ j| ≤ ((p ^ 5 : ℕ) : ℝ)) := by
  have hp_pos : 0 < p := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let t₀ : Fin p × Fin p × Fin p := (⟨p - 1, by omega⟩, ⟨0, hp_pos⟩, ⟨0, hp_pos⟩)
  let Nbase : Fin p × Fin p × Fin p → ℕ := fun t ↦ ⌊(n : ℝ) * π t⌋₊
  have hNbase_le : ∑ t, Nbase t ≤ n := by
    have hR : (∑ t, (Nbase t : ℝ)) ≤ (n : ℝ) := by
      calc ∑ t, (Nbase t : ℝ)
          ≤ ∑ t, (n : ℝ) * π t := Finset.sum_le_sum fun t _ ↦
            Nat.floor_le (mul_nonneg hnR_pos.le (hπ_nonneg t))
        _ = (n : ℝ) := by rw [← Finset.mul_sum, hπ_sum, mul_one]
    exact_mod_cast hR
  let deficit : ℕ := n - ∑ t, Nbase t
  have hdef_le : (deficit : ℝ) ≤ (p ^ 3 : ℝ) := by
    have hsum_gt : (n : ℝ) - (p ^ 3 : ℝ) ≤ ∑ t, (Nbase t : ℝ) := by
      have h1 : ∑ t : Fin p × Fin p × Fin p, ((n : ℝ) * π t - 1) ≤ ∑ t, (Nbase t : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ (Nat.sub_one_lt_floor _).le
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hπ_sum, mul_one, Finset.sum_const,
        Finset.card_univ] at h1
      simpa [pow_three] using h1
    have hdefR : (deficit : ℝ) = (n : ℝ) - ∑ t, (Nbase t : ℝ) := by
      dsimp [deficit]; rw [Nat.cast_sub hNbase_le, Nat.cast_sum]
    linarith
  let N : Fin p × Fin p × Fin p → ℕ := fun t ↦ Nbase t + if t = t₀ then deficit else 0
  have hN_supp : ∀ a b c : Fin p, a.val + b.val + c.val ≠ p - 1 → N (a, b, c) = 0 := by
    intro a b c hne
    have ht_ne : (a, b, c) ≠ t₀ := fun heq ↦ by
      have h1 := congrArg (fun t : Fin p × Fin p × Fin p ↦ t.1.val + t.2.1.val + t.2.2.val) heq
      dsimp [t₀] at h1; omega
    simp [N, Nbase, hπ_supp a b c hne, ht_ne]
  have hN_sum : ∑ t, N t = n := by
    simp only [N, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, deficit]
    omega
  have hN_diff : ∀ t, |(N t : ℝ) - (n : ℝ) * π t| ≤ (p ^ 3 : ℝ) := by
    intro t
    have hlo : (n : ℝ) * π t - 1 ≤ (Nbase t : ℝ) := (Nat.sub_one_lt_floor _).le
    have hhi : (Nbase t : ℝ) ≤ (n : ℝ) * π t := Nat.floor_le (mul_nonneg hnR_pos.le (hπ_nonneg t))
    have hp3_ge1 : (1 : ℝ) ≤ (p ^ 3 : ℝ) := by
      have : (1 : ℕ) ≤ p ^ 3 := Nat.one_le_pow 3 p hp_pos; exact_mod_cast this
    by_cases ht : t = t₀
    · subst ht
      simp only [N, ↓reduceIte, Nat.cast_add]
      rw [abs_le]; constructor <;> linarith
    · simp only [N, ht, ↓reduceIte, add_zero]
      rw [abs_le]; constructor <;> linarith
  refine ⟨N, hN_supp, hN_sum, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [← hπ_m1 j]; simp only [Nat.cast_sum, Finset.mul_sum]
    simpa [Nat.cast_pow, pow_succ, mul_assoc] using
      abs_double_sum_sub_le (f := fun b c ↦ (N (j, b, c) : ℝ))
        (g := fun b c ↦ (n : ℝ) * π (j, b, c)) (fun b c ↦ hN_diff (j, b, c))
  · rw [← hπ_m2 j]; simp only [Nat.cast_sum, Finset.mul_sum]
    simpa [Nat.cast_pow, pow_succ, mul_assoc] using
      abs_double_sum_sub_le (f := fun a c ↦ (N (a, j, c) : ℝ))
        (g := fun a c ↦ (n : ℝ) * π (a, j, c)) (fun a c ↦ hN_diff (a, j, c))
  · rw [← hπ_m3 j]; simp only [Nat.cast_sum, Finset.mul_sum]
    simpa [Nat.cast_pow, pow_succ, mul_assoc] using
      abs_double_sum_sub_le (f := fun a b ↦ (N (a, b, j) : ℝ))
        (g := fun a b ↦ (n : ℝ) * π (a, b, j)) (fun a b ↦ hN_diff (a, b, j))

private lemma exists_asymptotic_prefactor_le {p : ℕ} (hp : 2 ≤ p)
    {c₀ C₁ C_B δ : ℝ} (hc₀ : 0 < c₀) (hC₁ : 1 ≤ C₁) (hCB : 0 < C_B) (hδ : 0 < δ) :
    ∃ N_pref : ℕ, ∀ n : ℕ, N_pref ≤ n →
      Real.exp (-(δ / 3) * (n : ℝ)) ≤
        c₀ / (6 * ((n + 1 : ℕ) : ℝ) ^ p) *
          Real.exp (-C_B * Real.sqrt (Real.log (C₁ * (p : ℝ) ^ (3 * n)))) := by
  have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℝ := δ / (18 * (p : ℝ))
  have hα_pos : 0 < α := by positivity
  let A_log : ℝ := Real.log (6 / c₀)
  let A_poly : ℝ := δ / 18 - (p : ℝ) * Real.log α
  let B_sq : ℝ := C_B ^ 2 * Real.log C₁
  let B_lin : ℝ := 3 * C_B ^ 2 * Real.log (p : ℝ)
  let N₂ : ℕ := ⌈9 * max A_log 0 / δ⌉₊ + 1
  let N₃ : ℕ := ⌈18 * max A_poly 0 / δ⌉₊ + 1
  let N₄ : ℕ := ⌈(9 / δ) ^ 2 * (max B_sq 0 + max B_lin 0)⌉₊ + 1
  refine ⟨max N₂ (max N₃ N₄), fun n hn ↦ ?_⟩
  have hn2 : N₂ ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : N₄ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : 1 ≤ n := by omega
  have hlog_C1p : Real.log (C₁ * (p : ℝ) ^ (3 * n)) =
      Real.log C₁ + 3 * (n : ℝ) * Real.log (p : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have hpart1 : A_log ≤ (δ / 9) * (n : ℝ) := by
    have hceil : 9 * max A_log 0 / δ < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil _)
      (by exact_mod_cast (by omega : ⌈9 * max A_log 0 / δ⌉₊ < n))
    rw [div_lt_iff₀ hδ] at hceil
    linarith [le_max_left A_log 0]
  have hpart2 : (p : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ≤ (δ / 9) * (n : ℝ) := by
    have hnp1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog_lin : Real.log ((n + 1 : ℕ) : ℝ) ≤ α * ((n + 1 : ℕ) : ℝ) - Real.log α := by
      have h1 := Real.log_le_sub_one_of_pos (mul_pos hα_pos hnp1_pos)
      rw [Real.log_mul hα_pos.ne' hnp1_pos.ne'] at h1; linarith
    have hpa : (p : ℝ) * α = δ / 18 := by dsimp [α]; field_simp [hpR_pos.ne']
    have h1 := mul_le_mul_of_nonneg_left hlog_lin hpR_pos.le
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring] at h1
    have hceil : 18 * max A_poly 0 / δ < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil _)
      (by exact_mod_cast (by omega : ⌈18 * max A_poly 0 / δ⌉₊ < n))
    rw [div_lt_iff₀ hδ] at hceil
    have hle_poly : A_poly ≤ max A_poly 0 := le_max_left _ _
    have hmul_p : (p : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ≤ (δ / 18) * (n : ℝ) + A_poly := by
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      have : (p : ℝ) * (α * ((n : ℝ) + 1) - Real.log α) = (δ / 18) * (n : ℝ) + A_poly := by
        dsimp [A_poly]
        linear_combination ((n : ℝ) + 1) * hpa
      linarith
    linarith
  have hpart3 : C_B * Real.sqrt (Real.log (C₁ * (p : ℝ) ^ (3 * n))) ≤ (δ / 9) * (n : ℝ) := by
    rw [hlog_C1p]
    have hceil : (9 / δ) ^ 2 * (max B_sq 0 + max B_lin 0) < (n : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast
        (by omega : ⌈(9 / δ) ^ 2 * (max B_sq 0 + max B_lin 0)⌉₊ < n))
    have hstep : max B_sq 0 + max B_lin 0 < (δ / 9) ^ 2 * (n : ℝ) := by
      have hinv : (9 / δ) ^ 2 * ((δ / 9) ^ 2) = 1 := by field_simp [hδ.ne']
      have hmul := mul_lt_mul_of_pos_left hceil (show (0 : ℝ) < (δ / 9) ^ 2 by positivity)
      linarith [show (δ / 9) ^ 2 * ((9 / δ) ^ 2 * (max B_sq 0 + max B_lin 0)) =
        max B_sq 0 + max B_lin 0 by linear_combination (max B_sq 0 + max B_lin 0) * hinv]
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hB1 := le_max_left B_sq 0
    have hB2 := le_max_left B_lin 0
    have hB1_nn := le_max_right B_sq 0
    have hB2_nn := le_max_right B_lin 0
    have hquad : max B_sq 0 + max B_lin 0 * (n : ℝ) ≤ ((δ / 9) * (n : ℝ)) ^ 2 := by
      have h1 : (max B_sq 0 + max B_lin 0) * (n : ℝ) ≤ (δ / 9) ^ 2 * (n : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hstep.le (by positivity)
      have h2 : max B_sq 0 ≤ max B_sq 0 * (n : ℝ) := le_mul_of_one_le_right hB1_nn hn1R
      nlinarith
    have hsq_le : C_B ^ 2 * (Real.log C₁ + 3 * (n : ℝ) * Real.log (p : ℝ)) ≤
        ((δ / 9) * (n : ℝ)) ^ 2 := by
      have hlin_eq : C_B ^ 2 * (Real.log C₁ + 3 * (n : ℝ) * Real.log (p : ℝ)) =
          B_sq + B_lin * (n : ℝ) := by dsimp [B_sq, B_lin]; ring
      rw [hlin_eq]
      have hBn : B_lin * (n : ℝ) ≤ max B_lin 0 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hB2 (by positivity)
      linarith
    rw [← Real.sqrt_sq (show 0 ≤ (δ / 9) * (n : ℝ) by positivity),
      ← Real.sqrt_sq hCB.le, ← Real.sqrt_mul (sq_nonneg C_B)]
    exact Real.sqrt_le_sqrt hsq_le
  have hexp_le := Real.exp_le_exp.mpr (show A_log + (p : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) +
      C_B * Real.sqrt (Real.log (C₁ * (p : ℝ) ^ (3 * n))) ≤ (δ / 3) * (n : ℝ) by linarith)
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), ← Real.log_pow,
    Real.exp_log (by positivity)] at hexp_le
  rw [show -(δ / 3) * (n : ℝ) = -((δ / 3) * (n : ℝ)) by ring, Real.exp_neg,
    show -C_B * Real.sqrt (Real.log (C₁ * (p : ℝ) ^ (3 * n))) =
      -(C_B * Real.sqrt (Real.log (C₁ * (p : ℝ) ^ (3 * n)))) by ring, Real.exp_neg]
  have hrew : c₀ / (6 * ((n + 1 : ℕ) : ℝ) ^ p) *
      (Real.exp (C_B * Real.sqrt (Real.log (C₁ * (p : ℝ) ^ (3 * n)))))⁻¹ =
      ((6 / c₀) * (((n + 1 : ℕ) : ℝ) ^ p) *
        Real.exp (C_B * Real.sqrt (Real.log (C₁ * (p : ℝ) ^ (3 * n)))))⁻¹ := by
    field_simp [hc₀.ne']
  rw [hrew]
  exact inv_anti₀ (by positivity) hexp_le

/-- Kleinberg--Sawin--Speyer lower bound from triple probability distributions: for any prime `p`,
probability distribution `π` on `T_{p - 1}` whose three marginals all equal `μ`, and `δ > 0`, for
all sufficiently large `n` there exists a tricolored sum-free family in `(ZMod p)^n` of size at
least `exp ((H(μ) - δ) * n)`. -/
theorem exists_tricolored_sumFree_of_tripleDist {p : ℕ} [Fact p.Prime]
    {μ : Fin p → ℝ} {π : Fin p × Fin p × Fin p → ℝ}
    (hπ_nonneg : ∀ t, 0 ≤ π t)
    (hπ_supp : ∀ a b c : Fin p, a.val + b.val + c.val ≠ p - 1 → π (a, b, c) = 0)
    (hπ_sum : ∑ t, π t = 1)
    (hπ_m1 : ∀ j, ∑ b, ∑ c, π (j, b, c) = μ j)
    (hπ_m2 : ∀ j, ∑ a, ∑ c, π (a, j, c) = μ j)
    (hπ_m3 : ∀ j, ∑ a, ∑ b, π (a, b, j) = μ j)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      ∃ (m : ℕ) (x y z : Fin m → Fin n → ZMod p),
        (∀ i j k : Fin m, x i + y j + z k = 0 ↔ i = j ∧ j = k) ∧
        Real.exp ((shannonEntropy μ - δ) * (n : ℝ)) ≤ (m : ℝ) := by
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨η, hη_pos, hη_cont⟩ := Metric.continuous_iff.mp (continuous_shannonEntropy p) μ (δ / 3)
    (by positivity)
  obtain ⟨N_B, hBehrend⟩ := Additive.SharpExponent.eventually_behrend_sharp_subset_Icc (ε := 1)
    one_pos
  let N_B' : ℕ := max N_B 1
  let C_B : ℝ := Additive.SharpExponent.behrendExponent + 1
  have hCB_pos : 0 < C_B := by
    have := Additive.SharpExponent.behrendExponent_pos; dsimp [C_B]; linarith
  let K_M : ℕ := max (6 + p) (2 * N_B' + 2)
  have hKM_pos : 0 < K_M := by positivity
  let c₀ : ℝ := 1 / (2 * (K_M : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  let C₁ : ℝ := 2 * (K_M : ℝ)
  have hC₁_ge1 : (1 : ℝ) ≤ C₁ := by
    have : (1 : ℝ) ≤ (K_M : ℝ) := by exact_mod_cast hKM_pos
    dsimp [C₁]; linarith
  obtain ⟨N_pref, hN_pref⟩ := exists_asymptotic_prefactor_le hp_ge2 hc₀_pos hC₁_ge1 hCB_pos hδ
  let N₁ : ℕ := ⌈((p ^ 5 : ℕ) : ℝ) / η⌉₊ + 1
  refine ⟨max N₁ N_pref, fun {n} hn_ge ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn_pref : N_pref ≤ n := le_trans (le_max_right _ _) hn_ge
  have hn_pos : 1 ≤ n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨N, hN_supp, hN_sum, hk₁_err, hk₂_err, hk₃_err⟩ :=
    exists_integer_rounding_of_tripleDist hp_ge2 hn_pos hπ_nonneg hπ_supp hπ_sum hπ_m1 hπ_m2 hπ_m3
  let k₁ : Fin p → ℕ := fun j ↦ ∑ b, ∑ c, N (j, b, c)
  let k₂ : Fin p → ℕ := fun j ↦ ∑ a, ∑ c, N (a, j, c)
  let k₃ : Fin p → ℕ := fun j ↦ ∑ a, ∑ b, N (a, b, j)
  have hk₁_sum : ∑ j, k₁ j = n := by
    rw [← hN_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [k₁]
    exact (Fintype.sum_prod_type (fun bc : Fin p × Fin p ↦ N (j, bc))).symm
  have hk₂_sum : ∑ j, k₂ j = n := by
    rw [← hN_sum, Fintype.sum_prod_type]
    conv_rhs => arg 2; ext a; rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have hk₃_sum : ∑ j, k₃ j = n := by
    rw [← hN_sum, Fintype.sum_prod_type]
    conv_rhs => arg 2; ext a; rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_comm]
  have hcard_one : ∀ {k : Fin p → ℕ}, ∑ j, k j = n →
      (∀ j, |(k j : ℝ) - (n : ℝ) * μ j| ≤ ((p ^ 5 : ℕ) : ℝ)) →
      Real.exp ((shannonEntropy μ - δ / 3) * (n : ℝ)) / (((n + 1 : ℕ) : ℝ) ^ p) ≤
        ((typeClass (n := n) k).card : ℝ) := by
    intro k hk hk_err
    have hdist : dist (fun j ↦ (k j : ℝ) / (n : ℝ)) μ < η := by
      rw [dist_pi_lt_iff hη_pos]
      intro j
      rw [Real.dist_eq, show (k j : ℝ) / (n : ℝ) - μ j = ((k j : ℝ) - (n : ℝ) * μ j) / (n : ℝ)
        by field_simp [hnR_pos.ne'], abs_div, abs_of_pos hnR_pos, div_lt_iff₀ hnR_pos]
      have hceil : ((p ^ 5 : ℕ) : ℝ) / η < (n : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : ⌈((p ^ 5 : ℕ) : ℝ) / η⌉₊ < n))
      rw [div_lt_iff₀ hη_pos, mul_comm] at hceil
      exact lt_of_le_of_lt (hk_err j) hceil
    have hH : shannonEntropy μ - δ / 3 ≤ shannonEntropy (fun j ↦ (k j : ℝ) / (n : ℝ)) := by
      have habs := hη_cont _ hdist; rw [Real.dist_eq, abs_lt] at habs; linarith
    calc Real.exp ((shannonEntropy μ - δ / 3) * (n : ℝ)) / (((n + 1 : ℕ) : ℝ) ^ p)
        ≤ Real.exp ((n : ℝ) * shannonEntropy (fun j ↦ (k j : ℝ) / (n : ℝ))) /
            (((n + 1 : ℕ) : ℝ) ^ p) :=
          div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
      _ ≤ ((typeClass (n := n) k).card : ℝ) :=
          card_typeClass_ge_exp_shannonEntropy (by omega) hn_pos hk
  have hmin_card :
      Real.exp ((shannonEntropy μ - δ / 3) * (n : ℝ)) / (((n + 1 : ℕ) : ℝ) ^ p) ≤
        ((min (typeClass (n := n) k₁).card
          (min (typeClass (n := n) k₂).card (typeClass (n := n) k₃).card) : ℕ) : ℝ) := by
    rw [Nat.cast_min, Nat.cast_min]
    exact le_min (hcard_one hk₁_sum hk₁_err)
      (le_min (hcard_one hk₂_sum hk₂_err) (hcard_one hk₃_sum hk₃_err))
  obtain ⟨hE_ne, D_X, D_Y, D_Z, hDX_pos, _, _, hDX_eq, hDY_eq, hDZ_eq, _, _, _, hE_min⟩ :=
    card_tripleHypergraph_eq_mul_deg hN_supp hN_sum
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  let E : Finset ((Fin n → Fin p) × (Fin n → Fin p) × (Fin n → Fin p)) :=
    (typeClass (n := n) k₁ ×ˢ typeClass (n := n) k₂ ×ˢ typeClass (n := n) k₃).filter
      fun e ↦ ∀ r : Fin n, (e.1 r).val + (e.2.1 r).val + (e.2.2 r).val = p - 1
  let D : ℕ := max D_X (max D_Y D_Z)
  have hD_pos : 1 ≤ D := le_trans hDX_pos (le_max_left _ _)
  have hD_le_pow : D ≤ p ^ (3 * n) := by
    obtain ⟨e, he⟩ := hE_ne
    have hmem := mem_triple_product (Finset.mem_filter.mp he).1
    have hmin_pos : 1 ≤ min (typeClass (n := n) k₁).card
        (min (typeClass (n := n) k₂).card (typeClass (n := n) k₃).card) :=
      le_min (Finset.card_pos.mpr ⟨e.1, hmem.1⟩)
        (le_min (Finset.card_pos.mpr ⟨e.2.1, hmem.2.1⟩)
          (Finset.card_pos.mpr ⟨e.2.2, hmem.2.2⟩))
    calc D ≤ D * min (typeClass (n := n) k₁).card
            (min (typeClass (n := n) k₂).card (typeClass (n := n) k₃).card) :=
          Nat.le_mul_of_pos_right D hmin_pos
      _ = E.card := hE_min
      _ ≤ (Finset.univ :
            Finset ((Fin n → Fin p) × (Fin n → Fin p) × (Fin n → Fin p))).card :=
          Finset.card_le_univ _
      _ = p ^ (3 * n) := by simp [← pow_add]; congr 1; omega
  let L : ℕ := max (6 * D + p) (2 * N_B' + 2)
  have hL_ge : 2 * N_B' + 2 ≤ L := le_max_right _ _
  have hL_left : 6 * D + p ≤ L := le_max_left _ _
  obtain ⟨M, hM_prime, hL_lt_M, hM_le_2L⟩ := Nat.exists_prime_lt_and_le_two_mul L (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_prime.pos
  have hMp : p < M := by omega
  have hMD : 6 * D < M := by omega
  let N' : ℕ := (M - 1) / 2
  have hNB'_ge : N_B ≤ N_B' := le_max_left _ _
  have hNB'_pos : 1 ≤ N_B' := le_max_right _ _
  have hN'_ge_NB : N_B ≤ N' := by omega
  have hN'_pos : 1 ≤ N' := by omega
  have hN'_ge_M3 : (M : ℝ) / 3 ≤ (N' : ℝ) := by
    have : (M : ℝ) ≤ 3 * (N' : ℝ) := by exact_mod_cast (by omega : M ≤ 3 * N')
    linarith
  obtain ⟨B, hB_sub, hB_ap, hB_card⟩ := hBehrend N' hN'_ge_NB
  have hL_le : L ≤ D * K_M := max_le
    (le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left p hD_pos) _)
      (by
        rw [show 6 * D + D * p = D * (6 + p) by ring]
        exact Nat.mul_le_mul_left D (le_max_left _ _)))
    (le_trans (Nat.le_mul_of_pos_left _ hD_pos) (Nat.mul_le_mul_left D (le_max_right _ _)))
  have hM_le_DKM : M ≤ 2 * (D * K_M) := le_trans hM_le_2L (Nat.mul_le_mul_left 2 hL_le)
  have hDM_ge : c₀ ≤ (D : ℝ) / (M : ℝ) := by
    have hR : (M : ℝ) ≤ (D : ℝ) * (2 * (K_M : ℝ)) := by
      exact_mod_cast (by linarith : M ≤ D * (2 * K_M))
    rw [show c₀ = 1 / (2 * (K_M : ℝ)) from rfl, div_le_div_iff₀ (by positivity) hM_pos]
    linarith
  have hM_le_C1 : (M : ℝ) ≤ C₁ * (p : ℝ) ^ (3 * n) := by
    have hnat : M ≤ 2 * K_M * p ^ (3 * n) :=
      le_trans (by linarith : M ≤ 2 * K_M * D) (Nat.mul_le_mul_left _ hD_le_pow)
    simpa [C₁, Nat.cast_mul, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hB_ge : (M : ℝ) / 3 * Real.exp (-C_B * Real.sqrt (Real.log (C₁ * (p : ℝ) ^ (3 * n)))) ≤
      (B.card : ℝ) := by
    have hsqrt_le := Real.sqrt_le_sqrt (Real.log_le_log (Nat.cast_pos.mpr hN'_pos)
      (le_trans (by exact_mod_cast (by omega : N' ≤ M)) hM_le_C1))
    calc (M : ℝ) / 3 * Real.exp (-C_B * Real.sqrt (Real.log (C₁ * (p : ℝ) ^ (3 * n))))
        ≤ (N' : ℝ) * Real.exp (-C_B * Real.sqrt (Real.log (N' : ℝ))) :=
          mul_le_mul hN'_ge_M3 (Real.exp_le_exp.mpr (by nlinarith))
            (Real.exp_pos _).le (Nat.cast_nonneg _)
      _ ≤ (B.card : ℝ) := hB_card
  obtain ⟨m, x, y, z, htsf, hm_ge⟩ := exists_tricolored_sumFree_of_counts hn_pos hN_supp hN_sum
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hM_prime hMp hMD hB_sub hB_ap
    (fun x hx ↦ by rw [hDX_eq x hx]; exact le_max_left _ _)
    (fun y hy ↦ by rw [hDY_eq y hy]; exact le_trans (le_max_left _ _) (le_max_right _ _))
    (fun z hz ↦ by rw [hDZ_eq z hz]; exact le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨m, x, y, z, htsf, ?_⟩
  have hpref := hN_pref n hn_pref
  have hE_cast : (E.card : ℝ) = (D : ℝ) *
      ((min (typeClass (n := n) k₁).card
        (min (typeClass (n := n) k₂).card (typeClass (n := n) k₃).card) : ℕ) : ℝ) := by
    exact_mod_cast hE_min.symm
  calc Real.exp ((shannonEntropy μ - δ) * (n : ℝ))
      ≤ Real.exp (-(δ / 3) * (n : ℝ) + (shannonEntropy μ - δ / 3) * (n : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
    _ = Real.exp (-(δ / 3) * (n : ℝ)) * Real.exp ((shannonEntropy μ - δ / 3) * (n : ℝ)) :=
        Real.exp_add _ _
    _ ≤ (c₀ / (6 * ((n + 1 : ℕ) : ℝ) ^ p) *
          Real.exp (-C_B * Real.sqrt (Real.log (C₁ * (p : ℝ) ^ (3 * n))))) *
          Real.exp ((shannonEntropy μ - δ / 3) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
    _ = (c₀ / 6 * Real.exp (-C_B * Real.sqrt (Real.log (C₁ * (p : ℝ) ^ (3 * n))))) *
          (Real.exp ((shannonEntropy μ - δ / 3) * (n : ℝ)) / (((n + 1 : ℕ) : ℝ) ^ p)) := by ring
    _ ≤ ((D : ℝ) / (M : ℝ) / 6 *
          Real.exp (-C_B * Real.sqrt (Real.log (C₁ * (p : ℝ) ^ (3 * n))))) *
          ((min (typeClass (n := n) k₁).card
            (min (typeClass (n := n) k₂).card (typeClass (n := n) k₃).card) : ℕ) : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hDM_ge (by norm_num))
          (Real.exp_pos _).le) hmin_card
          (div_nonneg (Real.exp_pos _).le (pow_nonneg (Nat.cast_nonneg _) _))
          (mul_nonneg (div_nonneg (div_nonneg (Nat.cast_nonneg _) hM_pos.le) (by norm_num))
            (Real.exp_pos _).le)
    _ = (D : ℝ) * ((min (typeClass (n := n) k₁).card
          (min (typeClass (n := n) k₂).card (typeClass (n := n) k₃).card) : ℕ) : ℝ) *
          ((M : ℝ) / 3 * Real.exp (-C_B * Real.sqrt (Real.log (C₁ * (p : ℝ) ^ (3 * n))))) /
          (2 * (M : ℝ) ^ 2) := by
        have hDM_eq : (D : ℝ) / (M : ℝ) = (D : ℝ) * (M : ℝ) / (M : ℝ) ^ 2 := by
          rw [sq, mul_div_mul_right _ _ hM_pos.ne']
        rw [hDM_eq]; ring
    _ ≤ (E.card : ℝ) * (B.card : ℝ) / (2 * (M : ℝ) ^ 2) := by
        rw [hE_cast]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hB_ge (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          (mul_nonneg (by norm_num) (sq_nonneg _))
    _ ≤ (m : ℝ) := hm_ge

end PaperLib.Combinatorics.Additive.TricoloredSumFree
