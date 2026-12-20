/-
# Article F — kinetic lifts of polytope fields: algebraic steps

Formalised statements (labels of `dernier-tour/F/main.tex`):

* `theta_identity` — `thm:upper`, Step 1: with `r + s = 1` and `a = 1 + B s`,
  `a r^K + (K − B) s r^K + ∑_{j=2}^{K+1} C(K+1,j) s^j r^{K+1−j} = 1`. Faithful (any commutative ring).
* `nullity_drop` — `thm:upper`, Step 2: if `L ⊆ C`, `i ∈ L ∩ S` and `G_i ∈ span{G_j : j ∈ L∖{i}}`
  (which holds for a circuit `L`), then `ν(C ∖ S) ≤ ν(C) − 1` and `ν(C) ≥ 1`, with `ν(C) = |C| − rank G_C`.
  Faithful, stated for an arbitrary family of vectors `G : ι → E` in a vector space over a field (the rows of the
  matrix `G` in the paper). `nullity_mono` is "removing elements never increases the nullity".
* `trap_geom`, `trap_sum` — the two identities used in `prop:trap`(1):
  `x ∑_{j<N} X^j = 1 − X^N` and `x² ∑_{j<N} (j+1) X^j = 1 − X^N (1 + N x)`, `X = 1 − x`. Faithful.
* `trap_identity_one`, `trap_identity_two` — `prop:trap`(1), upper bound: with `κ = N/(N+1)`, `δ = 1/N` and the
  polynomials `A, B, C` of the paper, `(δ + x) A + x² X B = 1` and `A + x (C + X B) = N` (identically in `x`).
  These are the two identities that the proof says "it suffices to check"; the kinetic form of the six terms is
  by inspection and is not formalised.
* `trap_aux_one`, `trap_aux_two` — `prop:trap`(3): on compatible data the right-hand sides of the one- and
  two-auxiliary-species systems equal `1 − N z`. Faithful (algebraic identities only; the dynamics is not
  formalised).
* `trap_no_degree_two_core` — `prop:trap`(4), last step: no `B = b₀ + b_x x + b_X X + b_z z + b_w w + ∑ c_r p_r`
  with nonnegative coefficients and positive `p_r` satisfies `B = N x/(δ + x)` on the facet `w = 0`
  (`z = δ + x`, `0 ≤ x ≤ 1`). Special case: this is the final contradiction of the proof; the reduction of an
  arbitrary degree-2 lift to this form (via (K), (C), (E)) is not formalised.
-/
import Mathlib

open Finset

set_option linter.unusedSectionVars false

namespace KineticRepresentations

/-! ## `thm:upper`, Step 1 -/

theorem theta_identity {R : Type*} [CommRing R] (K : ℕ) (r s a B : R)
    (hrs : r + s = 1) (ha : a = 1 + B * s) :
    a * r ^ K + ((K : R) - B) * s * r ^ K
      + ∑ j ∈ Icc 2 (K + 1), ((K + 1).choose j : R) * s ^ j * r ^ (K + 1 - j) = 1 := by
  set f : ℕ → R := fun j => ((K + 1).choose j : R) * s ^ j * r ^ (K + 1 - j) with hf
  have hbin : ∑ j ∈ range (K + 2), f j = 1 := by
    have h := add_pow s r (K + 1)
    rw [add_comm s r, hrs, one_pow] at h
    rw [h]
    refine sum_congr rfl fun j _ => ?_
    simp only [hf]; ring
  have hsplit : ∑ j ∈ range (K + 2), f j = f 0 + f 1 + ∑ j ∈ Icc 2 (K + 1), f j := by
    rw [range_eq_Ico, ← sum_Ico_consecutive f (Nat.zero_le 2) (by omega : 2 ≤ K + 2)]
    have : Icc 2 (K + 1) = Ico 2 (K + 2) := by ext; simp; omega
    rw [this]
    simp [sum_range_succ]
  have h0 : f 0 = r ^ (K + 1) := by simp [hf]
  have h1 : f 1 = ((K : R) + 1) * s * r ^ K := by simp [hf]
  rw [hsplit, h0, h1] at hbin
  rw [ha]
  linear_combination hbin + (-r ^ K) * hrs

/-! ## `thm:upper`, Step 2: nullity -/

section Nullity

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]
variable {ι : Type*} [DecidableEq ι] [DecidableEq E] (G : ι → E)

/-- `rank G_C`. -/
noncomputable def rk (C : Finset ι) : ℕ := Module.finrank K (Submodule.span K ((C.image G : Finset E) : Set E))

/-- `ν(C) = |C| − rank G_C`. -/
noncomputable def nu (C : Finset ι) : ℕ := C.card - rk (K := K) G C

lemma rk_le_card (C : Finset ι) : rk (K := K) G C ≤ C.card :=
  (finrank_span_finset_le_card _).trans card_image_le

lemma rk_mono {C D : Finset ι} (h : C ⊆ D) : rk (K := K) G C ≤ rk (K := K) G D :=
  Submodule.finrank_mono (Submodule.span_mono (Finset.coe_subset.mpr (image_subset_image h)))

/-- `rank G_D ≤ rank G_{D'} + |D ∖ D'|`. -/
lemma rk_le_rk_add (D' D : Finset ι) (_h : D' ⊆ D) :
    rk (K := K) G D ≤ rk (K := K) G D' + (D \ D').card := by
  have hsub : Submodule.span K ((D.image G : Finset E) : Set E) ≤
      Submodule.span K ((D'.image G : Finset E) : Set E) ⊔
        Submodule.span K (((D \ D').image G : Finset E) : Set E) := by
    rw [← Submodule.span_union]
    apply Submodule.span_mono
    intro e he
    simp only [coe_image, Set.mem_image, mem_coe, Set.mem_union, mem_sdiff] at he ⊢
    obtain ⟨j, hj, rfl⟩ := he
    by_cases hj' : j ∈ D'
    · exact Or.inl ⟨j, hj', rfl⟩
    · exact Or.inr ⟨j, ⟨hj, hj'⟩, rfl⟩
  calc rk (K := K) G D ≤ Module.finrank K (Submodule.span K ((D'.image G : Finset E) : Set E) ⊔
        Submodule.span K (((D \ D').image G : Finset E) : Set E) : Submodule K E) :=
        Submodule.finrank_mono hsub
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ rk (K := K) G D' + (D \ D').card := Nat.add_le_add_left (rk_le_card G _) _

/-- Removing elements never increases the nullity. -/
theorem nullity_mono {D' D : Finset ι} (h : D' ⊆ D) : nu (K := K) G D' ≤ nu (K := K) G D := by
  have h1 := rk_le_rk_add (K := K) G D' D h
  have h2 := rk_le_card (K := K) G D'
  have h3 := card_sdiff_add_card_inter D D'
  have h4 : D ∩ D' = D' := inter_eq_right.mpr h
  rw [h4] at h3
  unfold nu
  omega

/-- `thm:upper`, Step 2: removing a set `S` that meets a dependent set `L ⊆ C` at an element `i`
whose vector lies in the span of `L ∖ {i}` lowers the nullity by at least one. -/
theorem nullity_drop {C L S : Finset ι} {i : ι} (hLC : L ⊆ C) (hiL : i ∈ L) (hiS : i ∈ S)
    (hdep : G i ∈ Submodule.span K (((L.erase i).image G : Finset E) : Set E)) :
    1 ≤ nu (K := K) G C ∧ nu (K := K) G (C \ S) ≤ nu (K := K) G C - 1 := by
  have hiC : i ∈ C := hLC hiL
  -- the rank does not change when `i` is removed
  have hspan : Submodule.span K (((C.erase i).image G : Finset E) : Set E) =
      Submodule.span K ((C.image G : Finset E) : Set E) := by
    apply le_antisymm
    · exact Submodule.span_mono (Finset.coe_subset.mpr (image_subset_image (erase_subset i C)))
    · rw [Submodule.span_le]
      intro e he
      simp only [coe_image, Set.mem_image, mem_coe] at he
      obtain ⟨j, hj, rfl⟩ := he
      by_cases hji : j = i
      · subst hji
        exact Submodule.span_mono (Finset.coe_subset.mpr (image_subset_image (erase_subset_erase j hLC))) hdep
      · exact Submodule.subset_span (by simp only [coe_image, Set.mem_image, mem_coe, mem_erase]; exact ⟨j, ⟨hji, hj⟩, rfl⟩)
  have hrk : rk (K := K) G (C.erase i) = rk (K := K) G C := by
    unfold rk; rw [hspan]
  have hcard : (C.erase i).card + 1 = C.card := card_erase_add_one hiC
  have hle := rk_le_card (K := K) G (C.erase i)
  have hmono : nu (K := K) G (C \ S) ≤ nu (K := K) G (C.erase i) := by
    apply nullity_mono
    intro j hj
    rw [mem_sdiff] at hj
    exact mem_erase.mpr ⟨fun h => hj.2 (h ▸ hiS), hj.1⟩
  unfold nu at hmono ⊢
  omega

end Nullity

/-! ## `prop:trap` (1): the trapezoid identities -/

/-- `x ∑_{j<N} X^j = 1 − X^N` with `X = 1 − x`. -/
theorem trap_geom {R : Type*} [CommRing R] (x : R) (N : ℕ) :
    x * ∑ j ∈ range N, (1 - x) ^ j = 1 - (1 - x) ^ N := by
  have h := geom_sum_mul (1 - x) N
  linear_combination -h

/-- `x² ∑_{j<N} (j+1) X^j = 1 − X^N (1 + N x)` with `X = 1 − x`. -/
theorem trap_sum {R : Type*} [CommRing R] (x : R) (N : ℕ) :
    x ^ 2 * ∑ j ∈ range N, ((j : R) + 1) * (1 - x) ^ j = 1 - (1 - x) ^ N * (1 + N * x) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- The polynomials `A, B, C` of the proof of `prop:trap`(1), with `X = 1 − x`, `κ = N/(N+1)`. -/
noncomputable def trapA (N : ℕ) (x : ℝ) : ℝ := N * (1 - x) ^ N + (N / (N + 1)) * x ^ 2
noncomputable def trapB (N : ℕ) (x : ℝ) : ℝ :=
  N / (N + 1) + ∑ j ∈ Ico 1 N, ((j : ℝ) + 1) * (1 - x) ^ (j - 1)
noncomputable def trapC (N : ℕ) (x : ℝ) : ℝ :=
  N - N / (N + 1) + ∑ j ∈ Ico 1 N, ((N : ℝ) - j - 1) * (1 - x) ^ j

lemma kappa_delta (N : ℕ) (hN : 1 ≤ N) : ((N : ℝ) / (N + 1)) * (1 / N + 1) = 1 := by
  have h1 : (N : ℝ) ≠ 0 := by positivity
  have h2 : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- `prop:trap`(1): `(δ + x) A + x² X B = 1`, `δ = 1/N`. -/
theorem trap_identity_one (N : ℕ) (hN : 1 ≤ N) (x : ℝ) :
    (1 / (N : ℝ) + x) * trapA N x + x ^ 2 * (1 - x) * trapB N x = 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  set X := 1 - x with hX
  set T := ∑ k ∈ range M, ((k : ℝ) + 2) * X ^ k with hT
  have hB : trapB (M + 1) x = (M + 1 : ℕ) / ((M + 1 : ℕ) + 1) + T := by
    rw [trapB, sum_Ico_eq_sum_range]
    simp only [add_tsub_cancel_right, add_tsub_cancel_left, hT]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    push_cast; ring
  have hS : ∑ j ∈ range (M + 1), ((j : ℝ) + 1) * X ^ j = X * T + 1 := by
    rw [sum_range_succ', hT, mul_sum]
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    push_cast; ring
  have htrap := trap_sum x (M + 1)
  rw [← hX, hS] at htrap
  have hk := kappa_delta (M + 1) hN
  set κ := ((M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) + 1) with hκ
  set δ := 1 / ((M + 1 : ℕ) : ℝ) with hδ
  have hδM : δ * ((M + 1 : ℕ) : ℝ) = 1 := by
    rw [hδ]; field_simp
  rw [hB, trapA]
  rw [← hX] at *
  linear_combination X ^ (M + 1) * hδM + x ^ 2 * hk + htrap

/-- `prop:trap`(1): `A + x (C + X B) = N`. -/
theorem trap_identity_two (N : ℕ) (hN : 1 ≤ N) (x : ℝ) :
    trapA N x + x * (trapC N x + (1 - x) * trapB N x) = N := by
  set X := 1 - x with hX
  set κ := (N : ℝ) / (N + 1) with hκ
  set U := ∑ j ∈ Ico 1 N, X ^ j with hU
  have hXB : (1 - x) * trapB N x = κ * X + ∑ j ∈ Ico 1 N, ((j : ℝ) + 1) * X ^ j := by
    rw [trapB, ← hX, mul_add, mul_sum, mul_comm X κ]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp only [add_tsub_cancel_right, pow_succ]
    ring
  have hsum : trapC N x + (1 - x) * trapB N x = N - κ * x + N * U := by
    rw [hXB, trapC, ← hX, ← hκ, hU, mul_sum]
    have : ∑ j ∈ Ico 1 N, ((N : ℝ) - j - 1) * X ^ j + ∑ j ∈ Ico 1 N, ((j : ℝ) + 1) * X ^ j
        = ∑ j ∈ Ico 1 N, (N : ℝ) * X ^ j := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_; ring
    linear_combination this
  have hgeom := trap_geom x N
  have hsplit : ∑ j ∈ range N, (1 - x) ^ j = 1 + U := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < N), hU, ← hX]
    simp
  rw [hsplit, ← hX] at hgeom
  rw [hsum, trapA, ← hX, ← hκ]
  linear_combination (N : ℝ) * hgeom

/-! ## `prop:trap` (3): the systems with auxiliary species -/

/-- One auxiliary species `p = 1/(1+Nx)`: `N p w − N² x p z = 1 − N z` when `w = δ + x − z`. -/
theorem trap_aux_one (N : ℝ) (hN : 0 < N) (x z : ℝ) (hx : 0 ≤ x) :
    N * (1 / (1 + N * x)) * (1 / N + x - z) - N ^ 2 * x * (1 / (1 + N * x)) * z = 1 - N * z := by
  have h1 : 1 + N * x ≠ 0 := by positivity
  have h2 : N ≠ 0 := hN.ne'
  field_simp
  ring

/-- Two auxiliary species `p = 1/(1+Nx)`, `q = Nx/(1+Nx)`: `N (p w − q z) = 1 − N z`. -/
theorem trap_aux_two (N : ℝ) (hN : 0 < N) (x z : ℝ) (hx : 0 ≤ x) :
    N * ((1 / (1 + N * x)) * (1 / N + x - z) - (N * x / (1 + N * x)) * z) = 1 - N * z := by
  have h1 : 1 + N * x ≠ 0 := by positivity
  have h2 : N ≠ 0 := hN.ne'
  field_simp
  ring

/-! ## `prop:trap` (4): final step -/

/-- `prop:trap`(4), final contradiction. `B` has nonnegative coefficients `b0, bx, bX, bz, bw, c r` in the
slacks `x, X, z, w` and in auxiliary species `p r` which are positive at the vertex `(0, δ)` (`x = 0`); on the facet `w = 0` (so `z = δ + x`)
the identity `(δ + x) B = N x` cannot hold for all `x ∈ [0, 1]`. -/
theorem trap_no_degree_two_core (N : ℝ) (hN : 0 < N) (k : ℕ)
    (b0 bx bX bz bw : ℝ) (c : Fin k → ℝ) (p : ℝ → Fin k → ℝ)
    (h0 : 0 ≤ b0) (hX : 0 ≤ bX) (hz : 0 ≤ bz) (hc : ∀ r, 0 ≤ c r) (hp : ∀ r, 0 < p 0 r) :
    ¬ ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (1 / N + x) * (b0 + bx * x + bX * (1 - x) + bz * (1 / N + x) + bw * 0 + ∑ r, c r * p x r)
        = N * x := by
  intro H
  have hδ : 0 < 1 / N := by positivity
  -- at `x = 0`
  have e0 := H 0 le_rfl zero_le_one
  have hsum0 : 0 ≤ ∑ r, c r * p 0 r :=
    sum_nonneg fun r _ => mul_nonneg (hc r) (hp r).le
  have hzero : b0 + bX + bz * (1 / N) + ∑ r, c r * p 0 r = 0 := by
    have : (1 / N) * (b0 + bX + bz * (1 / N) + ∑ r, c r * p 0 r) = 0 := by
      simpa using e0
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hδ.ne'
    · exact h
  have hs0 := hsum0
  have hb0 : b0 = 0 := by nlinarith [mul_nonneg hz hδ.le]
  have hbX : bX = 0 := by nlinarith [mul_nonneg hz hδ.le]
  have hbz : bz = 0 := by
    have : bz * (1 / N) = 0 := by nlinarith [mul_nonneg hz hδ.le]
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hδ.ne'
  have hsumz : ∑ r, c r * p 0 r = 0 := by
    rw [hb0, hbX, hbz] at hzero; linarith
  have hcr : ∀ r, c r = 0 := by
    intro r
    have := (sum_eq_zero_iff_of_nonneg (fun r _ => mul_nonneg (hc r) (hp r).le)).mp hsumz r
      (mem_univ r)
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (hp r).ne'
  have hsum : ∀ x, ∑ r, c r * p x r = 0 := fun x => by simp [hcr]
  have e1 := H 1 zero_le_one le_rfl
  have e2 := H (1 / 2) (by norm_num) (by norm_num)
  rw [hsum, hb0, hbX, hbz] at e1 e2
  -- `(δ + 1) bx = N` and `(δ + 1/2) bx / 2 = N / 2`
  have hbx : bx = 0 := by nlinarith
  rw [hbx] at e1
  nlinarith

end KineticRepresentations

#print axioms KineticRepresentations.theta_identity
#print axioms KineticRepresentations.nullity_mono
#print axioms KineticRepresentations.nullity_drop
#print axioms KineticRepresentations.trap_geom
#print axioms KineticRepresentations.trap_sum
#print axioms KineticRepresentations.trap_identity_one
#print axioms KineticRepresentations.trap_identity_two
#print axioms KineticRepresentations.trap_aux_one
#print axioms KineticRepresentations.trap_aux_two
#print axioms KineticRepresentations.trap_no_degree_two_core
