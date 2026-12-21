/-
# Part II — `cor:classes`(a),(b) and `thm:necessary`(a),(b)

Part II of `paper/main.tex`, §§ 1.3, 4.
-/
import MinkowskiSummands.E_Faces
import MinkowskiSummands.E

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace MinkowskiSummands.E

variable {n : ℕ}

/-- `z ∈ L`: all row and column sums of `z ∈ ℝ^{n×n}` vanish (zero-margin matrices). -/
def ZM (z : Fin n × Fin n → ℝ) : Prop := (∀ i, ∑ j, z (i, j) = 0) ∧ ∀ j, ∑ i, z (i, j) = 0

/-- `L` as a subspace. -/
def Lsub (n : ℕ) : Submodule ℝ (Fin n × Fin n → ℝ) where
  carrier := {z | ZM z}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact ⟨fun i => by simp [sum_add_distrib, ha1 i, hb1 i], fun j => by simp [sum_add_distrib, ha2 j, hb2 j]⟩
  zero_mem' := ⟨fun i => by simp, fun j => by simp⟩
  smul_mem' := by
    rintro c a ⟨ha1, ha2⟩
    exact ⟨fun i => by simp [← mul_sum, ha1 i], fun j => by simp [← mul_sum, ha2 j]⟩

/-- A non-zero zero-margin matrix has at least four non-zero entries (proof of `cor:classes`(a)). -/
theorem ZM_support_ge_four {z : Fin n × Fin n → ℝ} (hz : ZM z) (h0 : z ≠ 0) :
    4 ≤ (univ.filter fun c => z c ≠ 0).card := by
  classical
  obtain ⟨⟨i, j⟩, hij⟩ : ∃ c, z c ≠ 0 := by by_contra h; push Not at h; exact h0 (funext h)
  -- another non-zero entry in row `i`
  have hrow : ∀ i j, z (i, j) ≠ 0 → ∃ j', j' ≠ j ∧ z (i, j') ≠ 0 := by
    intro i j hz0
    by_contra h; push Not at h
    have := hz.1 i
    rw [← add_sum_erase _ _ (mem_univ j), sum_eq_zero (fun j' hj' => h j' (mem_erase.1 hj').1)] at this
    simp at this; exact hz0 this
  have hcol : ∀ i j, z (i, j) ≠ 0 → ∃ i', i' ≠ i ∧ z (i', j) ≠ 0 := by
    intro i j hz0
    by_contra h; push Not at h
    have := hz.2 j
    rw [← add_sum_erase _ _ (mem_univ i), sum_eq_zero (fun i' hi' => h i' (mem_erase.1 hi').1)] at this
    simp at this; exact hz0 this
  obtain ⟨j', hj', hij'⟩ := hrow i j hij
  obtain ⟨i', hi', hi'j⟩ := hcol i j hij
  obtain ⟨i'', hi'', hi''j'⟩ := hcol i j' hij'
  have hsub : ({(i, j), (i, j'), (i', j), (i'', j')} : Finset (Fin n × Fin n)) ⊆
      univ.filter fun c => z c ≠ 0 := by
    intro c hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> simpa
  refine le_trans (le_of_eq ?_) (card_le_card hsub)
  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
  · intro h; simp only [Prod.mk.injEq] at h; exact hj'.symm h.2
  · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h => hi'.symm h.1, fun h => hi''.symm h.1⟩
  · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h => hj'.symm h.2, fun h => hi'.symm h.1, fun h => hi''.symm h.1⟩

/-- `C(m, j) ≥ 3^j` when `3 j ≤ m`. -/
theorem three_pow_le_choose {m j : ℕ} (h : 3 * j ≤ m) : 3 ^ j ≤ m.choose j := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have ih := ih (m := m') (by omega)
    have e := Nat.add_one_mul_choose_eq m' j
    have : 3 ^ (j + 1) * (j + 1) ≤ (m' + 1).choose (j + 1) * (j + 1) := by
      rw [← e]
      calc 3 ^ (j + 1) * (j + 1) = (3 * (j + 1)) * 3 ^ j := by ring
        _ ≤ (m' + 1) * m'.choose j := Nat.mul_le_mul (by omega) ih
    exact Nat.le_of_mul_le_mul_right this (by omega)

/-- `C(m, ⌊m/3⌋) ≥ 3^{⌊m/3⌋}`. -/
theorem three_pow_le_choose_third (m : ℕ) : 3 ^ (m / 3) ≤ m.choose (m / 3) :=
  three_pow_le_choose (by omega)

/-! ## Complete blocks -/

/-- **`thm:faces` for the complete graph on a block** `S × T` (`|S| = |T| = k ≥ 3`): if no edge of `Q` is parallel to a
non-zero zero-margin matrix supported in the block, then `2 size₊ + W ≥ C(k, ⌊k/3⌋)` (as `β(K_{k,k}) ≥ C(k,⌊k/3⌋)`). -/
theorem complete_block_bound (S T : Finset (Fin n)) (hST : S.card = T.card) (hk : 3 ≤ S.card)
    (V : Finset (Fin n × Fin n → ℝ)) (hV : V.Nonempty)
    (hQ : ∀ e, IsEdgeDir V e → ¬ ∃ z, ZM z ∧ (∀ c, c ∉ S ×ˢ T → z c = 0) ∧ z ≠ 0 ∧ ∃ t : ℝ, e = t • z)
    (C : STC (Fin n × Fin n)) (hC : ∀ w, C.eval w C.out = assignVal n w + V.sup' hV (fun v => dot v w)) :
    S.card.choose (S.card / 3) ≤ 2 * C.sizePlus + C.W := by
  classical
  have e0 : {i // i ∈ S} ≃ {j // j ∈ T} := Fintype.equivOfCardEq (by simpa using hST)
  have hPM : (PMs (univ : Finset ({i // i ∈ S} × {j // j ∈ T}))).Nonempty := by
    rw [PMs_univ]; exact univ_nonempty_iff.2 ⟨e0⟩
  have hforced := complete_no_forced e0 (by simp; omega)
  have hQ' : ∀ e, IsEdgeDir V e → ¬ ∃ z, InLG S T univ z ∧ z ≠ 0 ∧ ∃ t : ℝ, e = t • z := by
    rintro e he ⟨z, ⟨hz1, hz2, hz3⟩, hz0, t, rfl⟩
    have hsupp : ∀ c, c ∉ S ×ˢ T → z c = 0 := by
      intro c hc
      apply hz1
      intro p _ hp
      apply hc
      rw [← hp]; exact mem_product.2 ⟨p.1.2, p.2.2⟩
    refine hQ _ he ⟨z, ⟨fun i => ?_, fun j => ?_⟩, hsupp, hz0, t, rfl⟩
    · by_cases hi : i ∈ S
      · have := hz2 ⟨i, hi⟩
        rw [rowsum] at this
        rw [← Finset.sum_subset (subset_univ T) (fun j _ hj => hsupp _ (fun h => hj (mem_product.1 h).2))]
        rw [← this, ← Finset.sum_coe_sort T]; rfl
      · exact sum_eq_zero fun j _ => hsupp _ (fun h => hi (mem_product.1 h).1)
    · by_cases hj : j ∈ T
      · have := hz3 ⟨j, hj⟩
        rw [colsum] at this
        rw [← Finset.sum_subset (subset_univ S) (fun i _ hi => hsupp _ (fun h => hi (mem_product.1 h).1))]
        rw [← this, ← Finset.sum_coe_sort S]; rfl
      · exact sum_eq_zero fun i _ => hsupp _ (fun h => hj (mem_product.1 h).2)
  have hmain := faces univ hk hPM hforced V hV hQ' C hC
  simpa using choose_le_of_complete e0 hmain

/-- If `W = 0` the circuit computes a linear function; `f_{B_n + Q}` is not linear for `n ≥ 2`, so `W ≥ 1`
(used in `thm:necessary`(a): `s ≥ 2`). -/
theorem W_pos (hn : 2 ≤ n) (V : Finset (Fin n × Fin n → ℝ)) (hV : V.Nonempty) (C : STC (Fin n × Fin n))
    (hC : ∀ w, C.eval w C.out = assignVal n w + V.sup' hV (fun v => dot v w)) : 1 ≤ C.W := by
  classical
  by_contra hW
  push Not at hW
  have hW0 : C.W = 0 := by omega
  have hnomax : ∀ j l, C.gate j ≠ .max l := by
    intro j l h
    have hne := (C.max_wf j l h).1
    have hW1 := hW0
    unfold STC.W at hW1
    have h0 := (Finset.sum_eq_zero_iff.1 hW1) j (mem_univ j)
    simp only [h] at h0
    exact hne (List.length_eq_zero_iff.1 h0)
  -- every coefficient set is a singleton
  have hsing : ∀ j, ∃ x, C.coeff j = {x} := by
    intro j
    induction j using WellFoundedLT.induction with
    | _ j ih =>
    cases h : C.gate j with
    | input i => exact ⟨_, coeff_input C h⟩
    | zero => exact ⟨_, coeff_zero C h⟩
    | max l => exact absurd h (hnomax j l)
    | add a b =>
      obtain ⟨x, hx⟩ := ih a (C.add_wf j a b h).1
      obtain ⟨y, hy⟩ := ih b (C.add_wf j a b h).2
      exact ⟨x + y, by rw [coeff_add C h, hx, hy]; simp⟩
    | scal c a =>
      obtain ⟨x, hx⟩ := ih a (C.scal_wf j c a h).2
      exact ⟨c • x, by rw [coeff_scal C h, hx]; simp⟩
  obtain ⟨x, hx⟩ := hsing C.out
  have hlin : ∀ w, C.eval w C.out = dot x w := by
    intro w; rw [eval_eq]; simp only [hx, sup'_singleton]
  -- test on `±e_{00}`
  set c0 : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  set w : Fin n × Fin n → ℝ := Pi.single c0 1
  have h1 : 1 ≤ assignVal n w := by
    refine le_trans (le_of_eq ?_) (le_sup' (fun σ : Equiv.Perm (Fin n) => ∑ i, w (i, σ i)) (mem_univ 1))
    rw [sum_eq_single c0.1]
    · simp [w, c0]
    · intro i _ hi; simp [w, Pi.single_apply, c0, Prod.ext_iff, hi]
    · simp
  have h2 : 0 ≤ assignVal n (-w) := by
    set a : Fin n := ⟨1, by omega⟩
    refine le_trans (le_of_eq ?_) (le_sup' (fun σ : Equiv.Perm (Fin n) => ∑ i, (-w) (i, σ i))
      (mem_univ (Equiv.swap c0.1 a)))
    symm
    apply sum_eq_zero
    intro i _
    simp only [Pi.neg_apply, w, Pi.single_apply, neg_eq_zero]
    rw [if_neg]
    intro h
    simp only [c0, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    rw [Equiv.swap_apply_left] at h2
    exact absurd (congrArg Fin.val h2) (by simp [a])
  obtain ⟨v, hv⟩ := id hV
  have h3 : dot v w + dot v (-w) ≤ V.sup' hV (fun v => dot v w) + V.sup' hV (fun v => dot v (-w)) :=
    add_le_add (le_sup' (fun v => dot v w) hv) (le_sup' (fun v => dot v (-w)) hv)
  have h4 : dot v w + dot v (-w) = 0 := by rw [dot_neg_right]; ring
  have h5 : dot x w + dot x (-w) = 0 := by rw [dot_neg_right]; ring
  have e1 := hC w
  have e2 := hC (-w)
  rw [hlin] at e1 e2
  linarith

/-! ## `cor:classes`(a) -/

/-- **`cor:classes`(a).** If `Q = conv V` has no zero-margin edge, every STC computing `f_{B_n + Q}` has
`2 size₊ + W ≥ C(n, ⌊n/3⌋)` (`n ≥ 3`). -/
theorem cor_classes_a (hn : 3 ≤ n) (V : Finset (Fin n × Fin n → ℝ)) (hV : V.Nonempty)
    (hQ : ∀ e, IsEdgeDir V e → ¬ ZM e)
    (C : STC (Fin n × Fin n)) (hC : ∀ w, C.eval w C.out = assignVal n w + V.sup' hV (fun v => dot v w)) :
    n.choose (n / 3) ≤ 2 * C.sizePlus + C.W := by
  have := complete_block_bound univ univ rfl (by simpa using hn) V hV ?_ C hC
  · simpa using this
  rintro e he ⟨z, hz, -, hz0, t, rfl⟩
  apply hQ _ he
  obtain ⟨h1, h2⟩ := hz
  exact ⟨fun i => by simp [← mul_sum, h1 i], fun j => by simp [← mul_sum, h2 j]⟩

/-- **`cor:classes`(a), sparse edges**: every `Q` whose edges have at most three non-zero entries (e.g. every
generalized permutahedron, whose edges are parallel to `e_a - e_b`). -/
theorem cor_classes_a_sparse (hn : 3 ≤ n) (V : Finset (Fin n × Fin n → ℝ)) (hV : V.Nonempty)
    (hQ : ∀ e, IsEdgeDir V e → (univ.filter fun c => e c ≠ 0).card ≤ 3)
    (C : STC (Fin n × Fin n)) (hC : ∀ w, C.eval w C.out = assignVal n w + V.sup' hV (fun v => dot v w)) :
    n.choose (n / 3) ≤ 2 * C.sizePlus + C.W :=
  cor_classes_a hn V hV (fun e he hz => by
    have := ZM_support_ge_four hz he.ne_zero; have := hQ e he; omega) C hC

/-- **`cor:classes`(a), generalized permutahedra**: edges parallel to `e_a - e_b`. -/
theorem cor_classes_a_genperm (hn : 3 ≤ n) (V : Finset (Fin n × Fin n → ℝ)) (hV : V.Nonempty)
    (hQ : ∀ e, IsEdgeDir V e → ∃ a b : Fin n × Fin n, ∃ t : ℝ, e = t • (Pi.single a 1 - Pi.single b 1))
    (C : STC (Fin n × Fin n)) (hC : ∀ w, C.eval w C.out = assignVal n w + V.sup' hV (fun v => dot v w)) :
    n.choose (n / 3) ≤ 2 * C.sizePlus + C.W := by
  classical
  refine cor_classes_a_sparse hn V hV (fun e he => ?_) C hC
  obtain ⟨a, b, t, rfl⟩ := hQ e he
  refine le_trans (card_le_card (t := {a, b}) ?_) (card_le_two.trans (by norm_num))
  intro c hc
  simp only [mem_filter, mem_univ, true_and] at hc
  simp only [mem_insert, mem_singleton]
  by_contra h; push Not at h
  apply hc
  simp [Pi.single_apply, h.1, h.2]

/-- **`cor:classes`(a), points**: `Q = {q}` (translations, cf. `transl_a`). -/
theorem cor_classes_a_point (hn : 3 ≤ n) (q : Fin n × Fin n → ℝ)
    (C : STC (Fin n × Fin n))
    (hC : ∀ w, C.eval w C.out = assignVal n w + ({q} : Finset _).sup' (singleton_nonempty q) (fun v => dot v w)) :
    n.choose (n / 3) ≤ 2 * C.sizePlus + C.W :=
  cor_classes_a hn {q} (singleton_nonempty q) (fun e he => by
    obtain ⟨D, a, ha, b, hb, hab, -⟩ := he
    exact absurd ((mem_singleton.1 (mem_argmaxD.1 ha).1).trans (mem_singleton.1 (mem_argmaxD.1 hb).1).symm) hab)
    C hC


/-! ## Zero-margin dimension: `cor:classes`(b) and `thm:necessary`(a),(b) -/

/-- `lin(Q - Q) ∩ L` for `Q = conv V`. -/
noncomputable def Usub (V : Finset (Fin n × Fin n → ℝ)) : Submodule ℝ (Fin n × Fin n → ℝ) :=
  Submodule.span ℝ (((V ×ˢ V).image fun ab => ab.2 - ab.1 : Finset _) : Set (Fin n × Fin n → ℝ)) ⊓ Lsub n

/-- The zero-margin dimension `u = dim(lin(Q - Q) ∩ L)`. -/
noncomputable def zmDim (V : Finset (Fin n × Fin n → ℝ)) : ℕ := Module.finrank ℝ (Usub V)

/-- An edge direction parallel to a non-zero zero-margin `z` puts `z` in `lin(Q - Q) ∩ L`. -/
theorem mem_Usub_of_edge {V : Finset (Fin n × Fin n → ℝ)} {e z : Fin n × Fin n → ℝ} (he : IsEdgeDir V e)
    (hz : ZM z) {t : ℝ} (het : e = t • z) : z ∈ Usub V := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := he.exists_mem
  have ht : t ≠ 0 := by rintro rfl; exact he.ne_zero (by simp [het])
  have hz' : z = t⁻¹ • e := by rw [het, smul_smul, inv_mul_cancel₀ ht, one_smul]
  refine ⟨?_, hz⟩
  rw [hz']
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rw [hab]
  exact mem_coe.2 (mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, rfl⟩)

/-- Under the hypothesis "no `k × k` block avoids `Q`'s zero-margin edges", no `k × k` block is empty for the
coordinate basis `B` of `lin(Q - Q) ∩ L`. -/
theorem no_empty_block_of_edges {V : Finset (Fin n × Fin n → ℝ)} {B : Finset (Fin n × Fin n)}
    (hB : ∀ S T : Finset (Fin n), Disjoint (S ×ˢ T) B →
      ∀ z ∈ Usub V, (∀ c, c ∉ S ×ˢ T → z c = 0) → z = 0)
    {S T : Finset (Fin n)}
    (h : ∃ e, IsEdgeDir V e ∧ ∃ z, ZM z ∧ (∀ c, c ∉ S ×ˢ T → z c = 0) ∧ z ≠ 0 ∧ ∃ t : ℝ, e = t • z) :
    ¬ Disjoint (S ×ˢ T) B := by
  obtain ⟨e, he, z, hz, hsupp, hz0, t, het⟩ := h
  intro hdisj
  exact hz0 (hB S T hdisj z (mem_Usub_of_edge he hz het) hsupp)

/-- **`cor:classes`(b).** With `u` the zero-margin dimension of `Q` and `n' = ⌊n²/(n+u)⌋ ≥ 3`, every STC computing
`f_{B_n + Q}` has `2 size₊ + W ≥ C(n', ⌊n'/3⌋)`. -/
theorem cor_classes_b (V : Finset (Fin n × Fin n → ℝ)) (hV : V.Nonempty)
    (C : STC (Fin n × Fin n)) (hC : ∀ w, C.eval w C.out = assignVal n w + V.sup' hV (fun v => dot v w))
    (h3 : 3 ≤ n ^ 2 / (n + zmDim V)) :
    (n ^ 2 / (n + zmDim V)).choose (n ^ 2 / (n + zmDim V) / 3) ≤ 2 * C.sizePlus + C.W := by
  classical
  set u := zmDim V
  set n' := n ^ 2 / (n + u) with hn'
  obtain ⟨B, hBcard, hB⟩ := coordinate_basis_block (Usub V)
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [hn', h] at h3
    · exact h
  have hn'n : n' ≤ n := by
    rw [hn', Nat.div_le_iff_le_mul_add_pred (by omega)]
    nlinarith
  have hmul : n' * (n + B.card) ≤ n ^ 2 := by
    rw [hBcard]; exact Nat.div_mul_le_self _ _
  obtain ⟨S, T, hS, hT, hdisj⟩ := empty_block hn'n B hmul
  have := complete_block_bound S T (hS.trans hT.symm) (by omega) V hV (fun e he h =>
    no_empty_block_of_edges hB ⟨e, he, h⟩ hdisj) C hC
  rwa [hS] at this

/-- `cor:classes`(b): `n' ≥ n - u`. -/
theorem cor_classes_b_ge (n u : ℕ) : n - u ≤ n ^ 2 / (n + u) := by
  rcases Nat.eq_zero_or_pos (n + u) with h | h
  · have hn0 : n = 0 := by omega
    subst hn0; simp
  rw [Nat.le_div_iff_mul_le h]
  rcases le_or_gt u n with hu | hu
  · have : (n - u) * (n + u) + u * u = n ^ 2 := by
      zify [hu]; ring
    omega
  · rw [Nat.sub_eq_zero_of_le hu.le, zero_mul]; exact Nat.zero_le _

/-- `cor:classes`(b): the bound `C(n', ⌊n'/3⌋) ≥ 3^{n²/(3(n+u)) - 1}`. -/
theorem cor_classes_b_pow (n u : ℕ) (hn : 0 < n + u) :
    (3 : ℝ) ^ ((n : ℝ) ^ 2 / (3 * (n + u)) - 1) ≤
      ((n ^ 2 / (n + u)).choose (n ^ 2 / (n + u) / 3) : ℕ) := by
  set m := n ^ 2 / (n + u)
  have h1 : (3 : ℝ) ^ (m / 3) ≤ (m.choose (m / 3) : ℕ) := by exact_mod_cast three_pow_le_choose_third m
  refine le_trans ?_ (le_trans (le_of_eq (Real.rpow_natCast (3 : ℝ) (m / 3))) h1)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  -- `⌊m/3⌋ ≥ (m-2)/3 > n²/(3(n+u)) - 1`
  have hm : (n : ℝ) ^ 2 / (n + u) < m + 1 := by
    have : n ^ 2 < (m + 1) * (n + u) := by
      calc n ^ 2 < n ^ 2 / (n + u) * (n + u) + (n + u) := Nat.lt_div_mul_add hn
        _ = (m + 1) * (n + u) := by simp only [m]; ring
    rw [div_lt_iff₀ (by exact_mod_cast hn)]
    exact_mod_cast this
  have hm3 : ((m : ℝ) - 2) / 3 ≤ ((m / 3 : ℕ) : ℝ) := by
    have : m - 2 ≤ 3 * (m / 3) := by omega
    have h' : (m : ℝ) - 2 ≤ 3 * ((m / 3 : ℕ) : ℝ) := by
      rcases le_or_gt 2 m with h2 | h2
      · have := (Nat.cast_le (α := ℝ)).2 this; push_cast [Nat.cast_sub h2] at this; linarith
      · have : (m : ℝ) < 2 := by exact_mod_cast h2
        have : (0 : ℝ) ≤ ((m / 3 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
    linarith
  have : (n : ℝ) ^ 2 / (3 * (n + u)) = (n : ℝ) ^ 2 / (n + u) / 3 := by
    rw [div_div, mul_comm]
  rw [this]
  linarith

/-- **`thm:necessary`(b).** If some STC computing `f_{B_n+Q}` has `2 size₊ + W ≤ s`, then for every graph `G` on a block
with a perfect matching, no forced edge and `β(G) > s` (i.e. `s · max … < pm(G)`), `Q` has an edge parallel to a
non-zero element of `L_G`. -/
theorem nec_b {R' C' : Finset (Fin n)} (E : Finset ({i // i ∈ R'} × {j // j ∈ C'})) (hN : 3 ≤ R'.card)
    (hPM : (PMs E).Nonempty) (hforced : ∀ e ∈ E, ∃ M ∈ PMs E, M e.1 ≠ e.2)
    (V : Finset (Fin n × Fin n → ℝ)) (hV : V.Nonempty)
    (C : STC (Fin n × Fin n)) (hC : ∀ w, C.eval w C.out = assignVal n w + V.sup' hV (fun v => dot v w))
    (s : ℕ) (hs : 2 * C.sizePlus + C.W ≤ s) (hβ : s * rectMax E < (PMs E).card) :
    ∃ e, IsEdgeDir V e ∧ ∃ z, InLG R' C' E z ∧ z ≠ 0 ∧ ∃ t : ℝ, e = t • z := by
  by_contra h
  push Not at h
  have := faces E hN hPM hforced V hV (fun e he hz => by
    obtain ⟨z, hz1, hz2, t, ht⟩ := hz; exact h e he z hz1 hz2 t ht) C hC
  have : (PMs E).card ≤ s * rectMax E := this.trans (Nat.mul_le_mul_right _ hs)
  omega

/-- **`thm:necessary`(a).** Suppose some STC computing `f_{B_n+Q}` (`n ≥ 2`) has `2 size₊ + W ≤ s`, and let `k` be the
least integer with `C(k, ⌊k/3⌋) > s`. Then `3 ≤ k < 4 + 3 log₃ s`; and if `k ≤ n`, inside every `k × k` block `Q` has an
edge parallel to a non-zero zero-margin matrix supported in the block, and the zero-margin dimension `u` satisfies
`u > n²/k - n` (i.e. `n² < k(n+u)`) and `u > n² - kn - n(n-k+1)((k-1)/n)^{1/k}`. -/
theorem nec_a (hn : 2 ≤ n) (V : Finset (Fin n × Fin n → ℝ)) (hV : V.Nonempty)
    (C : STC (Fin n × Fin n)) (hC : ∀ w, C.eval w C.out = assignVal n w + V.sup' hV (fun v => dot v w))
    (s : ℕ) (hs : 2 * C.sizePlus + C.W ≤ s) (k : ℕ) (hk : s < k.choose (k / 3))
    (hkmin : ∀ k' < k, k'.choose (k' / 3) ≤ s) :
    3 ≤ k ∧ (k : ℝ) < 4 + 3 * Real.logb 3 s ∧
      (k ≤ n →
        (∀ S T : Finset (Fin n), S.card = k → T.card = k →
          ∃ e, IsEdgeDir V e ∧ ∃ z, ZM z ∧ (∀ c, c ∉ S ×ˢ T → z c = 0) ∧ z ≠ 0 ∧ ∃ t : ℝ, e = t • z) ∧
        n ^ 2 < k * (n + zmDim V) ∧
        ((n : ℝ) ^ 2 - zmDim V) < k * n + n * ((n : ℝ) - k + 1) * (((k : ℝ) - 1) / n) ^ (1 / (k : ℝ))) := by
  classical
  have hW := W_pos hn V hV C hC
  have hs1 : 1 ≤ s := by omega
  have hk3 : 3 ≤ k := by
    by_contra h; push Not at h
    interval_cases k <;> simp at hk <;> omega
  refine ⟨hk3, ?_, ?_⟩
  · -- `3^{⌊(k-1)/3⌋} ≤ C(k-1, ⌊(k-1)/3⌋) ≤ s`
    have h1 := hkmin (k - 1) (by omega)
    have h2 := three_pow_le_choose_third (k - 1)
    have h3 : ((3 : ℝ) ^ ((k - 1) / 3 : ℕ)) ≤ s := by exact_mod_cast h2.trans h1
    have hspos : (0 : ℝ) < s := by exact_mod_cast hs1
    have h4 : (((k - 1) / 3 : ℕ) : ℝ) ≤ Real.logb 3 s := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hspos, Real.rpow_natCast]; exact h3
    have h5 : ((k : ℝ) - 1) < 3 * (((k - 1) / 3 : ℕ) : ℝ) + 3 := by
      have : k - 1 < 3 * ((k - 1) / 3) + 3 := by omega
      have := (Nat.cast_lt (α := ℝ)).2 this
      push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at this
      linarith
    linarith
  · intro hkn
    have hblock : ∀ S T : Finset (Fin n), S.card = k → T.card = k →
        ∃ e, IsEdgeDir V e ∧ ∃ z, ZM z ∧ (∀ c, c ∉ S ×ˢ T → z c = 0) ∧ z ≠ 0 ∧ ∃ t : ℝ, e = t • z := by
      intro S T hS hT
      by_contra h
      push Not at h
      have := complete_block_bound S T (hS.trans hT.symm) (by omega) V hV (fun e he hz => by
        obtain ⟨z, h1, h2, h3, t, ht⟩ := hz; exact h e he z h1 h2 h3 t ht) C hC
      rw [hS] at this
      omega
    obtain ⟨B, hBcard, hB⟩ := coordinate_basis_block (Usub V)
    have hnoempty : ∀ S T : Finset (Fin n), S.card = k → T.card = k → ¬ Disjoint (S ×ˢ T) B :=
      fun S T hS hT => no_empty_block_of_edges hB (hblock S T hS hT)
    refine ⟨hblock, ?_, ?_⟩
    · by_contra h
      push Not at h
      obtain ⟨S, T, hS, hT, hdisj⟩ := empty_block hkn B (by rw [hBcard]; exact h)
      exact hnoempty S T hS hT hdisj
    · have := empty_block_b (by omega) hkn B hnoempty
      rwa [hBcard] at this

end MinkowskiSummands.E

#print axioms MinkowskiSummands.E.cor_classes_a
#print axioms MinkowskiSummands.E.cor_classes_a_sparse
#print axioms MinkowskiSummands.E.cor_classes_a_genperm
#print axioms MinkowskiSummands.E.cor_classes_a_point
#print axioms MinkowskiSummands.E.cor_classes_b
#print axioms MinkowskiSummands.E.cor_classes_b_ge
#print axioms MinkowskiSummands.E.cor_classes_b_pow
#print axioms MinkowskiSummands.E.nec_b
#print axioms MinkowskiSummands.E.nec_a
