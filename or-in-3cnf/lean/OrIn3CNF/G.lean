import Mathlib

/-
# Paper G: "How many auxiliary variables does a 3-CNF need to express a long disjunction?"

Lean 4 + Mathlib formalisation, without `sorry`. Self-contained file (`import Mathlib`).

Setting. A clause on variables `V` is encoded as the subcube it falsifies, `C : V → Option Bool`
(`C v = some b`: the clause contains the literal on `v` that is false when `v = b`); this is exactly the
convention of the paper (no repeated literal and no complementary pair). `len C = |C|`, `Fals u C`: `u ∈ Q_C`,
`MU M`: minimally unsatisfiable, `W d h = W_d(h)` (maximum over the MU formulas on `Fin h`), `Repr d n h f F`:
`F` is a `d`-CNF on `Fin n ⊕ Fin h` that represents `f`, `H d n = H_d(n)` (infimum of the set of admissible
`h`), `wid f`: CNF width.

Statements of the paper and Lean names (see `lean/ETAT.md`):
* `lem:mu`: `mu_iff_private`, `mu_bot` (i); `mu_two_slack` (ii).
* `lem:mu2`: `lem_mu2` (with the 2-SAT criterion `twosat_complete`, proved).
* `lem:bollobas`: `lem_bollobas` (through the non-uniform Bollobás inequality `bollobas_pairs`, proved).
* `cor:Wbound`: `cor_Wbound` (general form), `W3_le_choose_of_ge_nine`, `W3_le_small`, `W3_le_29`, `W3_le_16`,
  `W_le_choose_eventually` (any d, large h).
* `prop:W78`: `prop_W78`, `W3_le_choose` (h ≥ 7).
* `lem:unit`: `lem_unit`, `lem_unit_consequence`.
* `thm:width`: `width_clause`, `width_le_W`, `wid_or`, `H_eq`, `H_wid_le`.
* `thm:slack`: `W3_le_choose`, `W3_le_16'`, `W3_le_choose_of_table` (CP-SAT values `W₃(5)=10`, `W₃(6)=12` as
  hypotheses), `W_le_choose_eventually`. The asymptotic lower bounds are not formalised.
* `cor:lower`: `cor_lower` (n ≥ 17), `cor_lower_small` (9 ≤ n ≤ 16, CP-SAT values as hypotheses),
  `cor_lower_fails_at_8`, `cor_lower_general` (any d, large n).
* `thm:or3`: lower bound = `cor_lower`; upper bounds (grid) not formalised.
* `thm:ord`: lower bound = `cor_lower_general`; upper bound not formalised.
* `lem:paircell`: `paircell` (with actual clauses, `H₃(n) ≤ N + g`), `paircell_th2`.
* `prop:twocell`: `twocell`, `twocell_tau`, `twocell_complete` (first claim); the asymptotic consequence is not formalised.
* `prop:L`: `propL`, `propL_first`, `propL_second`, `propL_unique` (2n − 4); example n = 4: `or4_unique`.
* `prop:M`: `propM` (first claim), `propM_explicit` (second claim in the explicit form
  `D(h/2 − 2) ≤ h²/2 − n` or `n ≤ 2D + 16`; the step to `D ≤ (2 + o(1))δ` is not written in Lean).
* `thm:sym`(a) lower bound: `th_lower`, `th_lower_choose`.
* `tab:small`: `W3_exact_small` (W₃(h), h ≤ 4), `W3_lower_table` (lower bounds, h ≤ 8, explicit MU formulas
  checked by `decide`), `H3_table_le10`, `H3_table_11_16` (CP-SAT values as hypotheses).

Only `propext`, `Classical.choice`, `Quot.sound` appear in `#print axioms` (end of the file).
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace OrIn3CNF

/-! ## 1. The four-clause encoding of `OR₄` with unique extensions -/

/-- The 3-CNF of the example after `prop:L`. -/
def F4 (x : Fin 4 → Bool) (y : Bool) : Bool :=
  (x 0 || x 1 || y) && (x 2 || x 3 || !y) && (!x 0 || !y) && (!x 1 || !y)

/-- `F4` represents `OR₄` with unique extensions: the number of `y` with `F4 x y` is `1` if some `xᵢ` is true
and `0` otherwise. -/
theorem or4_unique (x : Fin 4 → Bool) :
    (univ.filter fun y : Bool => F4 x y = true).card = if ∃ i, x i = true then 1 else 0 := by
  have hx : x = ![x 0, x 1, x 2, x 3] := by
    ext i; fin_cases i <;> rfl
  rw [hx]
  generalize x 0 = a, x 1 = b, x 2 = c, x 3 = d
  revert a b c d
  decide


end OrIn3CNF

/-! ════════════════ part P1 ════════════════ -/
namespace OrIn3CNF

/-! ## Clauses as partial assignments (subcubes) -/

/-- A clause on the variables `V`, written as the subcube it falsifies: `C v = some b` means that `C` contains the
literal on `v` that is false exactly when `v = b`; `C v = none` means that `v` does not occur in `C`. This encodes the
paper's convention (no repeated literal, no complementary pair). -/
abbrev Clause (V : Type*) := V → Option Bool

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `|C|`, the number of literals of `C`. -/
def len (C : Clause V) : ℕ := ∑ v, if (C v).isSome then 1 else 0

/-- `u` falsifies `C`, i.e. `u ∈ Q_C`. -/
def Fals (u : V → Bool) (C : Clause V) : Prop := ∀ v b, C v = some b → u v = b

/-- The empty clause. -/
def bot : Clause V := fun _ => none

/-- A CNF (a finite set of clauses) is unsatisfiable. -/
def Unsat (M : Finset (Clause V)) : Prop := ∀ u : V → Bool, ∃ C ∈ M, Fals u C

/-- Minimally unsatisfiable. -/
def MU (M : Finset (Clause V)) : Prop := Unsat M ∧ ∀ C ∈ M, ¬ Unsat (M.erase C)

/-- `p` is a private point of `C ∈ M`. -/
def IsPrivate (M : Finset (Clause V)) (C : Clause V) (p : V → Bool) : Prop :=
  Fals p C ∧ ∀ D ∈ M, D ≠ C → ¬ Fals p D

/-- The slack `∑_{C ∈ M} (d - |C|)`, in `ℤ`. -/
def zslack (d : ℤ) (M : Finset (Clause V)) : ℤ := ∑ C ∈ M, (d - (len C : ℤ))

lemma fals_bot (u : V → Bool) : Fals u (bot : Clause V) := by
  intro v b h; simp [bot] at h

lemma len_le_card (C : Clause V) : len C ≤ Fintype.card V := by
  unfold len
  calc (∑ v, if (C v).isSome then 1 else 0) ≤ ∑ _v : V, 1 :=
        Finset.sum_le_sum fun v _ => by split_ifs <;> simp
    _ = Fintype.card V := by simp

lemma len_eq_zero_iff (C : Clause V) : len C = 0 ↔ C = bot := by
  unfold len
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h; funext v
    have := h v (mem_univ v)
    simp only [bot]
    cases hc : C v with
    | none => rfl
    | some b => simp [hc] at this
  · rintro rfl v _; simp [bot]

/-- **`lem:mu`(i)**, first part: `M` is MU iff it is unsatisfiable and every clause has a private point. -/
theorem mu_iff_private (M : Finset (Clause V)) :
    MU M ↔ Unsat M ∧ ∀ C ∈ M, ∃ p, IsPrivate M C p := by
  constructor
  · rintro ⟨hU, hmin⟩
    refine ⟨hU, fun C hC => ?_⟩
    have := hmin C hC
    simp only [Unsat, not_forall, not_exists, not_and] at this
    obtain ⟨p, hp⟩ := this
    obtain ⟨D, hD, hDp⟩ := hU p
    have hDC : D = C := by
      by_contra hne
      exact hp D (mem_erase.2 ⟨hne, hD⟩) hDp
    subst hDC
    refine ⟨p, hDp, fun E hE hEC hEp => hp E (mem_erase.2 ⟨hEC, hE⟩) hEp⟩
  · rintro ⟨hU, hpriv⟩
    refine ⟨hU, fun C hC hU' => ?_⟩
    obtain ⟨p, -, hp⟩ := hpriv C hC
    obtain ⟨D, hD, hDp⟩ := hU' p
    exact hp D (mem_of_mem_erase hD) (ne_of_mem_erase hD) hDp

lemma MU.private {M : Finset (Clause V)} (hM : MU M) {C : Clause V} (hC : C ∈ M) :
    ∃ p, IsPrivate M C p := ((mu_iff_private M).1 hM).2 C hC

/-- **`lem:mu`(i)**, second part: an MU formula containing the empty clause is `{⊥}`. -/
theorem mu_bot {M : Finset (Clause V)} (hM : MU M) (hb : bot ∈ M) : M = {bot} := by
  ext C
  simp only [mem_singleton]
  constructor
  · intro hC
    by_contra hne
    obtain ⟨p, -, hp⟩ := hM.private hC
    exact hp bot hb (Ne.symm hne) (fals_bot p)
  · rintro rfl; exact hb

lemma MU.nonempty {M : Finset (Clause V)} (hM : MU M) : M.Nonempty := by
  obtain ⟨C, hC, -⟩ := hM.1 (fun _ => true)
  exact ⟨C, hC⟩

/-- An unsatisfiable subset of an MU formula is the whole formula. -/
lemma MU.eq_of_subset {M S : Finset (Clause V)} (hM : MU M) (hS : S ⊆ M) (hU : Unsat S) : S = M := by
  by_contra hne
  obtain ⟨C, hCM, hCS⟩ : ∃ C ∈ M, C ∉ S := by
    by_contra h; push_neg at h; exact hne (Subset.antisymm hS h)
  apply hM.2 C hCM
  intro u
  obtain ⟨D, hD, hDu⟩ := hU u
  exact ⟨D, mem_erase.2 ⟨fun h => hCS (h ▸ hD), hS hD⟩, hDu⟩

/-! ## Unit clauses: the reduction of `lem:mu`(ii) and `lem:unit` -/

section Unit

variable (x : V)

/-- Restriction of a clause to the variables other than `x` (the literal on `x`, if any, is deleted). -/
def restr (C : Clause V) : Clause {v // v ≠ x} := fun v => C v.1

/-- Extension of an assignment of the other variables by `x := a`. -/
def ext (a : Bool) (u : {v // v ≠ x} → Bool) : V → Bool := fun v => if h : v = x then a else u ⟨v, h⟩

lemma len_eq_restr (C : Clause V) : len C = len (restr x C) + if (C x).isSome then 1 else 0 := by
  unfold len restr
  rw [Fintype.sum_eq_add_sum_subtype_ne _ x, add_comm]

lemma fals_ext_iff (a : Bool) (u : {v // v ≠ x} → Bool) (C : Clause V) (hC : C x ≠ some (!a)) :
    Fals (ext x a u) C ↔ Fals u (restr x C) := by
  constructor
  · intro h v c hv
    have := h v.1 c hv
    simpa [ext, v.2] using this
  · intro h v c hv
    by_cases hvx : v = x
    · subst hvx
      simp only [ext, dite_true]
      cases a <;> cases c <;> simp_all
    · simpa [ext, hvx] using h ⟨v, hvx⟩ c hv

lemma ext_restr (u : V → Bool) : ext x (u x) (fun v => u v.1) = u := by
  funext v; by_cases h : v = x <;> simp [ext, h]

variable {M : Finset (Clause V)} {U : Clause V} {b : Bool}

/-- The reduced formula `M' = {C ∖ {¬ℓ} : C ∈ M, C ≠ {ℓ}}`. -/
def red (M : Finset (Clause V)) (U : Clause V) : Finset (Clause {v // v ≠ x}) := (M.erase U).image (restr x)

variable (hM : MU M) (hU : U ∈ M) (hUx : U x = some b) (hU' : ∀ v, v ≠ x → U v = none)
include hM hU hUx hU'

lemma unit_fals_iff (u : V → Bool) : Fals u U ↔ u x = b := by
  constructor
  · intro h; exact h x b hUx
  · intro h v c hv
    by_cases hvx : v = x
    · subst hvx; rw [hUx] at hv; cases hv; exact h
    · rw [hU' v hvx] at hv; cases hv

/-- No other clause contains `ℓ`. -/
lemma unit_no_same {C : Clause V} (hC : C ∈ M) (hCU : C ≠ U) : C x ≠ some b := by
  intro hCx
  obtain ⟨p, hpC, hp⟩ := hM.private hC
  exact hp U hU (Ne.symm hCU) ((unit_fals_iff x hM hU hUx hU' p).2 (hpC x b hCx))

/-- Some clause contains `¬ℓ`. -/
lemma unit_exists_neg : ∃ C ∈ M.erase U, (C x).isSome := by
  by_contra hno
  push_neg at hno
  obtain ⟨p, hpU, hp⟩ := hM.private hU
  obtain ⟨C, hC, hCf⟩ := hM.1 (Function.update p x (!b))
  by_cases hCU : C = U
  · subst hCU
    have := hCf x b hUx
    simp at this
  · have hCx : C x = none := by
      have := hno C (mem_erase.2 ⟨hCU, hC⟩)
      cases h : C x <;> simp_all
    apply hp C hC hCU
    intro v c hv
    have hvx : v ≠ x := by rintro rfl; rw [hCx] at hv; cases hv
    have := hCf v c hv
    rwa [Function.update_of_ne hvx] at this

lemma unit_restr_inj : Set.InjOn (restr x) (M.erase U : Set (Clause V)) := by
  intro C hC D hD hCD
  have hC' := mem_erase.1 hC; have hD' := mem_erase.1 hD
  have hoff : ∀ v, v ≠ x → C v = D v := fun v hv => congrFun hCD ⟨v, hv⟩
  have hCx := unit_no_same x hM hU hUx hU' hC'.2 hC'.1
  have hDx := unit_no_same x hM hU hUx hU' hD'.2 hD'.1
  -- if they differ at `x`, one contains the other, contradicting privacy
  have key : ∀ C D, C ∈ M → D ∈ M → (∀ v, v ≠ x → C v = D v) → C x = none → D x ≠ none → C ≠ D →
      False := by
    intro C D hC hD hoff hCn hDn hne
    obtain ⟨p, hpD, hp⟩ := hM.private hD
    apply hp C hC hne
    intro v c hv
    by_cases hvx : v = x
    · subst hvx; rw [hCn] at hv; cases hv
    · rw [hoff v hvx] at hv; exact hpD v c hv
  by_contra hne
  have : C x ≠ D x := by
    intro hx; apply hne; funext v
    by_cases hvx : v = x
    · subst hvx; exact hx
    · exact hoff v hvx
  cases hc : C x with
  | none =>
    exact key C D hC'.2 hD'.2 hoff hc (by rw [hc] at this; exact this.symm) hne
  | some c =>
    cases hd : D x with
    | none => exact key D C hD'.2 hC'.2 (fun v hv => (hoff v hv).symm) hd (by simp [hc]) (Ne.symm hne)
    | some e =>
      apply this; rw [hc, hd]
      have h1 : c ≠ b := fun h => hCx (by rw [hc, h])
      have h2 : e ≠ b := fun h => hDx (by rw [hd, h])
      congr 1
      cases b <;> cases c <;> cases e <;> simp_all

lemma unit_ne_neg {C : Clause V} (hC : C ∈ M.erase U) : C x ≠ some (!(!b)) := by
  rw [Bool.not_not]
  exact unit_no_same x hM hU hUx hU' (mem_erase.1 hC).2 (mem_erase.1 hC).1

/-- The reduced formula is MU. -/
theorem unit_red_mu : MU (red x M U) := by
  constructor
  · intro u
    obtain ⟨C, hC, hCu⟩ := hM.1 (ext x (!b) u)
    have hCU : C ≠ U := by
      rintro rfl
      have := (unit_fals_iff x hM hU hUx hU' _).1 hCu
      simp [ext] at this
    have hCe : C ∈ M.erase U := mem_erase.2 ⟨hCU, hC⟩
    exact ⟨restr x C, mem_image_of_mem _ hCe,
      (fals_ext_iff x (!b) u C (unit_ne_neg x hM hU hUx hU' hCe)).1 hCu⟩
  · intro C' hC' hun
    obtain ⟨C, hCe, rfl⟩ := mem_image.1 hC'
    have hC := (mem_erase.1 hCe).2
    have hCU := (mem_erase.1 hCe).1
    obtain ⟨p, hpC, hp⟩ := hM.private hC
    have hpx : p x = !b := by
      have : ¬ Fals p U := hp U hU (Ne.symm hCU)
      rw [unit_fals_iff x hM hU hUx hU'] at this
      cases h : p x <;> cases b <;> simp_all
    obtain ⟨D', hD', hD'u⟩ := hun (fun v => p v.1)
    obtain ⟨hD'C, hD'M⟩ := mem_erase.1 hD'
    obtain ⟨D, hDe, rfl⟩ := mem_image.1 hD'M
    have hDC : D ≠ C := by rintro rfl; exact hD'C rfl
    apply hp D (mem_erase.1 hDe).2 hDC
    have := (fals_ext_iff x (!b) (fun v => p v.1) D (unit_ne_neg x hM hU hUx hU' hDe)).2 hD'u
    rwa [← hpx, ext_restr] at this

/-- The slack identity: `∑_M (d-|C|) ≤ (d-2) + ∑_{M'} (d-|C'|)`. -/
theorem unit_red_slack (d : ℤ) : zslack d M ≤ (d - 2) + zslack d (red x M U) := by
  have hlenU : len U = 1 := by
    rw [len_eq_restr x U]
    have : len (restr x U) = 0 := (len_eq_zero_iff _).2 (by funext v; exact hU' v.1 v.2)
    simp [this, hUx]
  unfold zslack red
  rw [← Finset.add_sum_erase M _ hU, Finset.sum_image (unit_restr_inj x hM hU hUx hU'), hlenU]
  have hsplit : ∀ C ∈ M.erase U, (d - (len C : ℤ)) =
      (d - (len (restr x C) : ℤ)) - (if (C x).isSome then 1 else 0) := by
    intro C _; rw [len_eq_restr x C]; split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
  obtain ⟨C0, hC0, hC0x⟩ := unit_exists_neg x hM hU hUx hU'
  have hk : (1 : ℤ) ≤ ∑ C ∈ M.erase U, (if (C x).isSome then (1 : ℤ) else 0) := by
    calc (1 : ℤ) = if (C0 x).isSome then 1 else 0 := by simp [hC0x]
      _ ≤ _ := Finset.single_le_sum (f := fun C => if (C x).isSome then (1 : ℤ) else 0)
          (fun C _ => by split_ifs <;> norm_num) hC0
  push_cast
  linarith

lemma unit_red_len (C' : Clause {v // v ≠ x}) (hC' : C' ∈ red x M U) :
    ∃ C ∈ M, len C' ≤ len C := by
  obtain ⟨C, hC, rfl⟩ := mem_image.1 hC'
  exact ⟨C, (mem_erase.1 hC).2, by rw [len_eq_restr x C]; omega⟩

end Unit

end OrIn3CNF

/-! ════════════════ part P2 ════════════════ -/
namespace OrIn3CNF

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma card_ne (x : V) : Fintype.card {v // v ≠ x} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

lemma len_eq_one_iff (C : Clause V) : len C = 1 ↔ ∃ x b, C x = some b ∧ ∀ v, v ≠ x → C v = none := by
  unfold len
  rw [← Finset.card_filter, Finset.card_eq_one]
  constructor
  · rintro ⟨x, hx⟩
    have hxm : x ∈ univ.filter fun v => (C v).isSome := by rw [hx]; exact mem_singleton_self x
    simp only [mem_filter, mem_univ, true_and] at hxm
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hxm
    refine ⟨x, b, hb, fun v hv => ?_⟩
    by_contra hne
    have : v ∈ univ.filter fun v => (C v).isSome := by
      simp only [mem_filter, mem_univ, true_and]; cases h : C v <;> simp_all
    rw [hx, mem_singleton] at this; exact hv this
  · rintro ⟨x, b, hb, hv⟩
    refine ⟨x, ?_⟩
    ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h; by_contra hne; rw [hv v hne] at h; simp at h
    · rintro rfl; simp [hb]

/-- **`lem:mu`(ii)**: if `M` is MU then `∑_{C∈M} (2-|C|) ≤ 2`. -/
theorem mu_two_slack : ∀ (n : ℕ) (V : Type*) [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ M : Finset (Clause V), MU M → zslack 2 M ≤ 2 := by
  intro n
  induction n with
  | zero =>
    intro V _ _ hV M hM
    obtain ⟨C, hC⟩ := hM.nonempty
    have : C = bot := (len_eq_zero_iff C).1 (by have := len_le_card C; omega)
    subst this
    rw [mu_bot hM hC]; simp [zslack, (len_eq_zero_iff (bot : Clause V)).2 rfl]
  | succ n ih =>
    intro V _ _ hV M hM
    by_cases hb : (bot : Clause V) ∈ M
    · rw [mu_bot hM hb]; simp [zslack, (len_eq_zero_iff (bot : Clause V)).2 rfl]
    by_cases hu : ∃ U ∈ M, len U = 1
    · obtain ⟨U, hU, hU1⟩ := hu
      obtain ⟨x, b, hUx, hU'⟩ := (len_eq_one_iff U).1 hU1
      have h1 := unit_red_slack x hM hU hUx hU' 2
      have h2 := ih {v // v ≠ x} (by rw [card_ne]; omega)
        _ (unit_red_mu x hM hU hUx hU')
      linarith
    · push_neg at hu
      unfold zslack
      calc ∑ C ∈ M, ((2 : ℤ) - len C) ≤ ∑ C ∈ M, (0 : ℤ) := by
            apply Finset.sum_le_sum
            intro C hC
            have h0 : len C ≠ 0 := fun h => hb ((len_eq_zero_iff C).1 h ▸ hC)
            have := hu C hC
            have : 2 ≤ len C := by omega
            have : (2 : ℤ) ≤ len C := by exact_mod_cast this
            linarith
        _ ≤ 2 := by simp

/-! ## The slack function `W_d(h)` -/

/-- Slack in `ℕ` (truncated subtraction; equals `zslack` when every clause has length `≤ d`). -/
def nslack (d : ℕ) (M : Finset (Clause V)) : ℕ := ∑ C ∈ M, (d - len C)

lemma nslack_eq (d : ℕ) (M : Finset (Clause V)) (hd : ∀ C ∈ M, len C ≤ d) :
    ((nslack d M : ℕ) : ℤ) = zslack d M := by
  unfold nslack zslack; push_cast
  apply Finset.sum_congr rfl; intro C hC; rw [Nat.cast_sub (hd C hC)]

/-- The admissible formulas: MU on `V`, clauses of length at most `d`. -/
def Adm (d : ℕ) (M : Finset (Clause V)) : Prop := MU M ∧ ∀ C ∈ M, len C ≤ d

open Classical in
/-- `W_d(h) = max { ∑_{C∈M} (d-|C|) : M MU on y₁,…,y_h, |C| ≤ d }`. -/
noncomputable def W (d h : ℕ) : ℕ :=
  ((univ : Finset (Finset (Clause (Fin h)))).filter (Adm d)).sup (nslack d)

section Transport

variable {V₂ : Type*} [Fintype V₂] [DecidableEq V₂] (e : V ≃ V₂)

def trC (C : Clause V) : Clause V₂ := fun w => C (e.symm w)

lemma trC_inj : Function.Injective (trC e : Clause V → Clause V₂) := by
  intro C D h; funext v; simpa [trC] using congrFun h (e v)

lemma len_trC (C : Clause V) : len (trC e C) = len C := by
  unfold len trC
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

lemma fals_trC (u : V → Bool) (C : Clause V) : Fals (fun w => u (e.symm w)) (trC e C) ↔ Fals u C := by
  constructor
  · intro h v b hv; simpa using h (e v) b (by simpa [trC] using hv)
  · intro h w b hw; exact h _ b hw

def trM (M : Finset (Clause V)) : Finset (Clause V₂) := M.map ⟨trC e, trC_inj e⟩

lemma fals_trC' (u : V₂ → Bool) (C : Clause V) : Fals u (trC e C) ↔ Fals (fun v => u (e v)) C := by
  have := fals_trC e (fun v => u (e v)) C
  simp only [Equiv.apply_symm_apply] at this
  exact this

lemma unsat_trM (M : Finset (Clause V)) : Unsat (trM e M) ↔ Unsat M := by
  constructor
  · intro h u
    obtain ⟨C', hC', hu⟩ := h (fun w => u (e.symm w))
    obtain ⟨C, hC, rfl⟩ := mem_map.1 hC'
    exact ⟨C, hC, (fals_trC e u C).1 hu⟩
  · intro h u
    obtain ⟨C, hC, hu⟩ := h (fun v => u (e v))
    exact ⟨trC e C, mem_map_of_mem _ hC, (fals_trC' e u C).2 hu⟩

lemma mu_trM (M : Finset (Clause V)) (hM : MU M) : MU (trM e M) := by
  refine ⟨(unsat_trM e M).2 hM.1, fun C' hC' hun => ?_⟩
  obtain ⟨C, hC, rfl⟩ := mem_map.1 hC'
  apply hM.2 C hC
  have : (trM e M).erase (trC e C) = trM e (M.erase C) := by
    unfold trM; rw [Finset.map_erase]; rfl
  erw [this, unsat_trM] at hun; exact hun

lemma nslack_trM (d : ℕ) (M : Finset (Clause V)) : nslack d (trM e M) = nslack d M := by
  unfold nslack trM; rw [Finset.sum_map]; simp [len_trC]

end Transport

/-- Every admissible formula on `h` variables has slack at most `W_d(h)`. -/
theorem nslack_le_W (d : ℕ) {M : Finset (Clause V)} (hM : Adm d M) : nslack d M ≤ W d (Fintype.card V) := by
  classical
  let e := Fintype.equivFin V
  have h1 : Adm d (trM e M) := ⟨mu_trM e M hM.1, by
    intro C' hC'; obtain ⟨C, hC, rfl⟩ := mem_map.1 hC'; simpa [len_trC] using hM.2 C hC⟩
  rw [← nslack_trM e d M]
  unfold W
  convert Finset.le_sup (f := nslack d) (mem_filter.2 ⟨mem_univ _, h1⟩)

/-- `W_d(h) ≤ k` as soon as every admissible formula on `h` variables has slack at most `k`. -/
theorem W_le (d h k : ℕ) (H : ∀ M : Finset (Clause (Fin h)), Adm d M → nslack d M ≤ k) : W d h ≤ k := by
  classical
  unfold W
  apply Finset.sup_le
  intro M hM
  convert H M (mem_filter.1 hM).2

lemma adm_bot (d h : ℕ) : Adm d ({bot} : Finset (Clause (Fin h))) := by
  refine ⟨⟨fun u => ⟨bot, mem_singleton_self _, fals_bot u⟩, ?_⟩, ?_⟩
  · intro C hC hun
    rw [mem_singleton] at hC; subst hC
    obtain ⟨D, hD, -⟩ := hun (fun _ => true)
    simp at hD
  · intro C hC; rw [mem_singleton] at hC; subst hC; rw [(len_eq_zero_iff _).2 rfl]; omega

/-- `W_d(h)` is attained. -/
theorem W_attained (d h : ℕ) : ∃ M : Finset (Clause (Fin h)), Adm d M ∧ nslack d M = W d h := by
  classical
  have hne : ((univ : Finset (Finset (Clause (Fin h)))).filter (Adm d)).Nonempty :=
    ⟨{bot}, mem_filter.2 ⟨mem_univ _, adm_bot d h⟩⟩
  obtain ⟨M, hM, hMeq⟩ := Finset.exists_mem_eq_sup _ hne (nslack d)
  refine ⟨M, (mem_filter.1 hM).2, ?_⟩
  unfold W; rw [hMeq]

/-- **`lem:unit`**: if an MU formula on `h ≥ 1` variables with clauses of length at most `3` contains a unit clause,
its slack is at most `1 + W₃(h-1)`. -/
theorem lem_unit {M : Finset (Clause V)} (hM : Adm 3 M) (hu : ∃ U ∈ M, len U = 1) :
    nslack 3 M ≤ 1 + W 3 (Fintype.card V - 1) := by
  obtain ⟨U, hU, hU1⟩ := hu
  obtain ⟨x, b, hUx, hU'⟩ := (len_eq_one_iff U).1 hU1
  have h1 := unit_red_slack x hM.1 hU hUx hU' 3
  have hadm : Adm 3 (red x M U) := ⟨unit_red_mu x hM.1 hU hUx hU', fun C' hC' => by
    obtain ⟨C, hC, hle⟩ := unit_red_len x hM.1 hU hUx hU' C' hC'; exact hle.trans (hM.2 C hC)⟩
  have h2 := nslack_le_W 3 hadm
  rw [card_ne] at h2
  have e1 := nslack_eq 3 M hM.2
  have e2 := nslack_eq 3 _ hadm.2
  push_cast at e1 e2
  have : (nslack 3 M : ℤ) ≤ 1 + W 3 (Fintype.card V - 1) := by
    rw [e1]; have : (nslack 3 (red x M U) : ℤ) ≤ W 3 (Fintype.card V - 1) := by exact_mod_cast h2
    linarith
  exact_mod_cast this

/-- Second sentence of **`lem:unit`**: without empty and unit clauses, the slack is the number of binary clauses. -/
theorem slack_eq_binary {M : Finset (Clause V)} (hM : ∀ C ∈ M, 2 ≤ len C ∧ len C ≤ 3) :
    nslack 3 M = (M.filter fun C => len C = 2).card := by
  unfold nslack
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro C hC; have := hM C hC
  split_ifs with h <;> omega

end OrIn3CNF

/-! ════════════════ part P3 ════════════════ -/
namespace OrIn3CNF

/-- The Bollobás weight `1 / C(a+b, b)`. -/
def bw (a b : ℕ) : ℚ := 1 / ((a + b).choose b : ℚ)

lemma bw_step (a b : ℕ) : ((b + 1 : ℕ) : ℚ) * bw a b = ((a + b + 1 : ℕ) : ℚ) * bw a (b + 1) := by
  have h := Nat.add_one_mul_choose_eq (a + b) b
  have h1 : ((a + b).choose b : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h2 : ((a + (b + 1)).choose (b + 1) : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  unfold bw
  rw [show a + (b + 1) = a + b + 1 by ring] at h2 ⊢
  field_simp
  have : ((a + b + 1 : ℕ) : ℚ) * ((a + b).choose b : ℚ) = ((a + b + 1).choose (b + 1) : ℚ) * ((b + 1 : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at this ⊢
  linarith

/-- **Bollobás's set-pairs inequality** (non-uniform version): if `A_k ∩ B_k = ∅` and `A_k ∩ B_l ≠ ∅` for `k ≠ l`,
then `∑_k 1 / C(|A_k|+|B_k|, |B_k|) ≤ 1`. -/
theorem bollobas_pairs {α ι : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (S : Finset α), S.card = n → ∀ (K : Finset ι) (A B : ι → Finset α),
    (∀ k ∈ K, A k ⊆ S ∧ B k ⊆ S) → (∀ k ∈ K, Disjoint (A k) (B k)) →
    (∀ k ∈ K, ∀ l ∈ K, k ≠ l → (A k ∩ B l).Nonempty) →
    ∑ k ∈ K, bw (A k).card (B k).card ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS K A B hsub hdisj hcross
  -- a pair with `B_k = ∅` is alone
  by_cases hB0 : ∃ k ∈ K, B k = ∅
  · obtain ⟨k, hk, hBk⟩ := hB0
    have hK : K = {k} := by
      ext l; simp only [mem_singleton]
      constructor
      · intro hl; by_contra hne
        obtain ⟨y, hy⟩ := hcross l hl k hk hne
        rw [hBk] at hy; simp at hy
      · rintro rfl; exact hk
    rw [hK, sum_singleton, hBk]; simp [bw]
  push_neg at hB0
  by_cases hKe : K = ∅
  · rw [hKe]; simp
  obtain ⟨k0, hk0⟩ := Finset.nonempty_iff_ne_empty.2 hKe
  have hSpos : 0 < S.card := by
    obtain ⟨y, hy⟩ := hB0 k0 hk0
    exact card_pos.2 ⟨y, (hsub k0 hk0).2 hy⟩
  -- induction hypothesis for every `x ∈ S`
  have hx : ∀ x ∈ S, ∑ k ∈ K.filter (fun k => x ∉ A k), bw (A k).card ((B k).erase x).card ≤ 1 := by
    intro x hxS
    apply ih (S.erase x).card (by rw [card_erase_of_mem hxS]; omega) (S.erase x) rfl
    · intro k hk
      obtain ⟨hk, hxA⟩ := mem_filter.1 hk
      refine ⟨fun y hy => mem_erase.2 ⟨fun h => hxA (h ▸ hy), (hsub k hk).1 hy⟩, ?_⟩
      exact erase_subset_erase x (hsub k hk).2
    · intro k hk
      exact (hdisj k (mem_filter.1 hk).1).mono_right (erase_subset x _)
    · intro k hk l hl hkl
      obtain ⟨hk, hxA⟩ := mem_filter.1 hk
      obtain ⟨y, hy⟩ := hcross k hk l (mem_filter.1 hl).1 hkl
      obtain ⟨hyA, hyB⟩ := mem_inter.1 hy
      exact ⟨y, mem_inter.2 ⟨hyA, mem_erase.2 ⟨fun h => hxA (h ▸ hyA), hyB⟩⟩⟩
  have hsum := Finset.sum_le_sum hx
  rw [sum_const, nsmul_eq_mul, mul_one] at hsum
  -- exchange the sums
  have hexch : ∑ x ∈ S, ∑ k ∈ K.filter (fun k => x ∉ A k), bw (A k).card ((B k).erase x).card =
      ∑ k ∈ K, ∑ x ∈ S \ A k, bw (A k).card ((B k).erase x).card := by
    apply Finset.sum_comm'
    intro x k
    simp only [mem_filter, mem_sdiff]
    tauto
  -- the inner sum is `|S| · w_k`
  have hinner : ∀ k ∈ K, ∑ x ∈ S \ A k, bw (A k).card ((B k).erase x).card =
      (S.card : ℚ) * bw (A k).card (B k).card := by
    intro k hk
    obtain ⟨b, hb⟩ : ∃ b, (B k).card = b + 1 := by
      have := card_pos.2 (hB0 k hk); exact ⟨_, (Nat.succ_pred_eq_of_pos this).symm⟩
    have hfun : ∀ x ∈ S \ A k, bw (A k).card ((B k).erase x).card =
        if x ∈ B k then bw (A k).card b else bw (A k).card (b + 1) := by
      intro x _
      split_ifs with h
      · rw [card_erase_of_mem h, hb]; rfl
      · rw [erase_eq_of_notMem h, hb]
    rw [sum_congr rfl hfun, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hf1 : (S \ A k).filter (fun x => x ∈ B k) = B k := by
      ext x; simp only [mem_filter, mem_sdiff]
      constructor
      · tauto
      · intro hxB
        exact ⟨⟨(hsub k hk).2 hxB, fun hxA => (disjoint_left.1 (hdisj k hk)) hxA hxB⟩, hxB⟩
    have hf2 : ((S \ A k).filter (fun x => x ∉ B k)).card = S.card - (A k).card - (b + 1) := by
      have := card_filter_add_card_filter_not (s := S \ A k) (fun x => x ∈ B k)
      rw [hf1, hb, card_sdiff_of_subset (hsub k hk).1] at this
      omega
    rw [hf1, hf2, hb]
    have hle : (A k).card + (b + 1) ≤ S.card := by
      rw [← hb, ← card_union_of_disjoint (hdisj k hk)]
      exact card_le_card (union_subset (hsub k hk).1 (hsub k hk).2)
    have := bw_step (A k).card b
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast at this ⊢
    linarith
  rw [hexch, sum_congr rfl hinner, ← mul_sum] at hsum
  have hSq : (0 : ℚ) < S.card := by exact_mod_cast hSpos
  by_contra hcon
  push_neg at hcon
  nlinarith

end OrIn3CNF

/-! ════════════════ part P4 ════════════════ -/
namespace OrIn3CNF

/-- The weight `c_h(b) = 2^{-h} ∑_{j=b}^{h} C(h,j) / C(h,b)` of `lem:bollobas`. -/
def c (h b : ℕ) : ℚ := (∑ j ∈ Icc b h, (h.choose j : ℚ)) / 2 ^ h / h.choose b

variable {V : Type*} [Fintype V] [DecidableEq V]

instance instDecFals (u : V → Bool) (C : Clause V) : Decidable (Fals u C) := by unfold Fals; infer_instance

/-- The variables of a clause. -/
def vars (C : Clause V) : Finset V := univ.filter fun v => (C v).isSome

lemma card_vars (C : Clause V) : (vars C).card = len C := by
  unfold vars len; rw [card_filter]

/-- The averaging identity: `∑_{u ∈ Q_C} 1 / C(d(u,p)+b, b) = ∑_{j=b}^{h} C(h,j)/C(h,b)` for `p ∈ Q_C`. -/
lemma cube_sum (C : Clause V) (p : V → Bool) (hp : Fals p C) :
    ∑ u ∈ univ.filter (fun u => Fals u C), bw (univ.filter fun i => u i ≠ p i).card (len C) =
      (∑ j ∈ Icc (len C) (Fintype.card V), ((Fintype.card V).choose j : ℚ)) /
        (Fintype.card V).choose (len C) := by
  set h := Fintype.card V
  set b := len C
  let F : Finset V := univ.filter fun i => C i = none
  have hF : F.card = h - b := by
    have := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun i => C i = none)
    rw [card_univ] at this
    have h2 : (univ.filter fun i => ¬ C i = none).card = b := by
      rw [show b = (vars C).card from (card_vars C).symm]; congr 1; ext i; simp [vars, Option.isSome_iff_ne_none]
    change F.card + _ = h at this
    omega
  have hbh : b ≤ h := len_le_card C
  -- bijection with the subsets of the free variables
  rw [Finset.sum_nbij' (t := F.powerset) (g := fun T => bw T.card b)
    (fun u => univ.filter fun i => u i ≠ p i) (fun T v => if v ∈ T then !p v else p v)]
  · rw [sum_powerset_apply_card (fun a => bw a b), hF]
    rw [show Icc b h = Ico b (h + 1) by rfl, sum_Ico_eq_sum_range, div_eq_mul_inv, sum_mul,
      show h + 1 - b = h - b + 1 by omega]
    apply sum_congr rfl
    intro a ha
    rw [mem_range] at ha
    rw [nsmul_eq_mul]
    unfold bw
    have hc := Nat.choose_mul (n := h) (k := a + b) (s := b) (by omega)
    rw [show a + b - b = a by omega] at hc
    have h1 : ((a + b).choose b : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have h2 : (h.choose b : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hbh).ne'
    rw [show b + a = a + b by ring]
    field_simp
    have : ((h.choose (a + b) : ℕ) : ℚ) * ((a + b).choose b : ℕ) = (h.choose b : ℕ) * ((h - b).choose a : ℕ) := by
      exact_mod_cast hc
    linarith
  · intro u hu
    rw [mem_filter] at hu
    rw [mem_powerset]
    intro i hi
    simp only [F, mem_filter, mem_univ, true_and] at hi ⊢
    by_contra hne
    obtain ⟨c0, hc0⟩ := Option.ne_none_iff_exists'.1 hne
    exact hi ((hu.2 i c0 hc0).trans (hp i c0 hc0).symm)
  · intro T hT
    rw [mem_powerset] at hT
    rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
    intro v c0 hv
    have : v ∉ T := fun hvT => by
      have := hT hvT; simp only [F, mem_filter, mem_univ, true_and] at this; rw [this] at hv; cases hv
    simp only [this, if_false]; exact hp v c0 hv
  · intro u _; funext v
    cases hu : u v <;> cases hpv : p v <;> simp [hu, hpv]
  · intro T _; ext v; by_cases h : v ∈ T <;> simp [h]
  · intro u _; rfl

/-- **`lem:bollobas`** (set pairs on the cube): if every clause of `M` has a private point, then
`∑_{C∈M} c_h(|C|) ≤ 1`, where `h` is the number of variables. -/
theorem lem_bollobas (M : Finset (Clause V)) (hpriv : ∀ C ∈ M, ∃ p, IsPrivate M C p) :
    ∑ C ∈ M, c (Fintype.card V) (len C) ≤ 1 := by
  classical
  choose! p hp using hpriv
  set h := Fintype.card V
  -- pointwise Bollobás
  have hpt : ∀ u : V → Bool,
      ∑ C ∈ M.filter (fun C => Fals u C), bw (univ.filter fun i => u i ≠ p C i).card (len C) ≤ 1 := by
    intro u
    have := bollobas_pairs (univ : Finset V).card univ rfl (M.filter fun C => Fals u C)
      (fun C => univ.filter fun i => u i ≠ p C i) vars
      (fun C _ => ⟨subset_univ _, subset_univ _⟩)
      (by
        intro C hC
        obtain ⟨hC, huC⟩ := mem_filter.1 hC
        rw [disjoint_left]
        intro i hi hi'
        simp only [vars, mem_filter, mem_univ, true_and] at hi hi'
        obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.1 hi'
        exact hi ((huC i c0 hc0).trans ((hp C hC).1 i c0 hc0).symm))
      (by
        intro C hC D hD hCD
        obtain ⟨hC, huC⟩ := mem_filter.1 hC
        obtain ⟨hD, huD⟩ := mem_filter.1 hD
        have hnot := (hp C hC).2 D hD (Ne.symm hCD)
        simp only [Fals, not_forall] at hnot
        obtain ⟨i, c0, hi, hne⟩ := hnot
        refine ⟨i, mem_inter.2 ⟨?_, ?_⟩⟩
        · simp only [mem_filter, mem_univ, true_and]; rw [huD i c0 hi]; exact Ne.symm hne
        · simp [vars, hi])
    simpa [card_vars] using this
  have htot := Finset.sum_le_sum (s := (univ : Finset (V → Bool))) (fun u _ => hpt u)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_one] at htot
  -- exchange the sums
  have hexch : ∑ u : V → Bool, ∑ C ∈ M.filter (fun C => Fals u C),
      bw (univ.filter fun i => u i ≠ p C i).card (len C) =
      ∑ C ∈ M, ∑ u ∈ univ.filter (fun u => Fals u C), bw (univ.filter fun i => u i ≠ p C i).card (len C) := by
    apply Finset.sum_comm'
    intro u C; simp only [mem_filter, mem_univ, true_and]; tauto
  rw [hexch, sum_congr rfl (fun C hC => cube_sum C (p C) (hp C hC).1)] at htot
  have h2 : (0 : ℚ) < 2 ^ h := by positivity
  unfold c
  have : ∑ C ∈ M, (∑ j ∈ Icc (len C) h, (h.choose j : ℚ)) / 2 ^ h / (h.choose (len C) : ℚ) =
      (∑ C ∈ M, (∑ j ∈ Icc (len C) h, (h.choose j : ℚ)) / (h.choose (len C) : ℚ)) / 2 ^ h := by
    rw [sum_div]; apply sum_congr rfl; intro C _; ring
  rw [this, div_le_one h2]
  simpa using htot
end OrIn3CNF

/-! ════════════════ part P5 ════════════════ -/
namespace OrIn3CNF

lemma sum_Icc_choose (h b : ℕ) (hb : b ≤ h + 1) :
    ∑ j ∈ Icc b h, (h.choose j : ℚ) = 2 ^ h - ∑ j ∈ range b, (h.choose j : ℚ) := by
  have h1 := Finset.sum_range_add_sum_Ico (fun j => (h.choose j : ℚ)) hb
  have h2 : ∑ j ∈ range (h + 1), (h.choose j : ℚ) = 2 ^ h := by exact_mod_cast Nat.sum_range_choose h
  rw [show Icc b h = Ico b (h + 1) by rfl]
  linarith

lemma c_zero (h : ℕ) : c h 0 = 1 := by
  unfold c; rw [sum_Icc_choose h 0 (by omega)]; simp

lemma c_one (h : ℕ) (hh : 1 ≤ h) : c h 1 = (2 ^ h - 1) / 2 ^ h / h := by
  unfold c; rw [sum_Icc_choose h 1 (by omega)]; simp

lemma c_two (h : ℕ) (hh : 2 ≤ h) : c h 2 = (2 ^ h - 1 - h) / 2 ^ h / h.choose 2 := by
  unfold c; rw [sum_Icc_choose h 2 (by omega)]; simp [sum_range_succ]; ring

lemma c_pos (h b : ℕ) (hb : b ≤ h) : 0 < c h b := by
  unfold c
  apply div_pos (div_pos _ (by positivity)) (by exact_mod_cast Nat.choose_pos hb)
  apply sum_pos (fun j hj => by exact_mod_cast Nat.choose_pos (mem_Icc.1 hj).2) ⟨b, mem_Icc.2 ⟨le_rfl, hb⟩⟩

lemma c_nonneg (h b : ℕ) : 0 ≤ c h b := by
  unfold c; positivity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`cor:Wbound`**, general form: if `d - b ≤ λ c_h(b)` for every `0 ≤ b ≤ min(h, d-1)`, then every admissible
formula on `h` variables has slack at most `λ`. -/
theorem slack_le_of_weights (d : ℕ) (hd : 1 ≤ d) {M : Finset (Clause V)} (hM : Adm d M) (lam : ℚ)
    (hlam : ∀ b, b ≤ Fintype.card V → b + 1 ≤ d → ((d : ℚ) - b) ≤ lam * c (Fintype.card V) b) :
    (nslack d M : ℚ) ≤ lam := by
  set h := Fintype.card V
  have hlam0 : 0 ≤ lam := by
    have h0 := hlam 0 (Nat.zero_le _) (by omega)
    rw [c_zero] at h0; have h1 : (0 : ℚ) ≤ d := by positivity
    simp at h0; linarith
  have hB := lem_bollobas M (fun C hC => hM.1.private hC)
  have hterm : ∀ C ∈ M, (((d - len C : ℕ)) : ℚ) ≤ lam * c h (len C) := by
    intro C hC
    have hle := hM.2 C hC
    rcases Nat.lt_or_ge (len C) d with hlt | hge
    · rw [Nat.cast_sub hle]; exact hlam _ (len_le_card C) (by omega)
    · rw [show d - len C = 0 by omega]; simp only [Nat.cast_zero]
      exact mul_nonneg hlam0 (c_nonneg _ _)
  unfold nslack; push_cast
  calc (∑ C ∈ M, (((d - len C : ℕ)) : ℚ)) ≤ ∑ C ∈ M, lam * c h (len C) := sum_le_sum hterm
    _ = lam * ∑ C ∈ M, c h (len C) := by rw [mul_sum]
    _ ≤ lam * 1 := mul_le_mul_of_nonneg_left hB hlam0
    _ = lam := mul_one _

/-- **`cor:Wbound`**: `W_d(h) ≤ ⌊λ⌋` for every `λ` with `d - b ≤ λ c_h(b)` for all `0 ≤ b ≤ min(h, d-1)` (in
particular for `λ = max_b (d-b)/c_h(b)`). -/
theorem cor_Wbound (d h : ℕ) (hd : 1 ≤ d) (lam : ℚ) (hlam : ∀ b, b ≤ h → b + 1 ≤ d → ((d : ℚ) - b) ≤ lam * c h b) :
    W d h ≤ ⌊lam⌋₊ := by
  apply W_le
  intro M hM
  apply Nat.le_floor
  have := slack_le_of_weights d hd hM lam (by simpa using hlam)
  simpa using this

/-- The maximum of `cor:Wbound` for `d = 3`, written as in the paper. -/
noncomputable def lam3 (h : ℕ) : ℚ := max 3 (max (2 / c h 1) (1 / c h 2))

theorem W3_le_floor_lam3 (h : ℕ) (hh : 2 ≤ h) : W 3 h ≤ ⌊lam3 h⌋₊ := by
  apply cor_Wbound 3 h (by norm_num)
  intro b hb hb3
  have hb2 : b ≤ 2 := by omega
  have hc := c_pos h b hb
  unfold lam3
  interval_cases b
  · rw [c_zero]; norm_num
  · have : ((3 : ℕ) : ℚ) - (1 : ℕ) = 2 / c h 1 * c h 1 := by field_simp; norm_num
    rw [this]; gcongr; exact le_trans (le_max_left _ _) (le_max_right _ _)
  · have : ((3 : ℕ) : ℚ) - (2 : ℕ) = 1 / c h 2 * c h 2 := by field_simp; norm_num
    rw [this]; gcongr; exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem cor_Wbound_ineq (h : ℕ) (hh : 9 ≤ h) : (h.choose 2 + 1) * (h + 1) < 2 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    have hc : (h + 1).choose 2 = h.choose 2 + h := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    have hC : h + 1 ≤ h.choose 2 := by
      have h2 : h.choose 2 * 2 = h * (h - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self h).two_dvd
      obtain ⟨k, rfl⟩ : ∃ k, h = k + 9 := ⟨h - 9, by omega⟩
      have : (k + 9) - 1 = k + 8 := by omega
      rw [this] at h2
      nlinarith
    rw [hc, pow_succ]
    nlinarith

lemma four_h_le_choose (h : ℕ) (hh : 9 ≤ h) : 4 * h ≤ h.choose 2 := by
  have h2 : h.choose 2 * 2 = h * (h - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self h).two_dvd
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 9 := ⟨h - 9, by omega⟩
  have : (k + 9) - 1 = k + 8 := by omega
  rw [this] at h2
  nlinarith

/-- **`cor:Wbound`** for `d = 3`, `h ≥ 9`: `W₃(h) ≤ C(h,2)`. -/
theorem W3_le_choose_of_ge_nine (h : ℕ) (hh : 9 ≤ h) : W 3 h ≤ h.choose 2 := by
  have hW := W3_le_floor_lam3 h (by omega)
  have hlt : lam3 h < (h.choose 2 + 1 : ℕ) := by
    have hpow : ((h.choose 2 + 1) * (h + 1) : ℕ) < 2 ^ h := cor_Wbound_ineq h hh
    have h4 := four_h_le_choose h hh
    have hC : (0 : ℚ) < h.choose 2 := by exact_mod_cast Nat.choose_pos (by omega)
    have hh0 : (9 : ℚ) ≤ h := by exact_mod_cast hh
    have hP : ((h.choose 2 : ℚ) + 1) * (h + 1) < 2 ^ h := by exact_mod_cast hpow
    have h4' : (4 : ℚ) * h ≤ h.choose 2 := by exact_mod_cast h4
    have h2pow : (512 : ℚ) ≤ 2 ^ h := by
      have : (2 : ℚ) ^ 9 ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) hh
      norm_num at this; exact this
    unfold lam3
    push_cast
    refine max_lt (by linarith) (max_lt ?_ ?_)
    · rw [c_one h (by omega), div_lt_iff₀ (by
        apply div_pos (div_pos (by linarith) (by positivity)) (by linarith))]
      rw [div_div, mul_div_assoc', lt_div_iff₀ (by positivity)]
      nlinarith
    · rw [c_two h (by omega), div_lt_iff₀ (by
        apply div_pos (div_pos (by nlinarith) (by positivity)) hC)]
      rw [div_div, mul_div_assoc', lt_div_iff₀ (by positivity)]
      nlinarith
  have := (Nat.floor_lt (by unfold lam3; positivity)).2 hlt
  omega

/-- **`cor:Wbound`** for `d = 3`: the numerical bounds for small `h`. -/
theorem W3_le_small (h : ℕ) (hh : h ≤ 8) :
    W 3 h ≤ (if h ≤ 6 then 16 else if h = 7 then 22 else 29) := by
  apply le_trans (cor_Wbound 3 h (by norm_num) (if h ≤ 6 then 337 / 20 else if h = 7 then 112 / 5 else 7168 / 247) _)
  · interval_cases h <;> norm_num [Nat.floor_div_eq_div]
  · intro b hb hb3
    have hb2 : b ≤ 2 := by omega
    interval_cases h <;> interval_cases b <;> norm_num [c_zero, c_one, c_two, Nat.choose]

theorem W3_le_29 (h : ℕ) (hh : h ≤ 8) : W 3 h ≤ 29 := by
  have := W3_le_small h hh; split_ifs at this <;> omega

theorem W3_le_16 (h : ℕ) (hh : h ≤ 6) : W 3 h ≤ 16 := by
  have := W3_le_small h (by omega); simp [hh] at this; exact this

theorem W3_seven_le_22 : W 3 7 ≤ 22 := by
  have := W3_le_small 7 (by omega); simpa using this

end OrIn3CNF

/-! ════════════════ part P6 ════════════════ -/
namespace OrIn3CNF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Literals and the implication graph -/

/-- A literal `(v, s)`, true at `u` iff `u v = s`. -/
abbrev Lit (V : Type*) := V × Bool

def lneg (l : Lit V) : Lit V := (l.1, !l.2)

@[simp] lemma lneg_lneg (l : Lit V) : lneg (lneg l) = l := by simp [lneg]

lemma lneg_ne (l : Lit V) : lneg l ≠ l := by
  intro h; have := congrArg Prod.snd h; simp [lneg] at this

def Tr (u : V → Bool) (l : Lit V) : Prop := u l.1 = l.2

lemma tr_lneg (u : V → Bool) (l : Lit V) : Tr u (lneg l) ↔ ¬ Tr u l := by
  unfold Tr lneg; cases u l.1 <;> cases l.2 <;> simp

/-- `C` contains the literal `l`. -/
def Cont (C : Clause V) (l : Lit V) : Prop := C l.1 = some (!l.2)

/-- `u` satisfies `C` iff it makes some literal of `C` true. -/
lemma not_fals_iff (u : V → Bool) (C : Clause V) : ¬ Fals u C ↔ ∃ l, Cont C l ∧ Tr u l := by
  unfold Fals Cont Tr
  constructor
  · intro h; push_neg at h
    obtain ⟨v, b, hv, hne⟩ := h
    refine ⟨(v, !b), by simpa using hv, ?_⟩
    simp only; cases hu : u v <;> cases b <;> simp_all
  · rintro ⟨⟨v, s⟩, hc, ht⟩ hf
    have := hf v _ hc
    simp only at ht this; rw [ht] at this; cases s <;> simp at this

/-- The implication graph: an edge `l → m` for every clause whose literals are `¬l` and `m` (a unit clause `{m}`
gives the edge `¬m → m`). -/
def Edge (M : Finset (Clause V)) (l m : Lit V) : Prop :=
  ∃ C ∈ M, Cont C (lneg l) ∧ Cont C m ∧ ∀ v t, C v = some t → (v, !t) = lneg l ∨ (v, !t) = m

lemma edge_mono {S M : Finset (Clause V)} (h : S ⊆ M) {l m : Lit V} (e : Edge S l m) : Edge M l m := by
  obtain ⟨C, hC, h1⟩ := e; exact ⟨C, h hC, h1⟩

lemma edge_contra {M : Finset (Clause V)} {l m : Lit V} (e : Edge M l m) : Edge M (lneg m) (lneg l) := by
  obtain ⟨C, hC, h1, h2, h3⟩ := e
  refine ⟨C, hC, by simpa using h2, h1, fun v t hv => ?_⟩
  rcases h3 v t hv with h | h
  · right; exact h
  · left; simp [h]

/-- Soundness of an edge. -/
lemma edge_sound {M : Finset (Clause V)} {u : V → Bool} (hu : ∀ C ∈ M, ¬ Fals u C) {l m : Lit V}
    (e : Edge M l m) (hl : Tr u l) : Tr u m := by
  obtain ⟨C, hC, -, -, h3⟩ := e
  obtain ⟨⟨v, s⟩, hc, ht⟩ := (not_fals_iff u C).1 (hu C hC)
  have := h3 v (!s) hc
  simp only [Bool.not_not] at this
  rcases this with h | h
  · rw [h, tr_lneg] at ht; exact absurd hl ht
  · rw [← h]; exact ht

abbrev Reach (M : Finset (Clause V)) := Relation.ReflTransGen (Edge M)

lemma reach_mono {S M : Finset (Clause V)} (h : S ⊆ M) {l m : Lit V} (r : Reach S l m) : Reach M l m :=
  by
  induction r with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact ih.tail (edge_mono h e)

lemma reach_contra {M : Finset (Clause V)} {l m : Lit V} (r : Reach M l m) : Reach M (lneg m) (lneg l) := by
  induction r with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact Relation.ReflTransGen.head (edge_contra e) ih

lemma reach_sound {M : Finset (Clause V)} {u : V → Bool} (hu : ∀ C ∈ M, ¬ Fals u C) {l m : Lit V}
    (r : Reach M l m) (hl : Tr u l) : Tr u m := by
  induction r with
  | refl => exact hl
  | tail _ e ih => exact edge_sound hu e ih

/-- If some `z` has paths `z ⇝ ¬z` and `¬z ⇝ z`, the formula is unsatisfiable. -/
lemma unsat_of_cycle {M : Finset (Clause V)} {z : Lit V} (h1 : Reach M z (lneg z)) (h2 : Reach M (lneg z) z) :
    Unsat M := by
  intro u
  by_contra hno; push_neg at hno
  have hu : ∀ C ∈ M, ¬ Fals u C := hno
  by_cases hz : Tr u z
  · exact (tr_lneg u z).1 (reach_sound hu h1 hz) hz
  · exact hz (reach_sound hu h2 ((tr_lneg u z).2 hz))

/-- In a clause of length at most two containing `a`, some literal `m` gives an edge `¬a → m`. -/
lemma exists_edge_of_cont {M : Finset (Clause V)} {C : Clause V} (hC : C ∈ M) (hlen : len C ≤ 2)
    {a : Lit V} (ha : Cont C a) : ∃ m, Cont C m ∧ Edge M (lneg a) m := by
  by_cases hw : ∃ w, w ≠ a.1 ∧ C w ≠ none
  · obtain ⟨w, hwa, hCw⟩ := hw
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hCw
    refine ⟨(w, !t), by simp [Cont, ht], C, hC, by simpa using ha, by simp [Cont, ht], ?_⟩
    intro v t' hv
    by_cases hva : v = a.1
    · left; subst hva; simp only [lneg_lneg]; unfold Cont at ha; rw [ha] at hv; cases hv
      ext <;> simp
    · by_cases hvw : v = w
      · subst hvw; right; rw [ht] at hv; cases hv; rfl
      · exfalso
        have h3 : ({a.1, w, v} : Finset V) ⊆ vars C := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          simp only [vars, mem_filter, mem_univ, true_and]
          rcases hz with rfl | rfl | rfl
          · unfold Cont at ha; simp [ha]
          · simp [ht]
          · simp [hv]
        have := card_le_card h3
        rw [card_vars, card_insert_of_notMem (by simp [Ne.symm hwa, Ne.symm hva]),
          card_insert_of_notMem (by simp [Ne.symm hvw]), card_singleton] at this
        omega
  · push_neg at hw
    refine ⟨a, ha, C, hC, by simpa using ha, ha, ?_⟩
    intro v t hv
    left; simp only [lneg_lneg]
    by_cases hva : v = a.1
    · subst hva; unfold Cont at ha; rw [ha] at hv; cases hv; ext <;> simp
    · rw [hw v hva] at hv; cases hv

/-- **Completeness of the implication graph for 2-CNF** (the classical criterion used before `lem:mu2`): a CNF with
clauses of length `1` or `2` and no literal `z` with paths `z ⇝ ¬z` and `¬z ⇝ z` is satisfiable. -/
theorem twosat_complete : ∀ (M : Finset (Clause V)), (∀ C ∈ M, 1 ≤ len C ∧ len C ≤ 2) →
    (∀ z, ¬ (Reach M z (lneg z) ∧ Reach M (lneg z) z)) → ∃ u : V → Bool, ∀ C ∈ M, ¬ Fals u C := by
  classical
  intro M
  induction M using Finset.strongInduction with
  | H M ih =>
  intro hlen hz
  by_cases hM : M = ∅
  · exact ⟨fun _ => true, by simp [hM]⟩
  obtain ⟨C0, hC0⟩ := Finset.nonempty_iff_ne_empty.2 hM
  -- a literal of `C0`
  obtain ⟨x, hx⟩ : ∃ x : Lit V, Cont C0 x := by
    have : len C0 ≠ 0 := by have := hlen C0 hC0; omega
    rw [Ne, len_eq_zero_iff] at this
    obtain ⟨v, hv⟩ : ∃ v, C0 v ≠ none := by
      by_contra h; push_neg at h; exact this (funext h)
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hv
    exact ⟨(v, !t), by simp [Cont, ht]⟩
  -- `y ∈ {x, ¬x}` with no path `y ⇝ ¬y`
  obtain ⟨y, hy, hyx⟩ : ∃ y, ¬ Reach M y (lneg y) ∧ (y = x ∨ y = lneg x) := by
    by_cases h : Reach M x (lneg x)
    · refine ⟨lneg x, ?_, Or.inr rfl⟩
      rw [lneg_lneg]; intro h'; exact hz x ⟨h, h'⟩
    · exact ⟨x, h, Or.inl rfl⟩
  have hcons : ∀ m, Reach M y m → ¬ Reach M y (lneg m) := by
    intro m h1 h2
    have := reach_contra h2; rw [lneg_lneg] at this
    exact hy (h1.trans this)
  -- clauses meeting `¬T` meet `T`
  have hneg : ∀ C ∈ M, ∀ m, Reach M y m → Cont C (lneg m) → ∃ m', Cont C m' ∧ Reach M y m' := by
    intro C hC m hm hCm
    obtain ⟨m', hm', e⟩ := exists_edge_of_cont hC (hlen C hC).2 hCm
    rw [lneg_lneg] at e
    exact ⟨m', hm', hm.tail e⟩
  set M' := M.filter (fun C => ¬ ∃ m, Cont C m ∧ Reach M y m) with hM'
  have hsub : M' ⊆ M := filter_subset _ _
  have hss : M' ⊂ M := by
    refine ⟨hsub, fun h => ?_⟩
    have hC0' := h hC0
    rw [hM', mem_filter] at hC0'
    apply hC0'.2
    rcases hyx with h | h
    · exact ⟨x, hx, by rw [h]⟩
    · exact hneg C0 hC0 y Relation.ReflTransGen.refl (by rw [h, lneg_lneg]; exact hx)
  obtain ⟨u', hu'⟩ := ih M' hss (fun C hC => hlen C (hsub hC))
    (fun z hzz => hz z ⟨reach_mono hsub hzz.1, reach_mono hsub hzz.2⟩)
  let u : V → Bool := fun v =>
    if Reach M y (v, true) then true else if Reach M y (v, false) then false else u' v
  have hTu : ∀ m, Reach M y m → Tr u m := by
    rintro ⟨v, s⟩ hm
    unfold Tr; simp only [u]
    cases s
    · have : ¬ Reach M y (v, true) := hcons _ hm
      simp [this, hm]
    · simp [hm]
  refine ⟨u, fun C hC => ?_⟩
  by_cases hCT : ∃ m, Cont C m ∧ Reach M y m
  · obtain ⟨m, hm, hmr⟩ := hCT
    exact (not_fals_iff u C).2 ⟨m, hm, hTu m hmr⟩
  · have hC' : C ∈ M' := by rw [hM', mem_filter]; exact ⟨hC, hCT⟩
    obtain ⟨⟨v, s⟩, hc, ht⟩ := (not_fals_iff u' C).1 (hu' C hC')
    refine (not_fals_iff u C).2 ⟨(v, s), hc, ?_⟩
    have hfree : ∀ s', ¬ Reach M y (v, s') := by
      intro s' hr
      by_cases hs : s' = s
      · subst hs; exact hCT ⟨_, hc, hr⟩
      · have : (v, s) = lneg (v, s') := by
          simp only [lneg, Prod.mk.injEq, true_and]; cases s <;> cases s' <;> simp_all
        rw [this] at hc
        exact hCT (hneg C hC _ hr hc)
    unfold Tr at ht ⊢; simp only [u, hfree, if_false]; exact ht

end OrIn3CNF

/-! ════════════════ part P7 ════════════════ -/
namespace OrIn3CNF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A walk of length `n` from `a` to `c` in the implication graph. -/
def Walk (M : Finset (Clause V)) (n : ℕ) (a c : Lit V) : Prop :=
  ∃ f : ℕ → Lit V, f 0 = a ∧ f n = c ∧ ∀ i < n, Edge M (f i) (f (i + 1))

lemma walk_zero (M : Finset (Clause V)) (a : Lit V) : Walk M 0 a a := ⟨fun _ => a, rfl, rfl, by simp⟩

lemma walk_snoc {M : Finset (Clause V)} {n : ℕ} {a b c : Lit V} (w : Walk M n a b) (e : Edge M b c) :
    Walk M (n + 1) a c := by
  obtain ⟨f, h0, hn, he⟩ := w
  refine ⟨fun i => if i ≤ n then f i else c, by simp [h0], by simp, fun i hi => ?_⟩
  by_cases hin : i < n
  · simp only [show i ≤ n by omega, show i + 1 ≤ n by omega, if_true]; exact he i hin
  · have : i = n := by omega
    subst this; simp only [le_refl, if_true, show ¬ (i + 1 ≤ i) by omega, if_false]; rw [hn]; exact e

lemma walk_append {M : Finset (Clause V)} {n m : ℕ} {a b c : Lit V} (w1 : Walk M n a b) (w2 : Walk M m b c) :
    Walk M (n + m) a c := by
  obtain ⟨f, f0, fn, fe⟩ := w1
  obtain ⟨g, g0, gm, ge⟩ := w2
  refine ⟨fun i => if i ≤ n then f i else g (i - n), by simp [f0], ?_, fun i hi => ?_⟩
  · by_cases hm : m = 0
    · subst hm; simp [fn, ← g0, gm]
    · simp [show ¬ (n + m ≤ n) by omega, gm]
  · by_cases hin : i < n
    · simp only [show i ≤ n by omega, show i + 1 ≤ n by omega, if_true]; exact fe i hin
    · by_cases hie : i = n
      · subst hie; simp only [le_refl, if_true, show ¬ (i + 1 ≤ i) by omega, if_false]
        rw [fn, show i + 1 - i = 0 + 1 by omega, ← g0]; exact ge 0 (by omega)
      · simp only [show ¬ i ≤ n by omega, show ¬ (i + 1 ≤ n) by omega, if_false]
        rw [show i + 1 - n = (i - n) + 1 by omega]; exact ge _ (by omega)

lemma walk_sub {M : Finset (Clause V)} {n : ℕ} {f : ℕ → Lit V} (he : ∀ i < n, Edge M (f i) (f (i + 1)))
    {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) : Walk M (j - i) (f i) (f j) :=
  ⟨fun k => f (i + k), by simp, by simp only; rw [show i + (j - i) = j by omega],
    fun k hk => by simp only; rw [show i + (k + 1) = (i + k) + 1 by ring]; exact he _ (by omega)⟩

lemma walk_of_reach {M : Finset (Clause V)} {a c : Lit V} (r : Reach M a c) : ∃ n, Walk M n a c := by
  induction r with
  | refl => exact ⟨0, walk_zero M a⟩
  | tail _ e ih => obtain ⟨n, w⟩ := ih; exact ⟨n + 1, walk_snoc w e⟩

lemma reach_of_walk {M : Finset (Clause V)} {n : ℕ} {a c : Lit V} (w : Walk M n a c) : Reach M a c := by
  obtain ⟨f, f0, fn, fe⟩ := w
  have : ∀ i ≤ n, Reach M a (f i) := by
    intro i
    induction i with
    | zero => intro _; rw [f0]
    | succ i ih => intro hi; exact (ih (by omega)).tail (fe i (by omega))
  rw [← fn]; exact this n le_rfl

lemma walk_clauses {M : Finset (Clause V)} {n : ℕ} {a c : Lit V} (w : Walk M n a c) :
    ∃ S ⊆ M, S.card ≤ n ∧ Walk S n a c := by
  obtain ⟨f, f0, fn, fe⟩ := w
  have : ∀ j ≤ n, ∃ S ⊆ M, S.card ≤ j ∧ Walk S j a (f j) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨∅, empty_subset _, by simp, by rw [f0]; exact walk_zero _ a⟩
    | succ j ih =>
      intro hj
      obtain ⟨S, hS, hcard, hw⟩ := ih (by omega)
      obtain ⟨C, hC, hrest⟩ := fe j (by omega)
      refine ⟨insert C S, insert_subset hC hS, (card_insert_le _ _).trans (by omega), ?_⟩
      apply walk_snoc _ ⟨C, mem_insert_self _ _, hrest⟩
      obtain ⟨g, g0, gj, ge⟩ := hw
      exact ⟨g, g0, gj, fun i hi => edge_mono (subset_insert _ _) (ge i hi)⟩
  rw [← fn]; exact this n le_rfl

/-- A shortest walk visits distinct literals. -/
lemma shortest_inj {M : Finset (Clause V)} {n : ℕ} {a c : Lit V} {f : ℕ → Lit V} (f0 : f 0 = a) (fn : f n = c)
    (fe : ∀ i < n, Edge M (f i) (f (i + 1))) (hmin : ∀ m < n, ¬ Walk M m a c) :
    ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j := by
  have key : ∀ i j, i < j → j ≤ n → f i ≠ f j := by
    intro i j hij hjn hf
    have w1 := walk_sub fe (Nat.zero_le i) (by omega : i ≤ n)
    have w2 := walk_sub fe (by omega : j ≤ n) le_rfl
    rw [f0] at w1; rw [fn, ← hf] at w2
    exact hmin _ (by omega) (walk_append w1 w2)
  intro i hi j hj hf
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hf (key i j h hj)
  · exact h
  · exact absurd hf.symm (key j i h hi)

lemma same_var (l m : Lit V) (h : l.1 = m.1) : m = l ∨ m = lneg l := by
  obtain ⟨v, s⟩ := l; obtain ⟨w, t⟩ := m
  simp only at h; subst h
  cases s <;> cases t <;> simp [lneg]

/-- **`lem:mu2`**: an MU formula on `h ≥ 1` variables whose clauses have length `1` or `2` has at most `3h - 1`
clauses. -/
theorem lem_mu2 {M : Finset (Clause V)} (hM : MU M) (hlen : ∀ C ∈ M, 1 ≤ len C ∧ len C ≤ 2)
    (hV : 1 ≤ Fintype.card V) : M.card ≤ 3 * Fintype.card V - 1 := by
  classical
  set h := Fintype.card V
  -- the set `𝒵` is non-empty
  have hZ : ∃ z, Reach M z (lneg z) ∧ Reach M (lneg z) z := by
    by_contra hno; push_neg at hno
    obtain ⟨u, hu⟩ := twosat_complete M hlen (fun z hz => hno z hz.1 hz.2)
    obtain ⟨C, hC, hCu⟩ := hM.1 u
    exact hu C hC hCu
  have hP : ∃ k, ∃ z, Reach M (lneg z) z ∧ Walk M k z (lneg z) := by
    obtain ⟨z, h1, h2⟩ := hZ
    obtain ⟨k, w⟩ := walk_of_reach h1
    exact ⟨k, z, h2, w⟩
  set k := Nat.find hP with hk
  obtain ⟨z, hzQ, f, f0, fk, fe⟩ := Nat.find_spec hP
  rw [← hk] at fk fe
  have hmink : ∀ m < k, ∀ z', Reach M (lneg z') z' → ¬ Walk M m z' (lneg z') := by
    intro m hm z' h1 h2
    exact Nat.find_min hP hm ⟨z', h1, h2⟩
  have hk1 : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this] at fk; rw [f0] at fk; exact lneg_ne z fk.symm
  have hinj := shortest_inj f0 fk fe (fun m hm => hmink m hm z hzQ)
  -- no complementary pair on `P` other than the endpoints
  have hcomp : ∀ i j, i < j → j ≤ k → (0 < i ∨ j < k) → f j ≠ lneg (f i) := by
    intro i j hij hjk hne hf
    have w1 := walk_sub fe (le_of_lt hij) hjk
    rw [hf] at w1
    have r1 : Reach M (lneg (f i)) (f i) := by
      have a1 := reach_of_walk (walk_sub fe hjk le_rfl)
      rw [hf, fk] at a1
      have a2 := reach_of_walk (walk_sub fe (Nat.zero_le i) (by omega : i ≤ k))
      rw [f0] at a2
      exact (a1.trans hzQ).trans a2
    exact hmink (j - i) (by omega) (f i) r1 w1
  -- the inner literals lie on distinct variables, all different from that of `z`
  have hkh : k ≤ h := by
    have hmaps : ∀ i ∈ Ioo 0 k, (f i).1 ∈ (univ : Finset V).erase z.1 := by
      intro i hi
      rw [mem_Ioo] at hi
      refine mem_erase.2 ⟨fun hv => ?_, mem_univ _⟩
      rcases same_var z (f i) hv.symm with h1 | h1
      · rw [← f0] at h1; exact absurd (hinj i (by omega) 0 (by omega) h1) (by omega)
      · rw [← fk] at h1; exact absurd (hinj i (by omega) k le_rfl h1) (by omega)
    have hinj' : Set.InjOn (fun i => (f i).1) (Ioo 0 k : Set ℕ) := by
      intro i hi j hj hv
      simp only [coe_Ioo, Set.mem_Ioo] at hi hj
      rcases same_var (f i) (f j) hv with h1 | h1
      · exact hinj j (by omega) i (by omega) h1 |>.symm
      · exfalso
        rcases lt_trichotomy i j with hl | hl | hl
        · exact hcomp i j hl (by omega) (Or.inl hi.1) h1
        · subst hl; exact lneg_ne _ h1.symm
        · have : f i = lneg (f j) := by rw [h1, lneg_lneg]
          exact hcomp j i hl (by omega) (Or.inl hj.1) this
    have := card_le_card_of_injOn _ hmaps hinj'
    rw [Nat.card_Ioo, card_erase_of_mem (mem_univ _), card_univ] at this
    omega
  -- the return path
  have hQ : ∃ q, Walk M q (lneg z) z := walk_of_reach hzQ
  set q := Nat.find hQ with hq
  obtain ⟨g, g0, gq, ge⟩ := Nat.find_spec hQ
  rw [← hq] at gq ge
  have hginj := shortest_inj g0 gq ge (fun m hm => by rw [hq] at hm; exact Nat.find_min hQ hm)
  have hqh : q + 1 ≤ 2 * h := by
    have hmaps : ∀ i ∈ range (q + 1), g i ∈ (univ : Finset (Lit V)) := fun _ _ => mem_univ _
    have hinj' : Set.InjOn g (range (q + 1) : Set ℕ) := by
      intro i hi j hj hv
      simp only [coe_range, Set.mem_Iio] at hi hj
      exact hginj i (by omega) j (by omega) hv
    have := card_le_card_of_injOn _ hmaps hinj'
    rw [card_range, card_univ, Fintype.card_prod, Fintype.card_bool] at this
    omega
  -- the clauses of the two paths form an unsatisfiable subformula, hence all of `M`
  obtain ⟨S1, hS1, hc1, w1⟩ := walk_clauses ⟨f, f0, fk, fe⟩
  obtain ⟨S2, hS2, hc2, w2⟩ := walk_clauses ⟨g, g0, gq, ge⟩
  have hU : Unsat (S1 ∪ S2) :=
    unsat_of_cycle (reach_mono subset_union_left (reach_of_walk w1))
      (reach_mono subset_union_right (reach_of_walk w2))
  have hEq := hM.eq_of_subset (union_subset hS1 hS2) hU
  have := card_union_le S1 S2
  rw [hEq] at this
  omega

end OrIn3CNF

/-! ════════════════ part P8 ════════════════ -/
namespace OrIn3CNF

lemma c82 : c 8 2 = 247 / 7168 := by
  simp [c, Finset.sum_Icc_succ_top, Nat.choose]; norm_num

lemma c83 : c 8 3 = 219 / 14336 := by
  simp [c, Finset.sum_Icc_succ_top, Nat.choose]; norm_num

lemma c72 : c 7 2 = 120 / 2688 := by
  simp [c, Finset.sum_Icc_succ_top, Nat.choose]; norm_num

lemma c73 : c 7 3 = 99 / 4480 := by
  simp [c, Finset.sum_Icc_succ_top, Nat.choose]; norm_num

/-- `h = 8`, at least one ternary clause: `b₂ ≤ 28`. -/
theorem W8_ternary (b2 b3 : ℕ) (h3 : 1 ≤ b3) (hB : (b2 : ℚ) * c 8 2 + b3 * c 8 3 ≤ 1) : b2 ≤ 28 := by
  rw [c82, c83] at hB
  have : (b3 : ℚ) ≥ 1 := by exact_mod_cast h3
  by_contra hne
  have h29 : (29 : ℚ) ≤ b2 := by exact_mod_cast (show 29 ≤ b2 by omega)
  nlinarith

/-- `h = 7`, at least one ternary clause: `b₂ ≤ 21`. -/
theorem W7_ternary (b2 b3 : ℕ) (h3 : 1 ≤ b3) (hB : (b2 : ℚ) * c 7 2 + b3 * c 7 3 ≤ 1) : b2 ≤ 21 := by
  rw [c72, c73] at hB
  have : (b3 : ℚ) ≥ 1 := by exact_mod_cast h3
  by_contra hne
  have h22 : (22 : ℚ) ≤ b2 := by exact_mod_cast (show 22 ≤ b2 by omega)
  nlinarith

/-- `h = 8`, Bollobás alone: `b₂ ≤ 29`. -/
theorem W8_bollobas_only (b2 b3 : ℕ) (hB : (b2 : ℚ) * c 8 2 + b3 * c 8 3 ≤ 1) : b2 ≤ 29 := by
  rw [c82, c83] at hB
  have : (b3 : ℚ) ≥ 0 := by positivity
  by_contra hne
  have h30 : (30 : ℚ) ≤ b2 := by exact_mod_cast (show 30 ≤ b2 by omega)
  nlinarith

/-- `h = 8`: `29` binary clauses leave no room for a ternary clause (remark after `prop:W78`). -/
theorem W8_29_forces_no_ternary (b3 : ℕ) (hB : (29 : ℚ) * c 8 2 + b3 * c 8 3 ≤ 1) : b3 = 0 := by
  by_contra hne
  have := W8_ternary 29 b3 (by omega) (by exact_mod_cast hB)
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The case analysis of `prop:W78` for one formula. -/
theorem W78_formula {M : Finset (Clause V)} (hM : Adm 3 M)
    (h78 : Fintype.card V = 7 ∨ Fintype.card V = 8) :
    nslack 3 M ≤ (Fintype.card V).choose 2 := by
  classical
  set h := Fintype.card V with hh
  have hC : h.choose 2 = if h = 7 then 21 else 28 := by
    rcases h78 with h7 | h8
    · rw [h7]; decide
    · rw [h8]; decide
  rw [hC]
  -- the empty clause
  by_cases hb : (bot : Clause V) ∈ M
  · rw [mu_bot hM.1 hb]
    simp [nslack, (len_eq_zero_iff (bot : Clause V)).2 rfl]; split_ifs <;> omega
  -- a unit clause
  by_cases hu : ∃ U ∈ M, len U = 1
  · have := lem_unit hM hu
    rw [← hh] at this
    rcases h78 with h7 | h8
    · have h6 : W 3 (h - 1) ≤ 16 := W3_le_16 _ (by omega)
      simp [h7]; omega
    · have h7 : W 3 (h - 1) ≤ 22 := by rw [h8]; exact W3_seven_le_22
      simp [h8]; omega
  push_neg at hu
  have hlen : ∀ C ∈ M, 2 ≤ len C ∧ len C ≤ 3 := by
    intro C hC
    have h0 : len C ≠ 0 := fun h0 => hb ((len_eq_zero_iff C).1 h0 ▸ hC)
    exact ⟨by have := hu C hC; omega, hM.2 C hC⟩
  rw [slack_eq_binary hlen]
  set b2 := (M.filter fun C => len C = 2).card
  set b3 := (M.filter fun C => ¬ len C = 2).card
  by_cases h3 : b3 = 0
  · -- a pure 2-CNF: `lem:mu2`
    have hall : M.filter (fun C => len C = 2) = M := by
      rw [filter_eq_self]; intro C hC
      by_contra hne
      have : C ∈ M.filter (fun C => ¬ len C = 2) := mem_filter.2 ⟨hC, hne⟩
      rw [card_eq_zero.1 h3] at this; simp at this
    have hmu2 := lem_mu2 hM.1 (fun C hC => by
        have := hlen C hC; have : len C = 2 := by rw [← hall] at hC; exact (mem_filter.1 hC).2
        omega) (by omega)
    change (M.filter fun C => len C = 2).card ≤ _
    rw [hall]; rw [← hh] at hmu2
    rcases h78 with h7 | h8
    · rw [if_pos h7]; rw [h7] at hmu2; omega
    · rw [if_neg (by omega)]; rw [h8] at hmu2; omega
  · -- at least one ternary clause: `lem:bollobas`
    have hB := lem_bollobas M (fun C hC => hM.1.private hC)
    rw [← hh] at hB
    rw [← sum_filter_add_sum_filter_not M (fun C => len C = 2)] at hB
    have e2 : ∑ C ∈ M.filter (fun C => len C = 2), c h (len C) = b2 * c h 2 := by
      rw [sum_congr rfl (fun C hC => by rw [(mem_filter.1 hC).2]), sum_const, nsmul_eq_mul]
    have e3 : ∑ C ∈ M.filter (fun C => ¬ len C = 2), c h (len C) = b3 * c h 3 := by
      rw [sum_congr rfl (fun C hC => by
        have := (mem_filter.1 hC); have := hlen C this.1
        rw [show len C = 3 by omega]), sum_const, nsmul_eq_mul]
    rw [e2, e3] at hB
    rcases h78 with h7 | h8
    · rw [h7] at hB; have := W7_ternary b2 b3 (by omega) hB; simp [h7]; omega
    · rw [h8] at hB; have := W8_ternary b2 b3 (by omega) hB; simp [h8]; omega

/-- **`prop:W78`**: `W₃(7) ≤ 21` and `W₃(8) ≤ 28`. -/
theorem prop_W78 : W 3 7 ≤ 21 ∧ W 3 8 ≤ 28 := by
  constructor
  · apply W_le; intro M hM; exact (W78_formula hM (by simp)).trans (by simp [Nat.choose])
  · apply W_le; intro M hM; exact (W78_formula hM (by simp)).trans (by simp [Nat.choose])

/-- **`thm:slack`**, first statement (and the last sentence of `prop:W78`): `W₃(h) ≤ C(h,2)` for every `h ≥ 7`. -/
theorem W3_le_choose (h : ℕ) (hh : 7 ≤ h) : W 3 h ≤ h.choose 2 := by
  rcases Nat.lt_or_ge h 9 with hl | hg
  · interval_cases h
    · exact prop_W78.1
    · exact prop_W78.2
  · exact W3_le_choose_of_ge_nine h hg

/-- The bounds of `cor:Wbound` for `h ≤ 4` (the row "upper bound of `cor:Wbound`" of `tab:small`):
`W₃(h) ≤ 3, 4, 5, 6, 8` for `h = 0, …, 4`. -/
theorem W3_le_tiny : W 3 0 ≤ 3 ∧ W 3 1 ≤ 4 ∧ W 3 2 ≤ 5 ∧ W 3 3 ≤ 6 ∧ W 3 4 ≤ 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply le_trans (cor_Wbound 3 0 (by norm_num) 3 _) (by norm_num)
    intro b hb hb3; interval_cases b; norm_num [c_zero]
  · apply le_trans (cor_Wbound 3 1 (by norm_num) 4 _) (by norm_num)
    intro b hb hb3; interval_cases b <;> norm_num [c_zero, c_one]
  · apply le_trans (cor_Wbound 3 2 (by norm_num) (16 / 3) _) (by norm_num [Nat.floor_div_eq_div])
    intro b hb hb3; interval_cases b <;> norm_num [c_zero, c_one, c_two]
  · apply le_trans (cor_Wbound 3 3 (by norm_num) (48 / 7) _) (by norm_num [Nat.floor_div_eq_div])
    intro b hb hb3; have : b ≤ 2 := by omega
    interval_cases b <;> norm_num [c_zero, c_one, c_two, Nat.choose]
  · apply le_trans (cor_Wbound 3 4 (by norm_num) (96 / 11) _) (by norm_num [Nat.floor_div_eq_div])
    intro b hb hb3; have : b ≤ 2 := by omega
    interval_cases b <;> norm_num [c_zero, c_one, c_two, Nat.choose]

/-- **`thm:slack`**, second statement: `W₃(h) ≤ 16` for `h ≤ 6`. -/
theorem W3_le_16' (h : ℕ) (hh : h ≤ 6) : W 3 h ≤ 16 := W3_le_16 h hh

/-- **`thm:slack`**, third statement, from the computed values `W₃(5) = 10` and `W₃(6) = 12` of `tab:small`
(CP-SAT certificates, taken as hypotheses): `W₃(h) ≤ C(h,2)` for every `h ≥ 5`, with equality at `h = 5`. -/
theorem W3_le_choose_of_table (hW5 : W 3 5 = 10) (hW6 : W 3 6 = 12) (h : ℕ) (hh : 5 ≤ h) :
    W 3 h ≤ h.choose 2 ∧ W 3 5 = (5 : ℕ).choose 2 := by
  refine ⟨?_, by rw [hW5]; decide⟩
  rcases Nat.lt_or_ge h 7 with hl | hg
  · interval_cases h
    · rw [hW5]; decide
    · rw [hW6]; decide
  · exact W3_le_choose h hg

end OrIn3CNF

/-! ════════════════ part P9 ════════════════ -/
namespace OrIn3CNF

/-! ## Representations, width, `thm:width` -/

/-- `F` is a `d`-CNF on inputs `x ∈ {0,1}^n` and auxiliary variables `y ∈ {0,1}^h` representing `f`:
`f(x) ⟺ ∃ y, F(x,y)`. -/
def Repr (d n h : ℕ) (f : (Fin n → Bool) → Prop) (F : Finset (Clause (Fin n ⊕ Fin h))) : Prop :=
  (∀ C ∈ F, len C ≤ d) ∧ ∀ x, f x ↔ ∃ y : Fin h → Bool, ∀ C ∈ F, ¬ Fals (Sum.elim x y) C

/-- The disjunction `OR_n`. -/
def ORf (n : ℕ) (x : Fin n → Bool) : Prop := ∃ i, x i = true

/-- `H_d(n)`: the least number of auxiliary variables of a `d`-CNF representing `OR_n`. -/
noncomputable def H (d n : ℕ) : ℕ := sInf {h | ∃ F, Repr d n h (ORf n) F}

/-- `f` is equivalent to a `k`-CNF without auxiliary variables. -/
def HasWidth {n : ℕ} (f : (Fin n → Bool) → Prop) (k : ℕ) : Prop :=
  ∃ G : Finset (Clause (Fin n)), (∀ C ∈ G, len C ≤ k) ∧ ∀ x, f x ↔ ∀ C ∈ G, ¬ Fals x C

/-- The CNF width `wd(f)`. -/
noncomputable def wid {n : ℕ} (f : (Fin n → Bool) → Prop) : ℕ := sInf {k | HasWidth f k}

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every unsatisfiable CNF contains an MU subformula. -/
theorem exists_mu_subset : ∀ (N : Finset (Clause V)), Unsat N → ∃ M ⊆ N, MU M := by
  intro N
  induction N using Finset.strongInduction with
  | H N ih =>
  intro hN
  by_cases hmin : ∀ C ∈ N, ¬ Unsat (N.erase C)
  · exact ⟨N, Subset.rfl, hN, hmin⟩
  · push_neg at hmin
    obtain ⟨C, hC, hU⟩ := hmin
    obtain ⟨M, hM, hMU⟩ := ih (N.erase C) (erase_ssubset hC) hU
    exact ⟨M, hM.trans (erase_subset _ _), hMU⟩

section Width

variable {n h : ℕ}

/-- Number of input literals of a clause. -/
def inLen (C : Clause (Fin n ⊕ Fin h)) : ℕ := ∑ i, if (C (Sum.inl i)).isSome then 1 else 0

/-- Restriction to the auxiliary variables. -/
def rho (C : Clause (Fin n ⊕ Fin h)) : Clause (Fin h) := fun j => C (Sum.inr j)

lemma len_split (C : Clause (Fin n ⊕ Fin h)) : len C = inLen C + len (rho C) := by
  unfold len inLen rho; rw [Fintype.sum_sum_type]

lemma fals_split (x : Fin n → Bool) (y : Fin h → Bool) (C : Clause (Fin n ⊕ Fin h)) :
    Fals (Sum.elim x y) C ↔ (∀ i b, C (Sum.inl i) = some b → x i = b) ∧ Fals y (rho C) := by
  constructor
  · intro hf; exact ⟨fun i b hb => hf _ b hb, fun j b hb => hf _ b hb⟩
  · rintro ⟨h1, h2⟩ v b hb
    cases v with
    | inl i => exact h1 i b hb
    | inr j => exact h2 j b hb

/-- **`thm:width`**, width bound, pointwise form: if a `d`-CNF with `h` auxiliary variables represents `f` and
`f(t) = 0`, there is a clause `K` on the inputs, false at `t`, implied by `f`, with `|K| ≤ W_d(h)`. -/
theorem width_clause {d : ℕ} {f : (Fin n → Bool) → Prop} {F : Finset (Clause (Fin n ⊕ Fin h))}
    (hF : Repr d n h f F) (t : Fin n → Bool) (ht : ¬ f t) :
    ∃ K : Clause (Fin n), len K ≤ W d h ∧ Fals t K ∧ ∀ x, f x → ¬ Fals x K := by
  classical
  let R := F.filter fun C => ∀ i b, C (Sum.inl i) = some b → t i = b
  let N := R.image rho
  have hN : Unsat N := by
    intro y
    have : ¬ ∃ y : Fin h → Bool, ∀ C ∈ F, ¬ Fals (Sum.elim t y) C := fun h' => ht ((hF.2 t).2 h')
    push_neg at this
    obtain ⟨C, hC, hCf⟩ := this y
    rw [fals_split] at hCf
    exact ⟨rho C, mem_image_of_mem _ (mem_filter.2 ⟨hC, hCf.1⟩), hCf.2⟩
  obtain ⟨M, hMN, hMU⟩ := exists_mu_subset N hN
  have ho : ∀ D ∈ M, ∃ C ∈ R, rho C = D := fun D hD => mem_image.1 (hMN hD)
  choose! o hoR hoD using ho
  let K : Clause (Fin n) := fun i => if ∃ D ∈ M, (o D (Sum.inl i)).isSome then some (t i) else none
  refine ⟨K, ?_, ?_, ?_⟩
  · -- `|K| ≤ ∑_{D ∈ M} (d - |D|) ≤ W_d(h)`
    have hadm : Adm d M := ⟨hMU, fun D hD => by
      have := len_split (o D); rw [hoD D hD] at this
      have := hF.1 _ (mem_filter.1 (hoR D hD)).1; omega⟩
    have h1 := nslack_le_W d hadm
    rw [Fintype.card_fin] at h1
    refine le_trans ?_ h1
    have h2 : len K ≤ ∑ D ∈ M, inLen (o D) := by
      unfold len inLen
      rw [Finset.sum_comm]
      apply sum_le_sum
      intro i _
      by_cases hex : ∃ D ∈ M, (o D (Sum.inl i)).isSome
      · have hKi : (K i).isSome := by simp only [K]; rw [if_pos hex]; rfl
        rw [if_pos hKi]
        obtain ⟨D, hD, hDi⟩ := hex
        calc (1 : ℕ) = if (o D (Sum.inl i)).isSome then 1 else 0 := by simp [hDi]
          _ ≤ _ := single_le_sum (f := fun D => if (o D (Sum.inl i)).isSome then 1 else 0)
              (fun _ _ => Nat.zero_le _) hD
      · have hKi : ¬ (K i).isSome := by simp only [K]; rw [if_neg hex]; simp
        rw [if_neg hKi]; exact Nat.zero_le _
    refine h2.trans (sum_le_sum fun D hD => ?_)
    have := len_split (o D); rw [hoD D hD] at this
    have := hF.1 _ (mem_filter.1 (hoR D hD)).1; omega
  · intro i b hb
    simp only [K] at hb
    split_ifs at hb; cases hb; rfl
  · intro x hfx hK
    obtain ⟨y, hy⟩ := (hF.2 x).1 hfx
    obtain ⟨D, hD, hDy⟩ := hMU.1 y
    apply hy (o D) (mem_filter.1 (hoR D hD)).1
    rw [fals_split]
    refine ⟨fun i b hb => ?_, by rw [hoD D hD]; exact hDy⟩
    have hKi : K i = some (t i) := by
      simp only [K]; rw [if_pos ⟨D, hD, by simp [hb]⟩]
    rw [hK i (t i) hKi]
    exact (mem_filter.1 (hoR D hD)).2 i b hb

/-- **`thm:width`**, first statement: `wd(f) ≤ W_d(h)`. -/
theorem width_le_W {d : ℕ} {f : (Fin n → Bool) → Prop} {F : Finset (Clause (Fin n ⊕ Fin h))}
    (hF : Repr d n h f F) : HasWidth f (W d h) ∧ wid f ≤ W d h := by
  classical
  have hK : ∀ t, ¬ f t → ∃ K : Clause (Fin n), len K ≤ W d h ∧ Fals t K ∧ ∀ x, f x → ¬ Fals x K :=
    fun t ht => width_clause hF t ht
  choose! K hK1 hK2 hK3 using hK
  have hw : HasWidth f (W d h) := by
    refine ⟨(univ.filter fun t => ¬ f t).image K, ?_, ?_⟩
    · intro C hC; obtain ⟨t, ht, rfl⟩ := mem_image.1 hC; exact hK1 t (mem_filter.1 ht).2
    · intro x
      constructor
      · intro hx C hC; obtain ⟨t, ht, rfl⟩ := mem_image.1 hC; exact hK3 t (mem_filter.1 ht).2 x hx
      · intro hall; by_contra hx
        exact hall (K x) (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hx⟩)) (hK2 x hx)
  exact ⟨hw, Nat.sInf_le hw⟩

/-- A clause false at `0` and true at every unit vector contains every input. -/
lemma len_of_or_clause (K : Clause (Fin n)) (h0 : Fals (fun _ => false) K)
    (he : ∀ i, ¬ Fals (fun j => decide (j = i)) K) : n ≤ len K := by
  have : ∀ i, (K i).isSome := by
    intro i
    have := he i
    simp only [Fals, not_forall] at this
    obtain ⟨v, b, hv, hne⟩ := this
    have hb : false = b := h0 v b hv
    subst hb
    have : v = i := by by_contra hvi; simp [hvi] at hne
    subst this; simp [hv]
  unfold len; simp [this]

/-- The disjunction has width `n` (proof of `thm:width`). -/
theorem wid_or (n : ℕ) : wid (ORf n) = n := by
  classical
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨{fun _ => some false}, ?_, ?_⟩
    · intro C hC; rw [mem_singleton] at hC; subst hC
      unfold len; simp
    · intro x
      simp only [mem_singleton, forall_eq, Fals, not_forall, ORf]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, false, rfl, by simp [hi]⟩
      · rintro ⟨i, b, hb, hne⟩; cases hb; exact ⟨i, by simpa using hne⟩
  · apply le_csInf
    · exact ⟨n, {fun _ => some false}, fun C hC => by rw [mem_singleton] at hC; subst hC; unfold len; simp,
        fun x => by
          simp only [mem_singleton, forall_eq, Fals, not_forall, ORf]
          constructor
          · rintro ⟨i, hi⟩; exact ⟨i, false, rfl, by simp [hi]⟩
          · rintro ⟨i, b, hb, hne⟩; cases hb; exact ⟨i, by simpa using hne⟩⟩
    · rintro k ⟨G, hG, hGx⟩
      have h0 : ¬ ORf n (fun _ => false) := by simp [ORf]
      rw [hGx] at h0; push_neg at h0
      obtain ⟨K, hK, hK0⟩ := h0
      refine le_trans (len_of_or_clause K hK0 fun i => ?_) (hG K hK)
      have : ORf n (fun j => decide (j = i)) := ⟨i, by simp⟩
      exact (hGx _).1 this K hK

/-- Lower half of the exact formula: a representation of `OR_n` with `h` auxiliary variables forces
`W_d(h) ≥ n`. -/
theorem le_W_of_repr {d : ℕ} {F : Finset (Clause (Fin n ⊕ Fin h))} (hF : Repr d n h (ORf n) F) : n ≤ W d h := by
  obtain ⟨K, hK, hK0, hKx⟩ := width_clause hF (fun _ => false) (by simp [ORf])
  exact le_trans (len_of_or_clause K hK0 fun i => hKx _ ⟨i, by simp⟩) hK

/-- Upper half of the exact formula: from an MU formula with slack `≥ n` one builds a representation of `OR_n`. -/
theorem repr_of_le_W {d : ℕ} (hd : W d h ≥ n) : ∃ F, Repr d n h (ORf n) F := by
  classical
  obtain ⟨M, hM, hMW⟩ := W_attained d h
  -- distribute the inputs among the clauses, at most `d - |C|` per clause
  let P := Σ C : M, Fin (d - len C.1)
  have hP : n ≤ Fintype.card P := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort M (fun C => d - len C)]
    change n ≤ nslack d M; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := P) (by simpa using hP)
  let g : Fin n → Clause (Fin h) := fun i => (e i).1.1
  have hg : ∀ i, g i ∈ M := fun i => (e i).1.2
  have hfib : ∀ C ∈ M, (univ.filter fun i => g i = C).card ≤ d - len C := by
    intro C hC
    have : (univ.filter fun i => g i = C).card ≤ (univ.filter fun p : P => p.1 = ⟨C, hC⟩).card := by
      apply card_le_card_of_injOn e
      · intro i hi; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi ⊢
        exact Subtype.ext hi
      · intro i _ j _ hij; exact e.injective hij
    refine this.trans (le_of_eq ?_)
    rw [card_filter, Fintype.sum_sigma, Fintype.sum_eq_single ⟨C, hC⟩]
    · simp
    · intro x hx; simp [hx]
  let ext : Clause (Fin h) → Clause (Fin n ⊕ Fin h) :=
    fun C => Sum.elim (fun i => if g i = C then some false else none) C
  have hinj : Function.Injective ext := by
    intro C D hCD; funext j; exact congrFun hCD (Sum.inr j)
  refine ⟨M.map ⟨ext, hinj⟩, ?_, ?_⟩
  · intro C' hC'
    obtain ⟨C, hC, rfl⟩ := mem_map.1 hC'
    have := len_split (ext C)
    have hr : rho (ext C) = C := rfl
    have hi : inLen (ext C) = (univ.filter fun i => g i = C).card := by
      unfold inLen; rw [card_filter]; apply sum_congr rfl; intro i _; simp only [ext, Sum.elim_inl]; split_ifs <;> simp_all
    simp only [Function.Embedding.coeFn_mk]
    rw [this, hr, hi]
    have := hfib C hC; have := hM.2 C hC; omega
  · intro x
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨p, hpC, hp⟩ := hM.1.private (hg i)
      refine ⟨p, fun C' hC' hf => ?_⟩
      obtain ⟨C, hC, rfl⟩ := mem_map.1 hC'
      simp only [Function.Embedding.coeFn_mk] at hf
      rw [fals_split] at hf
      by_cases hCg : C = g i
      · have := hf.1 i false (by simp [ext, hCg]); rw [hi] at this; cases this
      · exact hp C hC hCg hf.2
    · rintro ⟨y, hy⟩
      by_contra hx
      simp only [ORf, not_exists, Bool.not_eq_true] at hx
      obtain ⟨C, hC, hCy⟩ := hM.1.1 y
      apply hy (ext C) (mem_map_of_mem _ hC)
      rw [fals_split]
      refine ⟨fun i b hb => ?_, hCy⟩
      simp only [ext, Sum.elim_inl] at hb; split_ifs at hb; cases hb; exact hx i

/-- **`thm:width`**, exact formula: `H_d(n) = min { h : W_d(h) ≥ n }`. -/
theorem H_eq (d n : ℕ) : H d n = sInf {h | n ≤ W d h} := by
  unfold H; congr 1; ext h
  exact ⟨fun ⟨F, hF⟩ => le_W_of_repr hF, fun hW => repr_of_le_W hW⟩

/-- **`thm:width`**, consequence: if `f` has a `d`-CNF representation with `h` auxiliary variables, then
`H_d(wd(f)) ≤ h`; i.e. `aux_d(f) ≥ H_d(wd(f))`. -/
theorem H_wid_le {d : ℕ} {f : (Fin n → Bool) → Prop} {F : Finset (Clause (Fin n ⊕ Fin h))}
    (hF : Repr d n h f F) : H d (wid f) ≤ h := by
  rw [H_eq]; exact Nat.sInf_le (width_le_W hF).2

end Width

end OrIn3CNF

/-! ════════════════ part P10 ════════════════ -/
namespace OrIn3CNF

/-! ## An MU formula of slack `h + 3` (the implication chain) -/

/-- The clauses `y₀`, `¬y_{k-1} ∨ y_k` (`0 < k < h`), `¬y_{h-1}`. -/
def chainC (h k : ℕ) : Clause (Fin h) := fun v =>
  if k = 0 then (if v.val = 0 then some false else none)
  else if k = h then (if v.val = h - 1 then some true else none)
  else if v.val = k - 1 then some true else if v.val = k then some false else none

/-- The points `p_m(j) = [j < m]`. -/
def chainP (h m : ℕ) : Fin h → Bool := fun v => decide (v.val < m)

lemma fals_chain_iff (h k : ℕ) (hh : 1 ≤ h) (hk : k ≤ h) (u : Fin h → Bool) :
    Fals u (chainC h k) ↔
      (if h0 : k = 0 then u ⟨0, by omega⟩ = false else if h1 : k = h then u ⟨h - 1, by omega⟩ = true
        else u ⟨k - 1, by omega⟩ = true ∧ u ⟨k, by omega⟩ = false) := by
  by_cases k0 : k = 0
  · subst k0
    rw [dif_pos rfl]
    unfold Fals chainC
    simp only [↓reduceIte]
    constructor
    · intro hf; exact hf _ false (by simp)
    · intro hu v b hv
      split_ifs at hv with hv0
      · cases hv; have : v = ⟨0, by omega⟩ := Fin.ext hv0; rw [this]; exact hu
  · rw [dif_neg k0]
    by_cases kh : k = h
    · rw [dif_pos kh]
      have hne : h ≠ 0 := by omega
      unfold Fals chainC
      simp only [kh, hne, if_false, if_true]
      constructor
      · intro hf; exact hf _ true (by simp)
      · intro hu v b hv
        split_ifs at hv with hv0
        · cases hv; have : v = ⟨h - 1, by omega⟩ := Fin.ext hv0; rw [this]; exact hu
    · rw [dif_neg kh]
      unfold Fals chainC
      simp only [k0, kh, if_false]
      constructor
      · intro hf
        exact ⟨hf _ true (by simp), hf _ false (by simp; omega)⟩
      · rintro ⟨h1, h2⟩ v b hv
        split_ifs at hv with ha hb
        · cases hv; have : v = ⟨k - 1, by omega⟩ := Fin.ext ha; rw [this]; exact h1
        · cases hv; have : v = ⟨k, by omega⟩ := Fin.ext hb; rw [this]; exact h2

lemma fals_chainP (h k m : ℕ) (hh : 1 ≤ h) (hk : k ≤ h) (hm : m ≤ h) :
    Fals (chainP h m) (chainC h k) ↔ k = m := by
  rw [fals_chain_iff h k hh hk]
  unfold chainP
  split_ifs with h1 h2
  · simp; omega
  · simp; omega
  · simp; omega

/-- The chain formula. -/
def chainM (h : ℕ) : Finset (Clause (Fin h)) := (range (h + 1)).image (chainC h)

lemma chain_inj (h : ℕ) (hh : 1 ≤ h) : Set.InjOn (chainC h) (range (h + 1) : Set ℕ) := by
  intro k hk k' hk' he
  simp only [coe_range, Set.mem_Iio] at hk hk'
  have := (fals_chainP h k k hh (by omega) (by omega)).2 rfl
  rw [he, fals_chainP h k' k hh (by omega) (by omega)] at this
  exact this.symm

theorem chain_mu (h : ℕ) (hh : 1 ≤ h) : MU (chainM h) := by
  classical
  rw [mu_iff_private]
  constructor
  · intro u
    -- the first index `m` with `u m = false` (or `h`)
    have hex : ∃ m, m = h ∨ (∃ hm : m < h, u ⟨m, hm⟩ = false) := ⟨h, Or.inl rfl⟩
    set m := Nat.find hex with hmdef
    have hspec := Nat.find_spec hex
    have hmin : ∀ j < m, j ≠ h ∧ ∀ hj : j < h, u ⟨j, hj⟩ = true := by
      intro j hj
      have := Nat.find_min hex hj
      push_neg at this
      exact ⟨this.1, fun hj' => by simpa using this.2 hj'⟩
    have hmh : m ≤ h := Nat.find_min' hex (Or.inl rfl)
    refine ⟨chainC h m, mem_image_of_mem _ (mem_range.2 (by omega)), ?_⟩
    rw [fals_chain_iff h m hh hmh]
    split_ifs with h0 h1
    · rcases hspec with he | ⟨hm, hu⟩
      · omega
      · have : (⟨0, by omega⟩ : Fin h) = ⟨m, hm⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
        rw [this]; exact hu
    · exact (hmin (h - 1) (by omega)).2 _
    · refine ⟨(hmin (m - 1) (by omega)).2 _, ?_⟩
      rcases hspec with he | ⟨hm, hu⟩
      · exact absurd he h1
      · exact hu
  · intro C hC
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hC
    rw [mem_range] at hk
    refine ⟨chainP h k, (fals_chainP h k k hh (by omega) (by omega)).2 rfl, fun D hD hne hf => ?_⟩
    obtain ⟨k', hk', rfl⟩ := mem_image.1 hD
    rw [mem_range] at hk'
    rw [fals_chainP h k' k hh (by omega) (by omega)] at hf
    exact hne (by rw [hf])

lemma len_chain (h k : ℕ) (hh : 1 ≤ h) (hk : k ≤ h) :
    len (chainC h k) = if k = 0 ∨ k = h then 1 else 2 := by
  unfold len chainC
  by_cases k0 : k = 0
  · subst k0
    simp only [↓reduceIte, true_or]
    rw [Fintype.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro v hv; have : v.val ≠ 0 := fun h' => hv (Fin.ext h'); simp [this]
  · by_cases kh : k = h
    · have hne : h ≠ 0 := by omega
      simp only [kh, hne, if_false, if_true, or_true]
      rw [Fintype.sum_eq_single ⟨h - 1, by omega⟩]
      · simp
      · intro v hv; have : v.val ≠ h - 1 := fun h' => hv (Fin.ext h'); simp [this]
    · simp only [k0, kh, if_false, or_self]
      rw [← Finset.sum_subset (subset_univ ({⟨k - 1, by omega⟩, ⟨k, by omega⟩} : Finset (Fin h)))]
      · have hk1 : k ≠ k - 1 := by omega
        rw [sum_pair (by simp [Fin.ext_iff]; omega)]; simp [hk1]
      · intro v _ hv
        simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff] at hv
        simp [hv.1, hv.2]

/-- `W₃(h) ≥ h + 3` for `h ≥ 1` (the chain; second row of `tab:small` is `max(2h, h+3)`). -/
theorem W3_ge_chain (h : ℕ) (hh : 1 ≤ h) : h + 3 ≤ W 3 h := by
  have hadm : Adm 3 (chainM h) := ⟨chain_mu h hh, by
    intro C hC; obtain ⟨k, hk, rfl⟩ := mem_image.1 hC
    rw [len_chain h k hh (by rw [mem_range] at hk; omega)]; split_ifs <;> omega⟩
  have := nslack_le_W 3 hadm
  rw [Fintype.card_fin] at this
  refine le_trans (le_of_eq ?_) this
  unfold nslack chainM
  rw [sum_image (chain_inj h hh)]
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ', len_chain _ _ hh le_rfl, len_chain _ 0 hh (by omega)]
  simp only [or_true, if_true, true_or]
  have hS : ∑ i ∈ range g, (3 - len (chainC (g + 1) (i + 1))) = g := by
    have : ∀ i ∈ range g, (3 - len (chainC (g + 1) (i + 1))) = 1 := by
      intro i hi
      rw [mem_range] at hi
      rw [len_chain (g + 1) (i + 1) hh (by omega), if_neg (by omega)]
    rw [sum_congr rfl this]; simp
  rw [hS]

/-- Every `OR_n` has a `3`-CNF representation (so `H₃(n)` is a minimum over a non-empty set). -/
theorem repr_exists (n : ℕ) : ∃ h F, Repr 3 n h (ORf n) F :=
  ⟨n + 1, repr_of_le_W (le_trans (by omega) (W3_ge_chain (n + 1) (by omega)))⟩

/-! ## `cor:lower` -/

/-- **`cor:lower`**, combinatorial form: for `n ≥ 17`, a `3`-CNF representing `OR_n` with `h` auxiliary variables has
`C(h,2) ≥ n`. -/
theorem cor_lower_choose {n h : ℕ} (hn : 17 ≤ n) {F : Finset (Clause (Fin n ⊕ Fin h))}
    (hF : Repr 3 n h (ORf n) F) : n ≤ h.choose 2 := by
  have hW := le_W_of_repr hF
  have h7 : 7 ≤ h := by
    by_contra hlt
    have := W3_le_16 h (by omega); omega
  exact hW.trans (W3_le_choose h h7)

lemma choose_two_ge_iff_real (n h : ℕ) (hh : 1 ≤ h) (hc : n ≤ h.choose 2) :
    (1 / 2 : ℝ) + Real.sqrt (2 * n + 1 / 4) ≤ h := by
  have h2 : (h.choose 2 : ℝ) * 2 = h * (h - 1) := by
    have : h.choose 2 * 2 = h * (h - 1) := by
      rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self h).two_dvd
    have := congrArg (fun m : ℕ => (m : ℝ)) this
    push_cast [Nat.cast_sub hh] at this; linarith
  have hcR : (n : ℝ) ≤ h.choose 2 := by exact_mod_cast hc
  have : Real.sqrt (2 * n + 1 / 4) ≤ h - 1 / 2 := by
    rw [Real.sqrt_le_left (by have : (1 : ℝ) ≤ h := by exact_mod_cast hh
                              linarith)]
    nlinarith
  linarith

/-- **`cor:lower`** (`n ≥ 17`): `H₃(n) ≥ 1/2 + √(2n + 1/4)`, and the same for every representation. -/
theorem cor_lower (n : ℕ) (hn : 17 ≤ n) :
    (∀ h F, Repr 3 n h (ORf n) F → (1 / 2 : ℝ) + Real.sqrt (2 * n + 1 / 4) ≤ h) ∧
    (1 / 2 : ℝ) + Real.sqrt (2 * n + 1 / 4) ≤ H 3 n := by
  have key : ∀ h F, Repr 3 n h (ORf n) F → (1 / 2 : ℝ) + Real.sqrt (2 * n + 1 / 4) ≤ h := by
    intro h F hF
    have hc := cor_lower_choose hn hF
    have hh : 1 ≤ h := by
      by_contra h0; have : h = 0 := by omega
      subst this; simp at hc; omega
    exact choose_two_ge_iff_real n h hh hc
  refine ⟨key, ?_⟩
  obtain ⟨h, F, hF⟩ := repr_exists n
  have hne : {h | ∃ F, Repr 3 n h (ORf n) F}.Nonempty := ⟨h, F, hF⟩
  obtain ⟨F', hF'⟩ := Nat.sInf_mem hne
  exact key _ F' hF'

/-- **`cor:lower`**, second sentence, range `9 ≤ n ≤ 16`, from the computed values `W₃(5) ≤ 10`, `W₃(6) ≤ 12` of
`tab:small` (CP-SAT certificates, taken as hypotheses; the bounds for `h ≤ 4` are proved). -/
theorem cor_lower_small (hW5 : W 3 5 ≤ 10) (hW6 : W 3 6 ≤ 12) {n h : ℕ} (hn : 9 ≤ n)
    {F : Finset (Clause (Fin n ⊕ Fin h))} (hF : Repr 3 n h (ORf n) F) : n ≤ h.choose 2 := by
  have hW := le_W_of_repr hF
  obtain ⟨t0, t1, t2, t3, t4⟩ := W3_le_tiny
  rcases Nat.lt_or_ge h 7 with hl | hg
  · interval_cases h <;> simp_all [Nat.choose] <;> omega
  · exact hW.trans (W3_le_choose h hg)

end OrIn3CNF

/-! ════════════════ part P11 ════════════════ -/
namespace OrIn3CNF

/-- Second sentence of **`lem:unit`**: if `W₃(h) > 1 + W₃(h-1)`, then `W₃(h)` is the largest number of binary
clauses of an MU formula on `h` variables all of whose clauses have length `2` or `3`. -/
theorem lem_unit_consequence (h : ℕ) (hh : 1 ≤ h) (hW : 1 + W 3 (h - 1) < W 3 h) :
    (∃ M : Finset (Clause (Fin h)), MU M ∧ (∀ C ∈ M, 2 ≤ len C ∧ len C ≤ 3) ∧
        (M.filter fun C => len C = 2).card = W 3 h) ∧
    (∀ M : Finset (Clause (Fin h)), MU M → (∀ C ∈ M, 2 ≤ len C ∧ len C ≤ 3) →
        (M.filter fun C => len C = 2).card ≤ W 3 h) := by
  constructor
  · obtain ⟨M, hM, hMW⟩ := W_attained 3 h
    have hb : (bot : Clause (Fin h)) ∉ M := by
      intro hb
      have := hMW; rw [mu_bot hM.1 hb] at this
      simp [nslack, (len_eq_zero_iff (bot : Clause (Fin h))).2 rfl] at this
      have h3 : 3 ≤ W 3 (h - 1) := by
        have := nslack_le_W 3 (adm_bot 3 (h - 1))
        simpa [nslack, (len_eq_zero_iff (bot : Clause (Fin (h - 1)))).2 rfl] using this
      omega
    have hu : ¬ ∃ U ∈ M, len U = 1 := by
      intro hu
      have := lem_unit hM hu
      rw [Fintype.card_fin] at this; omega
    push_neg at hu
    have hlen : ∀ C ∈ M, 2 ≤ len C ∧ len C ≤ 3 := by
      intro C hC
      have h0 : len C ≠ 0 := fun h0 => hb ((len_eq_zero_iff C).1 h0 ▸ hC)
      exact ⟨by have := hu C hC; omega, hM.2 C hC⟩
    exact ⟨M, hM.1, hlen, by rw [← slack_eq_binary hlen, hMW]⟩
  · intro M hM hlen
    rw [← slack_eq_binary hlen]
    have := nslack_le_W 3 ⟨hM, fun C hC => (hlen C hC).2⟩
    simpa using this

/-! ## Thresholds: the lower bound of `thm:sym`(a) -/

/-- The threshold function `Th^n_k(x) = [x₁ + ⋯ + x_n ≥ k]`. -/
def Th (n k : ℕ) (x : Fin n → Bool) : Prop := k ≤ (univ.filter fun i => x i = true).card

/-- **`thm:sym`(a)**, lower bound: a `d`-CNF representing `Th^n_k` (`1 ≤ k ≤ n`) with `h` auxiliary variables has
`W_d(h) ≥ n - k + 1`; hence `H_d(n-k+1) ≤ h`, i.e. `aux_d(Th^n_k) ≥ H_d(n-k+1)`. -/
theorem th_lower {d n k h : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {F : Finset (Clause (Fin n ⊕ Fin h))}
    (hF : Repr d n h (Th n k) F) : n - k + 1 ≤ W d h ∧ H d (n - k + 1) ≤ h := by
  classical
  let t : Fin n → Bool := fun i => decide (i.val < k - 1)
  have hwt : (univ.filter fun i => t i = true).card = k - 1 := by
    have : (univ.filter fun i : Fin n => t i = true) = (univ.filter fun i : Fin n => i.val < k - 1) := by
      ext i; simp [t]
    rw [this, Fin.card_filter_val_lt]; omega
  have ht : ¬ Th n k t := by unfold Th; rw [hwt]; omega
  obtain ⟨K, hKW, hKt, hKx⟩ := width_clause hF t ht
  have hzeros : ∀ j : Fin n, k - 1 ≤ j.val → (K j).isSome := by
    intro j hj
    by_contra hnone
    have hKj : K j = none := by simpa using hnone
    let t' : Fin n → Bool := Function.update t j true
    have hTh : Th n k t' := by
      unfold Th
      have : (univ.filter fun i => t' i = true) = insert j (univ.filter fun i => t i = true) := by
        ext i; by_cases hij : i = j
        · subst hij; simp [t']
        · simp [t', hij]
      rw [this, card_insert_of_notMem (by simp [t]; omega), hwt]; omega
    apply hKx t' hTh
    intro v b hv
    have hvj : v ≠ j := by rintro rfl; rw [hKj] at hv; cases hv
    simp only [t', Function.update_of_ne hvj]; exact hKt v b hv
  have hlen : n - k + 1 ≤ len K := by
    unfold len
    calc n - k + 1 = (univ.filter fun j : Fin n => k - 1 ≤ j.val).card := by
          have := Fin.card_filter_val_lt (n := n) (m := k - 1)
          have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun j => j.val < k - 1)
          rw [card_univ, Fintype.card_fin] at h2
          have h3 : (univ.filter fun j : Fin n => ¬ j.val < k - 1) = univ.filter fun j : Fin n => k - 1 ≤ j.val := by
            ext j; simp
          rw [← h3]; omega
      _ = ∑ j : Fin n, if k - 1 ≤ j.val then 1 else 0 := card_filter _ _
      _ ≤ ∑ j, if (K j).isSome then 1 else 0 := by
          apply sum_le_sum; intro j _
          split_ifs with h1 h2 <;> simp_all
  have hW : n - k + 1 ≤ W d h := hlen.trans hKW
  exact ⟨hW, by rw [H_eq]; exact Nat.sInf_le hW⟩

/-! ## `prop:twocell`, first statement -/

/-- **`prop:twocell`**, first statement: let `Γ(y,z)` be a `3`-CNF on cells `y ∈ {0,1}^N` and `g` further variables
with (P1) every model has two distinct true cells, and (P2) `Γ(𝟙_{u,v}, z)` is satisfiable for every edge `{u,v}` of
`E`. Then every vertex cover `A` of `E` given by the proof has size at most `W₃(g)`; precisely, there is a vertex cover
of `E` with at most `W₃(g)` vertices, hence `τ(E) ≤ W₃(g)` and `g ≥ H₃(τ(E))`. -/
theorem twocell {N g : ℕ} (Γ : Finset (Clause (Fin N ⊕ Fin g))) (hΓ : ∀ C ∈ Γ, len C ≤ 3)
    (E : Finset (Fin N × Fin N))
    (P1 : ∀ y z, (∀ C ∈ Γ, ¬ Fals (Sum.elim y z) C) → ∃ u v, u ≠ v ∧ y u = true ∧ y v = true)
    (P2 : ∀ e ∈ E, ∃ z, ∀ C ∈ Γ, ¬ Fals (Sum.elim (fun w => decide (w = e.1 ∨ w = e.2)) z) C) :
    ∃ A : Finset (Fin N), (∀ e ∈ E, e.1 ∈ A ∨ e.2 ∈ A) ∧ A.card ≤ W 3 g ∧ H 3 A.card ≤ g := by
  classical
  let φ : (Fin N → Bool) → Prop := fun y => ∃ z, ∀ C ∈ Γ, ¬ Fals (Sum.elim y z) C
  have hrep : Repr 3 N g φ Γ := ⟨hΓ, fun x => Iff.rfl⟩
  have h0 : ¬ φ (fun _ => false) := by
    rintro ⟨z, hz⟩; obtain ⟨u, v, -, hu, -⟩ := P1 _ z hz; simp at hu
  obtain ⟨K, hKW, hK0, hKx⟩ := width_clause hrep _ h0
  refine ⟨univ.filter fun w => (K w).isSome, ?_, ?_, ?_⟩
  · intro e he
    have := hKx _ (P2 e he)
    simp only [Fals, not_forall] at this
    obtain ⟨w, b, hw, hne⟩ := this
    have hb : false = b := hK0 w b hw
    subst hb
    simp only [decide_eq_false_iff_not, not_not] at hne
    rcases hne with rfl | rfl
    · left; simp [hw]
    · right; simp [hw]
  · rw [card_filter]; exact hKW
  · rw [H_eq]; apply Nat.sInf_le; rw [card_filter]; exact hKW

/-- **`prop:twocell`** for the complete graph: `W₃(g) ≥ N - 1`, hence `g ≥ H₃(N-1)`. -/
theorem twocell_complete {N g : ℕ} (Γ : Finset (Clause (Fin N ⊕ Fin g))) (hΓ : ∀ C ∈ Γ, len C ≤ 3)
    (P1 : ∀ y z, (∀ C ∈ Γ, ¬ Fals (Sum.elim y z) C) → ∃ u v, u ≠ v ∧ y u = true ∧ y v = true)
    (P2 : ∀ u v : Fin N, u ≠ v → ∃ z, ∀ C ∈ Γ, ¬ Fals (Sum.elim (fun w => decide (w = u ∨ w = v)) z) C) :
    N - 1 ≤ W 3 g ∧ H 3 (N - 1) ≤ g := by
  classical
  obtain ⟨A, hA, hAW, -⟩ := twocell Γ hΓ ((univ : Finset (Fin N × Fin N)).filter fun e => e.1 ≠ e.2) P1
    (fun e he => P2 e.1 e.2 (mem_filter.1 he).2)
  have hcov : N - 1 ≤ A.card := by
    by_contra hlt
    have : 2 ≤ (Aᶜ).card := by rw [card_compl, Fintype.card_fin]; omega
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 this
    rcases hA (u, v) (mem_filter.2 ⟨mem_univ _, huv⟩) with h | h
    · exact (mem_compl.1 hu) h
    · exact (mem_compl.1 hv) h
  have hW := hcov.trans hAW
  exact ⟨hW, by rw [H_eq]; exact Nat.sInf_le hW⟩

end OrIn3CNF

/-! ════════════════ part P12 ════════════════ -/
namespace OrIn3CNF

section PropL

variable {d n h : ℕ}

/-- `F₊`: the clauses with no negative input literal. -/
def Fplus (F : Finset (Clause (Fin n ⊕ Fin h))) : Finset (Clause (Fin n ⊕ Fin h)) :=
  F.filter fun C => ∀ i, C (Sum.inl i) ≠ some true

/-- `F₋`: the clauses with a negative input literal. -/
def Fminus (F : Finset (Clause (Fin n ⊕ Fin h))) : Finset (Clause (Fin n ⊕ Fin h)) :=
  F.filter fun C => ¬ ∀ i, C (Sum.inl i) ≠ some true

/-- The unit vector `e_i`. -/
def unitv (i : Fin n) : Fin n → Bool := fun j => decide (j = i)

/-- First term of **`prop:L`**: `n ≤ 2 + (d-2)|F₊|`. -/
theorem propL_first {F : Finset (Clause (Fin n ⊕ Fin h))} (hd : 2 ≤ d) (hF : Repr d n h (ORf n) F) :
    n ≤ 2 + (d - 2) * (Fplus F).card := by
  classical
  let R := Fplus F
  have hN : Unsat (R.image rho) := by
    intro y
    have : ¬ ∃ y : Fin h → Bool, ∀ C ∈ F, ¬ Fals (Sum.elim (fun _ => false) y) C :=
      fun h' => (by simp [ORf] : ¬ ORf n (fun _ => false)) ((hF.2 _).2 h')
    push_neg at this
    obtain ⟨C, hC, hCf⟩ := this y
    rw [fals_split] at hCf
    refine ⟨rho C, mem_image_of_mem _ (mem_filter.2 ⟨hC, fun i hi => ?_⟩), hCf.2⟩
    have := hCf.1 i true hi; simp at this
  obtain ⟨M, hMN, hMU⟩ := exists_mu_subset _ hN
  have ho : ∀ D ∈ M, ∃ C ∈ R, rho C = D := fun D hD => mem_image.1 (hMN hD)
  choose! o hoR hoD using ho
  -- every input occurs in some origin
  have hcov : ∀ i, ∃ D ∈ M, (o D (Sum.inl i)).isSome := by
    intro i
    by_contra hno; push_neg at hno
    obtain ⟨y, hy⟩ := (hF.2 (unitv i)).1 ⟨i, by simp [unitv]⟩
    obtain ⟨D, hD, hDy⟩ := hMU.1 y
    apply hy (o D) (mem_filter.1 (hoR D hD)).1
    rw [fals_split]
    refine ⟨fun j b hb => ?_, by rw [hoD D hD]; exact hDy⟩
    have hji : j ≠ i := by rintro rfl; have := hno D hD; rw [hb] at this; simp at this
    have hbt : b ≠ true := fun hbt => (mem_filter.1 (hoR D hD)).2 j (hbt ▸ hb)
    have hbf : b = false := by cases b; rfl; exact absurd rfl hbt
    subst hbf; simp [unitv, hji]
  have h1 : n ≤ ∑ D ∈ M, inLen (o D) := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, ∑ D ∈ M, if (o D (Sum.inl i)).isSome then 1 else 0 := by
          apply sum_le_sum; intro i _
          obtain ⟨D, hD, hDi⟩ := hcov i
          calc (1 : ℕ) = if (o D (Sum.inl i)).isSome then 1 else 0 := by simp [hDi]
            _ ≤ _ := single_le_sum (f := fun D => if (o D (Sum.inl i)).isSome then 1 else 0)
                (fun _ _ => Nat.zero_le _) hD
      _ = ∑ D ∈ M, inLen (o D) := by rw [sum_comm]; rfl
  have h2 : ∀ D ∈ M, (inLen (o D) : ℤ) ≤ (2 - len D) + (d - 2) := by
    intro D hD
    have := len_split (o D); rw [hoD D hD] at this
    have := hF.2 |> fun _ => hF.1 _ (mem_filter.1 (hoR D hD)).1
    have : (inLen (o D) : ℤ) + len D ≤ d := by exact_mod_cast (by omega : inLen (o D) + len D ≤ d)
    linarith
  have h3 := mu_two_slack _ (Fin h) rfl M hMU
  have h4 : M.card ≤ R.card := by
    have : M.card = (M.image o).card := by
      rw [card_image_of_injOn]
      intro D hD D' hD' he; rw [← hoD D hD, ← hoD D' hD']; exact congrArg rho he
    rw [this]; apply card_le_card; intro C hC
    obtain ⟨D, hD, rfl⟩ := mem_image.1 hC; exact hoR D hD
  have h5 : (n : ℤ) ≤ 2 + (d - 2) * M.card := by
    have : (n : ℤ) ≤ ∑ D ∈ M, (inLen (o D) : ℤ) := by exact_mod_cast h1
    have h6 : ∑ D ∈ M, (inLen (o D) : ℤ) ≤ ∑ D ∈ M, (((2 : ℤ) - len D) + (d - 2)) := sum_le_sum h2
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h6
    unfold zslack at h3
    push_cast at h6
    nlinarith
  have h7 : ((d : ℤ) - 2) * M.card ≤ ((d : ℤ) - 2) * R.card := by
    apply mul_le_mul_of_nonneg_left (by exact_mod_cast h4); have : (2 : ℤ) ≤ d := by exact_mod_cast hd
    linarith
  have : (n : ℤ) ≤ 2 + ((d - 2 : ℕ) : ℤ) * R.card := by
    rw [Nat.cast_sub hd]; push_cast; linarith
  exact_mod_cast this

/-- Second term of **`prop:L`**: if every input has at most `L` extensions, `|F₋| ≥ n - (d-1)L`. -/
theorem propL_second {F : Finset (Clause (Fin n ⊕ Fin h))} (hdn : d < n) (hF : Repr d n h (ORf n) F) (L : ℕ)
    (hL : ∀ x, (univ.filter fun y : Fin h → Bool => ∀ C ∈ F, ¬ Fals (Sum.elim x y) C).card ≤ L) :
    n ≤ (Fminus F).card + (d - 1) * L := by
  classical
  -- marking one negative input in each clause of `F₋`
  have hmark : ∀ C ∈ Fminus F, ∃ i, C (Sum.inl i) = some true := by
    intro C hC; have := (mem_filter.1 hC).2; push_neg at this; exact this
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  choose! mk hmk using hmark
  set U : Finset (Fin n) := univ \ (Fminus F).image mk with hUdef
  have hU : n ≤ U.card + (Fminus F).card := by
    have := card_le_card_sdiff_add_card (s := (univ : Finset (Fin n))) (t := (Fminus F).image mk)
    rw [card_univ, Fintype.card_fin, ← hUdef] at this
    have := card_image_le (s := Fminus F) (f := mk)
    omega
  -- extensions of the unit vectors
  have hext : ∀ i, ∃ y, ∀ C ∈ F, ¬ Fals (Sum.elim (unitv i) y) C :=
    fun i => (hF.2 (unitv i)).1 ⟨i, by simp [unitv]⟩
  choose Y hY using hext
  let xU : Fin n → Bool := fun j => decide (j ∈ U)
  have hYU : ∀ i ∈ U, ∀ C ∈ F, ¬ Fals (Sum.elim xU (Y i)) C := by
    intro i hi C hC hf
    by_cases hneg : C ∈ Fminus F
    · have hm := hmk C hneg
      have := hf _ true hm
      simp only [Sum.elim_inl, xU, decide_eq_true_eq] at this
      exact (mem_sdiff.1 this).2 (mem_image_of_mem _ hneg)
    · have hpos : ∀ j, C (Sum.inl j) ≠ some true := by
        by_contra hc; exact hneg (mem_filter.2 ⟨hC, hc⟩)
      apply hY i C hC
      intro v b hv
      cases v with
      | inr j => exact hf _ b hv
      | inl j =>
        have hb : b = false := by cases b; rfl; exact absurd hv (hpos j)
        subst hb
        have := hf _ false hv
        simp only [Sum.elim_inl, xU, decide_eq_false_iff_not] at this ⊢
        simp only [unitv, decide_eq_false_iff_not]
        rintro rfl; exact this hi
  have himg : (U.image Y).card ≤ L := by
    refine le_trans (card_le_card ?_) (hL xU)
    intro y hy; obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    exact mem_filter.2 ⟨mem_univ _, hYU i hi⟩
  -- each value is shared by at most `d - 1` inputs
  have hfib : ∀ y ∈ U.image Y, (U.filter fun i => Y i = y).card ≤ d - 1 := by
    intro y _
    have hun : ¬ ∃ y' : Fin h → Bool, ∀ C ∈ F, ¬ Fals (Sum.elim (fun _ => false) y') C :=
      fun h' => (by simp [ORf] : ¬ ORf n (fun _ => false)) ((hF.2 _).2 h')
    push_neg at hun
    obtain ⟨K, hK, hK0⟩ := hun y
    rw [fals_split] at hK0
    -- `K` contains every `x_i` of the fibre
    have hin : ∀ i ∈ U.filter (fun i => Y i = y), K (Sum.inl i) = some false := by
      intro i hi
      obtain ⟨hiU, hiy⟩ := mem_filter.1 hi
      have := hY i K hK
      rw [hiy, fals_split] at this
      simp only [not_and_or, not_forall] at this
      rcases this with ⟨j, b, hb, hne⟩ | h2
      · have := hK0.1 j b hb
        subst this
        have : j = i := by by_contra hji; simp [unitv, hji] at hne
        subst this; exact hb
      · exact absurd hK0.2 h2
    -- `K` contains an auxiliary literal
    have haux : 1 ≤ len (rho K) := by
      by_contra h0
      have h0' : len (rho K) = 0 := by omega
      have hrb : rho K = bot := (len_eq_zero_iff _).1 h0'
      have hlenK := hF.1 K hK
      rw [len_split, h0'] at hlenK
      -- some input is missing from `K`
      obtain ⟨j, hj⟩ : ∃ j, K (Sum.inl j) = none := by
        by_contra hall; push_neg at hall
        have : inLen K = n := by
          unfold inLen; simp only [Option.isSome_iff_ne_none]; simp [hall]
        omega
      obtain ⟨y', hy'⟩ : ∃ y', ∀ C ∈ F, ¬ Fals (Sum.elim (unitv j) y') C := ⟨Y j, hY j⟩
      apply hy' K hK
      rw [fals_split]
      refine ⟨fun m b hb => ?_, by rw [hrb]; exact fals_bot _⟩
      have := hK0.1 m b hb; subst this
      have hmj : m ≠ j := by rintro rfl; rw [hj] at hb; cases hb
      simp [unitv, hmj]
    have hlenK := hF.1 K hK
    rw [len_split] at hlenK
    have : (U.filter fun i => Y i = y).card ≤ inLen K := by
      unfold inLen; rw [← card_filter]
      apply card_le_card; intro i hi; simp [hin i hi]
    omega
  have := card_le_mul_card_image U (d - 1) hfib
  have : (d - 1) * (U.image Y).card ≤ (d - 1) * L := Nat.mul_le_mul_left _ himg
  omega

/-- **`prop:L`**: a `d`-CNF (`d ≥ 3`) representing `OR_n`, `n > d`, in which every input has at most `L` extensions,
has at least `⌈(n-2)/(d-2)⌉ + max(0, n-(d-1)L)` clauses. -/
theorem propL {F : Finset (Clause (Fin n ⊕ Fin h))} (hd : 3 ≤ d) (hdn : d < n) (hF : Repr d n h (ORf n) F) (L : ℕ)
    (hL : ∀ x, (univ.filter fun y : Fin h → Bool => ∀ C ∈ F, ¬ Fals (Sum.elim x y) C).card ≤ L) :
    (n - 2 + (d - 3)) / (d - 2) + (n - (d - 1) * L) ≤ F.card := by
  have h1 := propL_first (by omega) hF
  have h2 := propL_second hdn hF L hL
  have hsplit : (Fplus F).card + (Fminus F).card = F.card := card_filter_add_card_filter_not _
  have hceil : (n - 2 + (d - 3)) / (d - 2) ≤ (Fplus F).card := by
    have key : n - 2 + (d - 3) < ((Fplus F).card + 1) * (d - 2) := by
      have : ((Fplus F).card + 1) * (d - 2) = (d - 2) * (Fplus F).card + (d - 2) := by ring
      rw [this]; omega
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d - 2)).2 key
    omega
  omega

/-- **`prop:L`** for `d = 3` and unique extensions: at least `2n - 4` clauses. -/
theorem propL_unique {F : Finset (Clause (Fin n ⊕ Fin h))} (hn : 3 < n) (hF : Repr 3 n h (ORf n) F)
    (hL : ∀ x, (univ.filter fun y : Fin h → Bool => ∀ C ∈ F, ¬ Fals (Sum.elim x y) C).card ≤ 1) :
    2 * n - 4 ≤ F.card := by
  have := propL (by norm_num) hn hF 1 hL
  have e : (n - 2 + (3 - 3)) / (3 - 2) = n - 2 := by simp
  rw [e] at this; omega

end PropL

end OrIn3CNF

/-! ════════════════ part P13 ════════════════ -/
namespace OrIn3CNF

/-- Clause `ℓ_a ∨ ℓ_b` on `Fin 4`: `sa`/`sb` are the values falsifying the literals. -/
def bin4 (a b : Fin 4) (sa sb : Bool) : Clause (Fin 4) := fun v => if v = a then some sa else if v = b then some sb else none

/-- The 2-CNF cycle `y₀ → y₁ → y₂ → y₃ → ¬y₀ → ¬y₁ → ¬y₂ → ¬y₃ → y₀` (eight binary clauses). -/
def cyc4 : Finset (Clause (Fin 4)) :=
  {bin4 0 1 true false, bin4 1 2 true false, bin4 2 3 true false, bin4 3 0 true true,
   bin4 0 1 false true, bin4 1 2 false true, bin4 2 3 false true, bin4 3 0 false false}

instance instDecUnsatFin (h : ℕ) : DecidablePred (fun M : Finset (Clause (Fin h)) => Unsat M) := by
  intro M; unfold Unsat; infer_instance

theorem cyc4_mu : MU cyc4 := by
  unfold MU
  decide

theorem cyc4_slack : nslack 3 cyc4 = 8 := by decide

/-- `W₃(4) ≥ 8` (the cycle of `tab:small`, here for `h = 4`). -/
theorem W3_four_ge : 8 ≤ W 3 4 := by
  have hadm : Adm 3 cyc4 := ⟨cyc4_mu, by decide⟩
  have := nslack_le_W 3 hadm
  rw [cyc4_slack, Fintype.card_fin] at this; exact this

/-- `W₃(4) = 8`. -/
theorem W3_four : W 3 4 = 8 := le_antisymm W3_le_tiny.2.2.2.2 W3_four_ge

/-- **`cor:lower`**, last claim: the bound fails at `n = 8`: `H₃(8) = 4 < 5 = ⌈1/2 + √(2·8 + 1/4)⌉`. -/
theorem cor_lower_fails_at_8 : H 3 8 = 4 ∧ (4 : ℝ) < 1 / 2 + Real.sqrt (2 * 8 + 1 / 4) := by
  constructor
  · rw [H_eq]
    apply le_antisymm
    · exact Nat.sInf_le (by simp only [Set.mem_setOf_eq]; rw [W3_four])
    · apply le_csInf ⟨4, by simp only [Set.mem_setOf_eq]; rw [W3_four]⟩
      intro h hh
      simp only [Set.mem_setOf_eq] at hh
      by_contra hlt
      obtain ⟨t0, t1, t2, t3, -⟩ := W3_le_tiny
      interval_cases h <;> omega
  · have : (4 : ℝ) < Real.sqrt (2 * 8 + 1 / 4) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith

end OrIn3CNF

/-! ════════════════ part P14 ════════════════ -/
namespace OrIn3CNF

def binC {h : ℕ} (a b : Fin h) (sa sb : Bool) : Clause (Fin h) :=
  fun v => if v = a then some sa else if v = b then some sb else none

/-- The 2-CNF cycle `y₀ → ⋯ → y_{h-1} → ¬y₀ → ⋯ → ¬y_{h-1} → y₀` (`2h` binary clauses). -/
def cyc (h : ℕ) [NeZero h] : Finset (Clause (Fin h)) :=
  univ.image (fun i : Fin h => binC i (i + 1) true (decide (i.val + 1 = h))) ∪
  univ.image (fun i : Fin h => binC i (i + 1) false (!decide (i.val + 1 = h)))


set_option maxRecDepth 100000 in
theorem cyc5 : MU (cyc 5) ∧ nslack 3 (cyc 5) = 10 ∧ ∀ C ∈ cyc 5, len C ≤ 3 := by
  unfold MU; decide

set_option maxRecDepth 100000 in
theorem cyc6 : MU (cyc 6) ∧ nslack 3 (cyc 6) = 12 ∧ ∀ C ∈ cyc 6, len C ≤ 3 := by
  unfold MU; decide

set_option maxRecDepth 100000 in
theorem cyc7 : MU (cyc 7) ∧ nslack 3 (cyc 7) = 14 ∧ ∀ C ∈ cyc 7, len C ≤ 3 := by
  unfold MU; decide +kernel

set_option maxRecDepth 100000 in
theorem cyc8 : MU (cyc 8) ∧ nslack 3 (cyc 8) = 16 ∧ ∀ C ∈ cyc 8, len C ≤ 3 := by
  unfold MU; decide +kernel

lemma W_ge_of {h k : ℕ} {M : Finset (Clause (Fin h))} (hM : MU M) (hs : nslack 3 M = k)
    (hl : ∀ C ∈ M, len C ≤ 3) : k ≤ W 3 h := by
  have := nslack_le_W 3 ⟨hM, hl⟩; rw [Fintype.card_fin, hs] at this; exact this

/-- Lower bounds of `tab:small` (explicit MU formulas): `W₃(h) ≥ 3, 4, 5, 6, 8, 10, 12, 14, 16` for
`h = 0, …, 8`. -/
theorem W3_lower_table : 3 ≤ W 3 0 ∧ 4 ≤ W 3 1 ∧ 5 ≤ W 3 2 ∧ 6 ≤ W 3 3 ∧ 8 ≤ W 3 4 ∧ 10 ≤ W 3 5 ∧
    12 ≤ W 3 6 ∧ 14 ≤ W 3 7 ∧ 16 ≤ W 3 8 := by
  refine ⟨?_, W3_ge_chain 1 le_rfl, W3_ge_chain 2 (by norm_num), W3_ge_chain 3 (by norm_num), W3_four_ge,
    W_ge_of cyc5.1 cyc5.2.1 cyc5.2.2, W_ge_of cyc6.1 cyc6.2.1 cyc6.2.2, W_ge_of cyc7.1 cyc7.2.1 cyc7.2.2,
    W_ge_of cyc8.1 cyc8.2.1 cyc8.2.2⟩
  have := nslack_le_W 3 (adm_bot 3 0)
  simpa [nslack, (len_eq_zero_iff (bot : Clause (Fin 0))).2 rfl] using this

/-- `W₃(h)` for `h ≤ 4` (row `W₃(h)` of `tab:small`, fully proved): `3, 4, 5, 6, 8`. -/
theorem W3_exact_small : W 3 0 = 3 ∧ W 3 1 = 4 ∧ W 3 2 = 5 ∧ W 3 3 = 6 ∧ W 3 4 = 8 := by
  obtain ⟨a0, a1, a2, a3, a4, -⟩ := W3_lower_table
  obtain ⟨b0, b1, b2, b3, b4⟩ := W3_le_tiny
  omega

lemma H_eq_of {n h : ℕ} (h1 : n ≤ W 3 h) (h2 : ∀ h' < h, W 3 h' < n) : H 3 n = h := by
  rw [H_eq]
  apply le_antisymm (Nat.sInf_le h1)
  apply le_csInf ⟨h, h1⟩
  intro h' hh'; by_contra hlt; exact absurd hh' (not_le.2 (h2 h' (by omega)))

/-- `tab:small`, values of `H₃(n)` for `n ≤ 10` (fully proved): `0,0,0,1,2,3,4,4,5,5`. -/
theorem H3_table_le10 :
    H 3 1 = 0 ∧ H 3 2 = 0 ∧ H 3 3 = 0 ∧ H 3 4 = 1 ∧ H 3 5 = 2 ∧ H 3 6 = 3 ∧ H 3 7 = 4 ∧ H 3 8 = 4 ∧
    H 3 9 = 5 ∧ H 3 10 = 5 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, -⟩ := W3_lower_table
  obtain ⟨b0, b1, b2, b3, b4⟩ := W3_exact_small
  refine ⟨H_eq_of (by omega) (by intro h' h; omega), H_eq_of (by omega) (by intro h' h; omega),
    H_eq_of (by omega) (by intro h' h; omega), H_eq_of (by omega) ?_, H_eq_of (by omega) ?_,
    H_eq_of (by omega) ?_, H_eq_of (by omega) ?_, H_eq_of (by omega) ?_, H_eq_of (by omega) ?_,
    H_eq_of (by omega) ?_⟩ <;>
  · intro h' hh'; interval_cases h' <;> omega

/-- `tab:small`, values of `H₃(n)` for `11 ≤ n ≤ 16`: `6,6,7,7,8,8`, from the computed upper bounds
`W₃(5) ≤ 10`, `W₃(6) ≤ 12`, `W₃(7) ≤ 14` (CP-SAT certificates, taken as hypotheses). -/
theorem H3_table_11_16 (hW5 : W 3 5 ≤ 10) (hW6 : W 3 6 ≤ 12) (hW7 : W 3 7 ≤ 14) :
    H 3 11 = 6 ∧ H 3 12 = 6 ∧ H 3 13 = 7 ∧ H 3 14 = 7 ∧ H 3 15 = 8 ∧ H 3 16 = 8 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := W3_lower_table
  obtain ⟨b0, b1, b2, b3, b4⟩ := W3_exact_small
  refine ⟨H_eq_of (by omega) ?_, H_eq_of (by omega) ?_, H_eq_of (by omega) ?_, H_eq_of (by omega) ?_,
    H_eq_of (by omega) ?_, H_eq_of (by omega) ?_⟩ <;>
  · intro h' hh'; interval_cases h' <;> omega

end OrIn3CNF

/-! ════════════════ part P15 ════════════════ -/
namespace OrIn3CNF

/-! ## Representations with an arbitrary finite type of auxiliary variables -/

/-- As `Repr`, with auxiliary variables indexed by a finite type `Y`. -/
def ReprT (d n : ℕ) (Y : Type*) [Fintype Y] [DecidableEq Y] (f : (Fin n → Bool) → Prop) (F : Finset (Clause (Fin n ⊕ Y))) : Prop :=
  (∀ C ∈ F, len C ≤ d) ∧ ∀ x, f x ↔ ∃ y : Y → Bool, ∀ C ∈ F, ¬ Fals (Sum.elim x y) C

lemma reprT_transport {d n h : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y] (e : Y ≃ Fin h)
    {f : (Fin n → Bool) → Prop} {F : Finset (Clause (Fin n ⊕ Y))} (hF : ReprT d n Y f F) :
    ∃ F', Repr d n h f F' := by
  let e' : (Fin n ⊕ Y) ≃ (Fin n ⊕ Fin h) := Equiv.sumCongr (Equiv.refl _) e
  refine ⟨trM e' F, ?_, ?_⟩
  · intro C' hC'; obtain ⟨C, hC, rfl⟩ := mem_map.1 hC'
    simp only [Function.Embedding.coeFn_mk]; rw [len_trC]; exact hF.1 C hC
  · intro x
    rw [hF.2 x]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨fun j => y (e.symm j), fun C' hC' hf => ?_⟩
      obtain ⟨C, hC, rfl⟩ := mem_map.1 hC'
      apply hy C hC
      simp only [Function.Embedding.coeFn_mk] at hf
      rw [fals_trC'] at hf
      convert hf using 1; funext v; cases v <;> simp [e']
    · rintro ⟨y, hy⟩
      refine ⟨fun j => y (e j), fun C hC hf => ?_⟩
      apply hy (trC e' C) (mem_map_of_mem _ hC)
      rw [fals_trC']
      convert hf using 1; funext v; cases v <;> simp [e']

/-! ## `lem:paircell` -/

/-- **`lem:paircell`**, first statement: if a `3`-CNF `Γ(y, z)` on `N` cells and `g` further variables satisfies
(P1) every model has two distinct true cells and (P2) `Γ(𝟙_{u,v}, z)` is satisfiable for every pair `u ≠ v`, then
`OR_n` has a `3`-CNF representation with `N + g` auxiliary variables for every `n ≤ C(N,2)`; so `H₃(n) ≤ N + g`. -/
theorem paircell {N g n : ℕ} (Γ : Finset (Clause (Fin N ⊕ Fin g))) (hΓ : ∀ C ∈ Γ, len C ≤ 3)
    (P1 : ∀ y z, (∀ C ∈ Γ, ¬ Fals (Sum.elim y z) C) → ∃ u v, u ≠ v ∧ y u = true ∧ y v = true)
    (P2 : ∀ u v : Fin N, u ≠ v → ∃ z, ∀ C ∈ Γ, ¬ Fals (Sum.elim (fun w => decide (w = u ∨ w = v)) z) C)
    (hn : n ≤ N.choose 2) :
    (∃ F, Repr 3 n (N + g) (ORf n) F) ∧ H 3 n ≤ N + g := by
  classical
  let P : Finset (Finset (Fin N)) := (univ : Finset (Fin N)).powersetCard 2
  have hP : Fintype.card {s // s ∈ P} = N.choose 2 := by
    rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := {s // s ∈ P})
    (by rw [hP, Fintype.card_fin]; exact hn)
  let Y := Fin N ⊕ Fin g
  -- the gadget, lifted
  let lift : Clause (Fin N ⊕ Fin g) → Clause (Fin n ⊕ Y) := fun C => Sum.elim (fun _ => none) C
  -- the pair clauses
  let D : Finset (Fin N) → Clause (Fin n ⊕ Y) := fun s =>
    Sum.elim (fun i => if (p i).1 = s then some false else none)
      (Sum.elim (fun u => if u ∈ s then some true else none) (fun _ => none))
  let F : Finset (Clause (Fin n ⊕ Y)) := Γ.image lift ∪ P.image D
  have hfl : ∀ x y z C, Fals (Sum.elim x (Sum.elim y z)) (lift C) ↔ Fals (Sum.elim y z) C := by
    intro x y z C
    constructor
    · intro hf w b hw; exact hf (Sum.inr w) b hw
    · intro hf v b hv
      cases v with
      | inl i => simp [lift] at hv
      | inr w => exact hf w b hv
  have hrep : ReprT 3 n Y (ORf n) F := by
    constructor
    · intro C hC
      rcases mem_union.1 hC with h1 | h2
      · obtain ⟨C0, hC0, rfl⟩ := mem_image.1 h1
        have : len (lift C0) = len C0 := by
          unfold len lift; rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr, Option.isSome_none, Bool.false_eq_true, if_false,
            sum_const_zero, zero_add]
          rfl
        rw [this]; exact hΓ C0 hC0
      · obtain ⟨s, hs, rfl⟩ := mem_image.1 h2
        have hs2 : s.card = 2 := (mem_powersetCard.1 hs).2
        unfold len; rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [D, Sum.elim_inl, Sum.elim_inr, Option.isSome_none, Bool.false_eq_true, if_false,
          sum_const_zero, add_zero]
        have h1 : ∑ i : Fin n, (if ((if (p i).1 = s then some false else none : Option Bool)).isSome then 1 else 0)
            ≤ 1 := by
          rw [← card_filter]
          apply card_le_one.2
          intro i hi j hj
          simp only [mem_filter, mem_univ, true_and] at hi hj
          split_ifs at hi hj with h1 h2 <;> simp_all
          exact p.injective (Subtype.ext (h1.trans h2.symm))
        have h2 : ∑ u : Fin N, (if ((if u ∈ s then some true else none : Option Bool)).isSome then 1 else 0)
            = 2 := by
          rw [← card_filter, ← hs2]; congr 1; ext u; by_cases hu : u ∈ s <;> simp [hu]
        exact (add_le_add h1 h2.le).trans (by norm_num)
    · intro x
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨u, v, huv, hpi⟩ : ∃ u v, u ≠ v ∧ (p i).1 = {u, v} := by
          have := (mem_powersetCard.1 (p i).2).2
          obtain ⟨u, v, huv, h⟩ := card_eq_two.1 this
          exact ⟨u, v, huv, h⟩
        obtain ⟨z, hz⟩ := P2 u v huv
        let y : Fin N → Bool := fun w => decide (w = u ∨ w = v)
        refine ⟨Sum.elim y z, fun C hC hf => ?_⟩
        rcases mem_union.1 hC with h1 | h2
        · obtain ⟨C0, hC0, rfl⟩ := mem_image.1 h1
          exact hz C0 hC0 ((hfl x y z C0).1 hf)
        · obtain ⟨s, hs, rfl⟩ := mem_image.1 h2
          by_cases hsi : (p i).1 = s
          · have := hf (Sum.inl i) false (by simp [D, hsi])
            simp [hi] at this
          · -- `s` has a cell outside the pair of `i`
            obtain ⟨w, hws, hwn⟩ : ∃ w ∈ s, w ∉ (p i).1 := by
              by_contra hall; push_neg at hall
              have hsub : s ⊆ (p i).1 := hall
              have := eq_of_subset_of_card_le hsub (by
                rw [(mem_powersetCard.1 hs).2, (mem_powersetCard.1 (p i).2).2])
              exact hsi this.symm
            have := hf (Sum.inr (Sum.inl w)) true (by simp [D, hws])
            simp only [Sum.elim_inr, Sum.elim_inl, y, decide_eq_true_eq] at this
            rw [hpi] at hwn; simp at hwn; tauto
      · rintro ⟨yz, hyz⟩
        let y : Fin N → Bool := fun u => yz (Sum.inl u)
        let z : Fin g → Bool := fun j => yz (Sum.inr j)
        have hyz' : yz = Sum.elim y z := by funext w; cases w <;> rfl
        rw [hyz'] at hyz
        obtain ⟨u, v, huv, hu, hv⟩ := P1 y z (fun C hC hf =>
          hyz (lift C) (mem_union_left _ (mem_image_of_mem _ hC)) ((hfl x y z C).2 hf))
        have hs : ({u, v} : Finset (Fin N)) ∈ P := mem_powersetCard.2 ⟨subset_univ _, card_pair huv⟩
        have hD := hyz (D {u, v}) (mem_union_right _ (mem_image_of_mem _ hs))
        simp only [Fals, not_forall] at hD
        obtain ⟨w, b, hw, hne⟩ := hD
        cases w with
        | inl i =>
          simp only [D, Sum.elim_inl] at hw
          split_ifs at hw with h; cases hw
          exact ⟨i, by simpa using hne⟩
        | inr w =>
          cases w with
          | inl c =>
            simp only [D, Sum.elim_inr, Sum.elim_inl] at hw
            split_ifs at hw with h; cases hw
            simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl <;> simp_all
          | inr j => simp [D] at hw
  obtain ⟨F', hF'⟩ := reprT_transport (finSumFinEquiv) hrep
  refine ⟨⟨F', hF'⟩, ?_⟩
  unfold H; exact Nat.sInf_le ⟨F', hF'⟩

/-- **`lem:paircell`**, second statement: with (P1) and (P2′) (`Γ(y, ·)` satisfiable for every `y` with at least two
ones), `Γ` represents `Th^N_2`, so `aux₃(Th^N_2) ≤ g`. -/
theorem paircell_th2 {N g : ℕ} (Γ : Finset (Clause (Fin N ⊕ Fin g))) (hΓ : ∀ C ∈ Γ, len C ≤ 3)
    (P1 : ∀ y z, (∀ C ∈ Γ, ¬ Fals (Sum.elim y z) C) → ∃ u v, u ≠ v ∧ y u = true ∧ y v = true)
    (P2' : ∀ y : Fin N → Bool, Th N 2 y → ∃ z, ∀ C ∈ Γ, ¬ Fals (Sum.elim y z) C) :
    Repr 3 N g (Th N 2) Γ := by
  refine ⟨hΓ, fun y => ⟨P2' y, fun ⟨z, hz⟩ => ?_⟩⟩
  obtain ⟨u, v, huv, hu, hv⟩ := P1 y z hz
  unfold Th
  have hsub : ({u, v} : Finset (Fin N)) ⊆ univ.filter fun i => y i = true := by
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [*]
  calc 2 = ({u, v} : Finset (Fin N)).card := (card_pair huv).symm
    _ ≤ _ := card_le_card hsub

end OrIn3CNF

/-! ════════════════ part P16 ════════════════ -/
namespace OrIn3CNF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Strict form of `cor:Wbound`. -/
theorem slack_lt_of_weights (d : ℕ) (hd : 1 ≤ d) {M : Finset (Clause V)} (hM : Adm d M) (lam : ℚ)
    (hlam : ∀ b, b ≤ Fintype.card V → b + 1 ≤ d → ((d : ℚ) - b) < lam * c (Fintype.card V) b) :
    (nslack d M : ℚ) < lam := by
  set h := Fintype.card V
  have hlam0 : 0 < lam := by
    have h0 := hlam 0 (Nat.zero_le _) (by omega)
    rw [c_zero] at h0; have h1 : (1 : ℚ) ≤ d := by exact_mod_cast hd
    simp at h0; linarith
  have hB := lem_bollobas M (fun C hC => hM.1.private hC)
  have hterm : ∀ C ∈ M, (((d - len C : ℕ)) : ℚ) ≤ lam * c h (len C) := by
    intro C hC
    have hle := hM.2 C hC
    rcases Nat.lt_or_ge (len C) d with hlt | hge
    · rw [Nat.cast_sub hle]; exact (hlam _ (len_le_card C) (by omega)).le
    · rw [show d - len C = 0 by omega]; simp only [Nat.cast_zero]
      exact mul_nonneg hlam0.le (c_nonneg _ _)
  by_cases hall : ∀ C ∈ M, len C = d
  · have : nslack d M = 0 := by
      unfold nslack; apply sum_eq_zero; intro C hC; rw [hall C hC]; simp
    rw [this]; simpa using hlam0
  push_neg at hall
  obtain ⟨C0, hC0, hC0d⟩ := hall
  have hlt : (((d - len C0 : ℕ)) : ℚ) < lam * c h (len C0) := by
    have hle := hM.2 C0 hC0
    rw [Nat.cast_sub hle]; exact hlam _ (len_le_card C0) (by omega)
  unfold nslack; push_cast
  calc (∑ C ∈ M, (((d - len C : ℕ)) : ℚ)) < ∑ C ∈ M, lam * c h (len C) :=
        sum_lt_sum hterm ⟨C0, hC0, hlt⟩
    _ = lam * ∑ C ∈ M, c h (len C) := by rw [mul_sum]
    _ ≤ lam * 1 := mul_le_mul_of_nonneg_left hB hlam0.le
    _ = lam := mul_one _

lemma choose_mono_half (h b k : ℕ) (hbk : b ≤ k) (hk : 2 * k ≤ h) : h.choose b ≤ h.choose k := by
  induction k, hbk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hbk ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma poly_lt_two_pow (c k : ℕ) : ∃ h0, ∀ h ≥ h0, c * h ^ k < 2 ^ h := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (r := (2 : ℝ)) (by norm_num)
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / ((c : ℝ) + 1) by positivity))
  obtain ⟨h0, hh0⟩ := Filter.eventually_atTop.1 hev
  refine ⟨h0, fun h hh => ?_⟩
  have := hh0 h hh
  have h2 : (0 : ℝ) < 2 ^ h := by positivity
  rw [div_lt_div_iff₀ h2 (by positivity), one_mul] at this
  have : (c : ℝ) * h ^ k < 2 ^ h := by
    have : (c : ℝ) * h ^ k ≤ ((c : ℝ) + 1) * h ^ k := by
      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  exact_mod_cast this

/-- **`cor:Wbound`**, last sentence, and the corresponding statement of **`thm:slack`**: for every `d ≥ 3` there is
`h₀(d)` with `W_d(h) ≤ C(h, d-1)` for all `h ≥ h₀(d)`. -/
theorem W_le_choose_eventually (d : ℕ) (hd : 3 ≤ d) : ∃ h0, ∀ h ≥ h0, W d h ≤ h.choose (d - 1) := by
  set r := d - 1 with hr
  obtain ⟨h1, hh1⟩ := poly_lt_two_pow (2 * r) (2 * r)
  refine ⟨max h1 (2 * d * r + 2 * r + 1), fun h hh => ?_⟩
  have hh1' := hh1 h (le_of_max_le_left hh)
  have hbig : 2 * d * r + 2 * r + 1 ≤ h := le_of_max_le_right hh
  set C := h.choose r with hC
  set S := ∑ j ∈ range r, h.choose j with hS
  have hCpos : 0 < C := Nat.choose_pos (by nlinarith)
  -- `S ≤ r h^r`, `C + 1 ≤ 2 h^r`
  have hh1le : 1 ≤ h := by omega
  have hSle : S ≤ r * h ^ r := by
    calc S ≤ ∑ j ∈ range r, h ^ r := sum_le_sum fun j hj =>
            (Nat.choose_le_pow h j).trans (Nat.pow_le_pow_right hh1le (mem_range.1 hj).le)
      _ = r * h ^ r := by simp
  have hCle : C + 1 ≤ 2 * h ^ r := by
    have := Nat.choose_le_pow h r
    have : 1 ≤ h ^ r := Nat.one_le_pow _ _ hh1le
    omega
  have hkey : (C + 1) * S < 2 ^ h := by
    calc (C + 1) * S ≤ (2 * h ^ r) * (r * h ^ r) := Nat.mul_le_mul hCle hSle
      _ = 2 * r * h ^ (2 * r) := by ring
      _ < 2 ^ h := hh1'
  have hkey2 : 2 * S < 2 ^ h := by
    calc 2 * S ≤ (C + 1) * S := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ h := hkey
  -- `2d C(h,b) ≤ C(h,r)` for `b < r`
  have hsmall : ∀ b, b < r → 2 * d * h.choose b ≤ C := by
    intro b hb
    have h1 := choose_mono_half h b (r - 1) (by omega) (by omega)
    have h2 := Nat.choose_succ_right_eq h (r - 1)
    rw [show r - 1 + 1 = r by omega, ← hC] at h2
    -- `C r = C(h,r-1) (h - r + 1) ≥ 2dr C(h,r-1)`
    have h3 : 2 * d * r ≤ h - (r - 1) := by omega
    have h4 : C * r ≥ h.choose (r - 1) * (2 * d * r) := by
      rw [h2]; exact Nat.mul_le_mul_left _ h3
    have hr0 : 0 < r := by omega
    have h5 : h.choose (r - 1) * (2 * d) ≤ C := by
      have : h.choose (r - 1) * (2 * d) * r ≤ C * r := by nlinarith
      exact Nat.le_of_mul_le_mul_right this hr0
    nlinarith
  apply W_le
  intro M hM
  have hlt := slack_lt_of_weights d (by omega) hM ((C : ℚ) + 1) (by
    intro b hb hbd
    rw [Fintype.card_fin] at hb ⊢
    have hcb : c h b = (2 ^ h - ∑ j ∈ range b, (h.choose j : ℚ)) / 2 ^ h / h.choose b := by
      unfold c; rw [sum_Icc_choose h b (by omega)]
    have hSb : ∑ j ∈ range b, (h.choose j : ℚ) ≤ S := by
      rw [hS]; push_cast
      exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) (fun _ _ _ => by positivity)
    have hpow : (0 : ℚ) < 2 ^ h := by positivity
    have hcbpos : (0 : ℚ) < h.choose b := by exact_mod_cast Nat.choose_pos hb
    have hkeyQ : ((C : ℚ) + 1) * S < 2 ^ h := by exact_mod_cast hkey
    have hkey2Q : 2 * (S : ℚ) < 2 ^ h := by exact_mod_cast hkey2
    rw [hcb, div_div, mul_div_assoc', lt_div_iff₀ (by positivity)]
    rcases Nat.lt_or_ge b r with hbr | hbr
    · have hs := hsmall b hbr
      have hsQ : 2 * (d : ℚ) * h.choose b ≤ C := by exact_mod_cast hs
      have hd0 : (0 : ℚ) ≤ d - b := by
        have : (b : ℚ) + 1 ≤ d := by exact_mod_cast hbd
        linarith
      have hSpos : (0 : ℚ) ≤ S := by positivity
      set T := ∑ j ∈ range b, (h.choose j : ℚ)
      set cb := (h.choose b : ℚ)
      have hb0 : (0 : ℚ) ≤ b := by positivity
      have e1 : ((d : ℚ) - b) * (2 ^ h * cb) ≤ d * (2 ^ h * cb) := by
        nlinarith [mul_nonneg hb0 (mul_pos hpow hcbpos).le]
      have e2 : (d : ℚ) * (2 ^ h * cb) * 2 ≤ C * 2 ^ h := by
        nlinarith [mul_le_mul_of_nonneg_right hsQ hpow.le]
      have hC0 : (0 : ℚ) ≤ C := by positivity
      have e3 : (C : ℚ) * 2 ^ h < ((C : ℚ) + 1) * (2 ^ h - T) * 2 := by
        nlinarith [mul_lt_mul_of_pos_left (show (2 : ℚ) ^ h < 2 * 2 ^ h - 2 * S by linarith)
            (show (0 : ℚ) < C + 1 by positivity),
          mul_le_mul_of_nonneg_left (show (2 : ℚ) ^ h - S ≤ 2 ^ h - T by linarith)
            (show (0 : ℚ) ≤ C + 1 by positivity)]
      nlinarith
    · have hbr' : b = r := by omega
      subst hbr'
      have hdb : ((d : ℚ) - (r : ℕ)) = 1 := by
        rw [hr]; push_cast [Nat.cast_sub (by omega : 1 ≤ d)]; ring
      rw [hdb]
      have : ∑ j ∈ range r, (h.choose j : ℚ) = S := by rw [hS]; push_cast; rfl
      rw [this]
      have hCQ : (h.choose r : ℚ) = C := by rw [hC]
      rw [hCQ]
      nlinarith)
  have : nslack d M < C + 1 := by exact_mod_cast hlt
  omega

end OrIn3CNF

/-! ════════════════ part P17 ════════════════ -/
namespace OrIn3CNF

/-- AM–GM in the form used in `cor:lower`: `h(h-1)⋯(h-r+1) ≤ (h - (r-1)/2)^r` for `r ≤ h`. -/
lemma descFactorial_le (h r : ℕ) (hr : r ≤ h) :
    ((h.descFactorial r : ℕ) : ℝ) ≤ ((h : ℝ) - ((r : ℝ) - 1) / 2) ^ r := by
  set m : ℝ := (h : ℝ) - ((r : ℝ) - 1) / 2
  have hm : 0 ≤ m := by
    have : (r : ℝ) ≤ h := by exact_mod_cast hr
    simp only [m]; linarith
  rw [Nat.descFactorial_eq_prod_range]
  push_cast [Nat.cast_prod]
  have hcast : ∀ i ∈ range r, (((h - i : ℕ)) : ℝ) = (h : ℝ) - i := by
    intro i hi; rw [Nat.cast_sub (by have := mem_range.1 hi; omega)]
  rw [prod_congr rfl hcast]
  set P := ∏ i ∈ range r, ((h : ℝ) - i)
  have hP0 : 0 ≤ P := prod_nonneg fun i hi => by
    have := mem_range.1 hi; have : (i : ℝ) ≤ h := by exact_mod_cast (by omega : i ≤ h)
    linarith
  -- `P² = ∏ (h-i)(h-(r-1-i)) ≤ (m²)^r`
  have hP2 : P ^ 2 ≤ (m ^ r) ^ 2 := by
    have hrefl : ∏ i ∈ range r, ((h : ℝ) - ((r - 1 - i : ℕ) : ℝ)) = P :=
      prod_range_reflect (fun i => (h : ℝ) - (i : ℝ)) r
    calc P ^ 2 = P * P := sq P
      _ = ∏ i ∈ range r, (((h : ℝ) - i) * ((h : ℝ) - ((r - 1 - i : ℕ) : ℝ))) := by
          rw [prod_mul_distrib, hrefl]
      _ ≤ ∏ _i ∈ range r, m ^ 2 := by
          apply Finset.prod_le_prod₀
          · intro i hi
            have := mem_range.1 hi
            have h1 : (i : ℝ) ≤ h := by exact_mod_cast (by omega : i ≤ h)
            have h2 : ((r - 1 - i : ℕ) : ℝ) ≤ h := by exact_mod_cast (by omega : r - 1 - i ≤ h)
            exact mul_nonneg (by linarith) (by linarith)
          · intro i hi
            have := mem_range.1 hi
            have he : ((r - 1 - i : ℕ) : ℝ) = (r : ℝ) - 1 - i := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
            rw [he]
            simp only [m]
            nlinarith [sq_nonneg ((i : ℝ) - ((r : ℝ) - 1 - i))]
      _ = (m ^ r) ^ 2 := by rw [prod_const, card_range, ← pow_mul, ← pow_mul, mul_comm]
  exact (pow_le_pow_iff_left₀ hP0 (pow_nonneg hm r) (by norm_num)).1 hP2

/-- **`cor:lower`**, general `d`: for `d ≥ 3`, `r = d - 1`, there is `n₀(d)` such that for `n ≥ n₀(d)` every
`d`-CNF representing `OR_n` has at least `(r! n)^{1/r} + (r-1)/2` auxiliary variables; hence
`H_d(n) ≥ (r! n)^{1/r} + (r-1)/2` (lower bound of **`thm:ord`**). -/
theorem cor_lower_general (d : ℕ) (hd : 3 ≤ d) : ∃ n0, ∀ n ≥ n0,
    (∀ h F, Repr d n h (ORf n) F →
      (((d - 1).factorial * n : ℕ) : ℝ) ^ ((1 : ℝ) / (d - 1 : ℕ)) + (((d - 1 : ℕ) : ℝ) - 1) / 2 ≤ h) ∧
    (((d - 1).factorial * n : ℕ) : ℝ) ^ ((1 : ℝ) / (d - 1 : ℕ)) + (((d - 1 : ℕ) : ℝ) - 1) / 2 ≤ H d n := by
  set r := d - 1 with hr
  obtain ⟨h0, hh0⟩ := W_le_choose_eventually d hd
  refine ⟨(range (h0 + r)).sup (W d) + 1, fun n hn => ?_⟩
  have key : ∀ h F, Repr d n h (ORf n) F →
      ((r.factorial * n : ℕ) : ℝ) ^ ((1 : ℝ) / r) + ((r : ℝ) - 1) / 2 ≤ h := by
    intro h F hF
    have hW := le_W_of_repr (d := d) hF
    have hh : h0 + r ≤ h := by
      by_contra hlt
      have := le_sup (f := W d) (mem_range.2 (by omega : h < h0 + r))
      omega
    have hc : n ≤ h.choose r := hW.trans (hh0 h (by omega))
    have hdf := descFactorial_le h r (by omega)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hdf
    have h1 : ((r.factorial * n : ℕ) : ℝ) ≤ ((h : ℝ) - ((r : ℝ) - 1) / 2) ^ r := by
      refine le_trans ?_ hdf
      exact_mod_cast Nat.mul_le_mul_left _ hc
    have hm : 0 ≤ (h : ℝ) - ((r : ℝ) - 1) / 2 := by
      have : (r : ℝ) ≤ h := by exact_mod_cast (by omega : r ≤ h)
      linarith
    have hr0 : r ≠ 0 := by omega
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / r)
    rw [one_div, Real.pow_rpow_inv_natCast hm hr0] at h2
    rw [one_div]; linarith
  refine ⟨key, ?_⟩
  -- `H_d(n)` is attained (a `3`-CNF representation is a `d`-CNF representation)
  obtain ⟨h, F, hF⟩ := repr_exists n
  have hF' : Repr d n h (ORf n) F := ⟨fun C hC => (hF.1 C hC).trans (by omega), hF.2⟩
  obtain ⟨F', hF''⟩ := Nat.sInf_mem (s := {h | ∃ F, Repr d n h (ORf n) F}) ⟨h, F, hF'⟩
  exact key _ F' hF''

end OrIn3CNF


/-! ════════════════ part P18 ════════════════ -/
namespace OrIn3CNF

section Unused

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Restriction of a clause to the variables outside `Z`. -/
def restrZ (Z : Finset V) (C : Clause V) : Clause {v // v ∉ Z} := fun v => C v.1

/-- An MU formula that does not mention the variables of `Z` has slack at most `W_d(|V| - |Z|)`. -/
theorem nslack_le_W_unused (d : ℕ) (Z : Finset V) {M : Finset (Clause V)} (hM : Adm d M)
    (hZ : ∀ C ∈ M, ∀ z ∈ Z, C z = none) : nslack d M ≤ W d (Fintype.card V - Z.card) := by
  classical
  let ext : ({v // v ∉ Z} → Bool) → V → Bool := fun u v => if hv : v ∈ Z then false else u ⟨v, hv⟩
  have hfe : ∀ C ∈ M, ∀ u, Fals (ext u) C ↔ Fals u (restrZ Z C) := by
    intro C hC u
    constructor
    · intro hf v b hv; have := hf v.1 b hv; simpa [ext, v.2] using this
    · intro hf v b hv
      by_cases hvZ : v ∈ Z
      · rw [hZ C hC v hvZ] at hv; cases hv
      · simpa [ext, hvZ] using hf ⟨v, hvZ⟩ b hv
  have hfr : ∀ C ∈ M, ∀ u : V → Bool, Fals u C ↔ Fals (fun v => u v.1) (restrZ Z C) := by
    intro C hC u
    constructor
    · intro hf v b hv; exact hf v.1 b hv
    · intro hf v b hv
      by_cases hvZ : v ∈ Z
      · rw [hZ C hC v hvZ] at hv; cases hv
      · exact hf ⟨v, hvZ⟩ b hv
  have hinj : Set.InjOn (restrZ Z) (M : Set (Clause V)) := by
    intro C hC D hD he
    funext v
    by_cases hvZ : v ∈ Z
    · rw [hZ C hC v hvZ, hZ D hD v hvZ]
    · exact congrFun he ⟨v, hvZ⟩
  have hlen : ∀ C ∈ M, len (restrZ Z C) = len C := by
    intro C hC
    unfold len restrZ
    rw [← Fintype.sum_subtype_add_sum_subtype (fun v => v ∉ Z) (fun v => if (C v).isSome then 1 else 0)]
    have : ∑ v : {v // ¬ v ∉ Z}, (if (C v.1).isSome then 1 else 0) = 0 := by
      apply sum_eq_zero; intro v _; rw [hZ C hC v.1 (not_not.1 v.2)]; simp
    rw [this, add_zero]
  let M' := M.image (restrZ Z)
  have hadm : Adm d M' := by
    refine ⟨⟨fun u => ?_, fun C' hC' hun => ?_⟩, fun C' hC' => ?_⟩
    · obtain ⟨C, hC, hCf⟩ := hM.1.1 (ext u)
      exact ⟨_, mem_image_of_mem _ hC, (hfe C hC u).1 hCf⟩
    · obtain ⟨C, hC, rfl⟩ := mem_image.1 hC'
      obtain ⟨p, hpC, hp⟩ := hM.1.private hC
      obtain ⟨D', hD', hD'f⟩ := hun (fun v => p v.1)
      obtain ⟨hD'C, hD'M⟩ := mem_erase.1 hD'
      obtain ⟨D, hD, rfl⟩ := mem_image.1 hD'M
      exact hp D hD (fun h => hD'C (h ▸ rfl)) ((hfr D hD p).2 hD'f)
    · obtain ⟨C, hC, rfl⟩ := mem_image.1 hC'; rw [hlen C hC]; exact hM.2 C hC
  have := nslack_le_W d hadm
  have hcard : Fintype.card {v // v ∉ Z} = Fintype.card V - Z.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [hcard] at this
  refine le_trans (le_of_eq ?_) this
  unfold nslack M'
  rw [sum_image hinj]
  exact sum_congr rfl fun C hC => by rw [hlen C hC]

end Unused

section Width2

variable {n h : ℕ}

/-- `thm:width`, pointwise form, keeping track of the MU core: the clause `K` has length at most the slack of an MU
formula built from the auxiliary parts of clauses of `F`. -/
theorem width_clause_core {d : ℕ} {f : (Fin n → Bool) → Prop} {F : Finset (Clause (Fin n ⊕ Fin h))}
    (hF : Repr d n h f F) (t : Fin n → Bool) (ht : ¬ f t) :
    ∃ K : Clause (Fin n), ∃ M ⊆ F.image rho, Adm d M ∧ len K ≤ nslack d M ∧ Fals t K ∧
      ∀ x, f x → ¬ Fals x K := by
  classical
  let R := F.filter fun C => ∀ i b, C (Sum.inl i) = some b → t i = b
  let N := R.image rho
  have hN : Unsat N := by
    intro y
    have : ¬ ∃ y : Fin h → Bool, ∀ C ∈ F, ¬ Fals (Sum.elim t y) C := fun h' => ht ((hF.2 t).2 h')
    push_neg at this
    obtain ⟨C, hC, hCf⟩ := this y
    rw [fals_split] at hCf
    exact ⟨rho C, mem_image_of_mem _ (mem_filter.2 ⟨hC, hCf.1⟩), hCf.2⟩
  obtain ⟨M, hMN, hMU⟩ := exists_mu_subset N hN
  have ho : ∀ D ∈ M, ∃ C ∈ R, rho C = D := fun D hD => mem_image.1 (hMN hD)
  choose! o hoR hoD using ho
  let K : Clause (Fin n) := fun i => if ∃ D ∈ M, (o D (Sum.inl i)).isSome then some (t i) else none
  have hadm : Adm d M := ⟨hMU, fun D hD => by
    have := len_split (o D); rw [hoD D hD] at this
    have := hF.1 _ (mem_filter.1 (hoR D hD)).1; omega⟩
  refine ⟨K, M, fun D hD => ?_, hadm, ?_, ?_, ?_⟩
  · obtain ⟨C, hC, rfl⟩ := mem_image.1 (hMN hD)
    exact mem_image_of_mem _ (mem_filter.1 hC).1
  · have h2 : len K ≤ ∑ D ∈ M, inLen (o D) := by
      unfold len inLen
      rw [Finset.sum_comm]
      apply sum_le_sum
      intro i _
      by_cases hex : ∃ D ∈ M, (o D (Sum.inl i)).isSome
      · have hKi : (K i).isSome := by simp only [K]; rw [if_pos hex]; rfl
        rw [if_pos hKi]
        obtain ⟨D, hD, hDi⟩ := hex
        calc (1 : ℕ) = if (o D (Sum.inl i)).isSome then 1 else 0 := by simp [hDi]
          _ ≤ _ := single_le_sum (f := fun D => if (o D (Sum.inl i)).isSome then 1 else 0)
              (fun _ _ => Nat.zero_le _) hD
      · have hKi : ¬ (K i).isSome := by simp only [K]; rw [if_neg hex]; simp
        rw [if_neg hKi]; exact Nat.zero_le _
    refine h2.trans (sum_le_sum fun D hD => ?_)
    have := len_split (o D); rw [hoD D hD] at this
    have := hF.1 _ (mem_filter.1 (hoR D hD)).1; omega
  · intro i b hb
    simp only [K] at hb
    split_ifs at hb; cases hb; rfl
  · intro x hfx hK
    obtain ⟨y, hy⟩ := (hF.2 x).1 hfx
    obtain ⟨D, hD, hDy⟩ := hMU.1 y
    apply hy (o D) (mem_filter.1 (hoR D hD)).1
    rw [fals_split]
    refine ⟨fun i b hb => ?_, by rw [hoD D hD]; exact hDy⟩
    have hKi : K i = some (t i) := by
      simp only [K]; rw [if_pos ⟨D, hD, by simp [hb]⟩]
    rw [hK i (t i) hKi]
    exact (mem_filter.1 (hoR D hD)).2 i b hb

end Width2

end OrIn3CNF


/-! ════════════════ part P19 ════════════════ -/
namespace OrIn3CNF

section PropM

variable {n h : ℕ}

/-- **`prop:M`**, first statement: a `3`-CNF with `h` auxiliary variables representing `OR_n`, `n ≥ 5`, in which no input
occurs negatively: the all-ones input has at least `n - D` extensions for some `D ≤ h` with
`n - 2D ≤ W₃(h - D)`. -/
theorem propM {F : Finset (Clause (Fin n ⊕ Fin h))} (hn : 5 ≤ n) (hF : Repr 3 n h (ORf n) F)
    (hpos : ∀ C ∈ F, ∀ i, C (Sum.inl i) ≠ some true) :
    ∃ D, D ≤ h ∧ 2 * D ≤ n ∧
      n - D ≤ (univ.filter fun y : Fin h → Bool => ∀ C ∈ F, ¬ Fals (Sum.elim (fun _ => true) y) C).card ∧
      n - 2 * D ≤ W 3 (h - D) := by
  classical
  -- extensions of the unit vectors; they all extend `𝟙`
  have hext : ∀ i, ∃ y, ∀ C ∈ F, ¬ Fals (Sum.elim (unitv i) y) C :=
    fun i => (hF.2 (unitv i)).1 ⟨i, by simp [unitv]⟩
  choose Y hY using hext
  have hY1 : ∀ i, ∀ C ∈ F, ¬ Fals (Sum.elim (fun _ => true) (Y i)) C := by
    intro i C hC hf
    apply hY i C hC
    intro v b hv
    cases v with
    | inr j => exact hf _ b hv
    | inl j =>
      have hb : b = false := by cases b; rfl; exact absurd hv (hpos C hC j)
      subst hb
      have := hf _ false hv; simp at this
  -- for every value `v`, a clause `K v` false at `(0, v)`
  have hK : ∀ v : Fin h → Bool, ∃ K ∈ F, Fals (Sum.elim (fun _ => false) v) K := by
    intro v
    have hun : ¬ ∃ y' : Fin h → Bool, ∀ C ∈ F, ¬ Fals (Sum.elim (fun _ => false) y') C :=
      fun h' => (by simp [ORf] : ¬ ORf n (fun _ => false)) ((hF.2 _).2 h')
    push_neg at hun
    exact hun v
  choose K hKF hK0 using hK
  -- `K v` contains `x_i` for every `i` with `Y i = v`
  have hin : ∀ i, K (Y i) (Sum.inl i) = some false := by
    intro i
    have := hY i (K (Y i)) (hKF _)
    simp only [Fals, not_forall] at this
    obtain ⟨w, b, hw, hne⟩ := this
    have h0 := hK0 (Y i) w b hw
    cases w with
    | inr j => exact absurd h0 hne
    | inl j =>
      simp only [Sum.elim_inl] at h0 hne
      subst h0
      have : j = i := by by_contra hji; simp [unitv, hji] at hne
      subst this; exact hw
  -- `K v` has an auxiliary literal
  have haux : ∀ v, 1 ≤ len (rho (K v)) := by
    intro v
    by_contra h0
    have h0' : len (rho (K v)) = 0 := by omega
    have hrb : rho (K v) = bot := (len_eq_zero_iff _).1 h0'
    have hlenK := hF.1 _ (hKF v)
    rw [len_split, h0'] at hlenK
    obtain ⟨j, hj⟩ : ∃ j, K v (Sum.inl j) = none := by
      by_contra hall; push_neg at hall
      have : inLen (K v) = n := by
        unfold inLen; simp only [Option.isSome_iff_ne_none]; simp [hall]
      omega
    apply hY j (K v) (hKF v)
    rw [fals_split]
    refine ⟨fun m b hb => ?_, by rw [hrb]; exact fals_bot _⟩
    have := hK0 v (Sum.inl m) b hb; simp only [Sum.elim_inl] at this; subst this
    have hmj : m ≠ j := by rintro rfl; rw [hj] at hb; cases hb
    simp [unitv, hmj]
  -- fibres
  let fib : (Fin h → Bool) → Finset (Fin n) := fun v => univ.filter fun i => Y i = v
  have hfib_in : ∀ v, fib v ⊆ univ.filter fun i => (K v (Sum.inl i)).isSome := by
    intro v i hi
    simp only [fib, mem_filter, mem_univ, true_and] at hi ⊢
    rw [← hi, hin i]; rfl
  have hfib_le : ∀ v, (fib v).card + 1 ≤ 3 := by
    intro v
    have h1 := card_le_card (hfib_in v)
    have hl := hF.1 _ (hKF v)
    rw [len_split] at hl
    have : inLen (K v) = (univ.filter fun i => (K v (Sum.inl i)).isSome).card := by
      unfold inLen; rw [card_filter]
    have := haux v
    omega
  let Vs : Finset (Fin h → Bool) := univ.image Y
  let S : Finset (Fin h → Bool) := Vs.filter fun v => (fib v).card = 2
  set D := S.card with hD
  have hsum : n = ∑ v ∈ Vs, (fib v).card := by
    have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := Vs) (f := Y)
      (fun i _ => mem_image_of_mem _ (mem_univ i))
    rw [card_univ, Fintype.card_fin] at this; exact this
  have hfibpos : ∀ v ∈ Vs, 1 ≤ (fib v).card := by
    intro v hv; obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    exact card_pos.2 ⟨i, by simp [fib]⟩
  have hnVD : n = Vs.card + D := by
    rw [hsum, hD, card_eq_sum_ones Vs, card_eq_sum_ones S, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl; intro v hv
    have := hfib_le v; have := hfibpos v hv
    split_ifs <;> omega
  have hVs3 : 3 ≤ Vs.card := by
    have h2 : ∑ v ∈ Vs, (fib v).card ≤ ∑ _v ∈ Vs, 2 := sum_le_sum fun v _ => by
      have := hfib_le v; omega
    rw [sum_const, smul_eq_mul] at h2
    omega
  -- for a shared value, the inputs of `K v` are exactly its fibre and there is one auxiliary literal
  have hshared : ∀ v ∈ S, (∀ i, (K v (Sum.inl i)).isSome → Y i = v) ∧ len (rho (K v)) = 1 := by
    intro v hv
    have h2 := (mem_filter.1 hv).2
    have hl := hF.1 _ (hKF v)
    rw [len_split] at hl
    have hinl : inLen (K v) = (univ.filter fun i => (K v (Sum.inl i)).isSome).card := by
      unfold inLen; rw [card_filter]
    have h1 := card_le_card (hfib_in v)
    have ha := haux v
    have heq : fib v = univ.filter fun i => (K v (Sum.inl i)).isSome :=
      eq_of_subset_of_card_le (hfib_in v) (by omega)
    refine ⟨fun i hi => ?_, by omega⟩
    have : i ∈ univ.filter fun i => (K v (Sum.inl i)).isSome := by simp [hi]
    rw [← heq] at this; simpa [fib] using this
  -- the auxiliary literal of a shared value
  have hlit : ∀ v ∈ S, ∃ z b, K v (Sum.inr z) = some b ∧ ∀ w, w ≠ z → K v (Sum.inr w) = none := by
    intro v hv
    obtain ⟨z, b, hz, hw⟩ := (len_eq_one_iff _).1 (hshared v hv).2
    exact ⟨z, b, hz, hw⟩
  have hh1 : 1 ≤ h := by
    have := (haux (Y ⟨0, by omega⟩)).trans (len_le_card _); simpa using this
  have : Nonempty (Fin h) := ⟨⟨0, by omega⟩⟩
  choose! zv bv hzv hwv using hlit
  -- it is false at `v` and true at every other value
  have hlit_v : ∀ v ∈ S, v (zv v) = bv v := by
    intro v hv; exact hK0 v (Sum.inr (zv v)) (bv v) (hzv v hv)
  have hlit_other : ∀ v ∈ S, ∀ k, Y k ≠ v → Y k (zv v) = !bv v := by
    intro v hv k hk
    have := hY k (K v) (hKF v)
    simp only [Fals, not_forall] at this
    obtain ⟨w, b, hw, hne⟩ := this
    cases w with
    | inl i =>
      have hYi := (hshared v hv).1 i (by rw [hw]; rfl)
      have hb : b = false := by cases b; rfl; exact absurd hw (hpos _ (hKF v) i)
      subst hb
      simp only [Sum.elim_inl, unitv] at hne
      have : i = k := by by_contra hik; simp [hik] at hne
      subst this; exact absurd hYi hk
    | inr j =>
      have hj : j = zv v := by by_contra hne'; rw [hwv v hv j hne'] at hw; cases hw
      subst hj
      rw [hzv v hv] at hw; cases hw
      simp only [Sum.elim_inr] at hne
      cases h1 : Y k (zv v) <;> cases h2 : bv v <;> simp_all
  -- distinct shared values have literals on distinct variables
  have hzinj : Set.InjOn zv (S : Set (Fin h → Bool)) := by
    intro v hv v' hv' hzz
    by_contra hne
    have hvS := mem_filter.1 (mem_coe.1 hv); have hv'S := mem_filter.1 (mem_coe.1 hv')
    obtain ⟨k, -, hk⟩ := mem_image.1 hv'S.1
    have e1 := hlit_other v hv k (by rw [hk]; exact Ne.symm hne)
    rw [hk, hzz, hlit_v v' hv'] at e1
    -- a third value
    obtain ⟨v'', hv'', h1, h2⟩ : ∃ v'' ∈ Vs, v'' ≠ v ∧ v'' ≠ v' := by
      by_contra hno; push_neg at hno
      have : Vs ⊆ {v, v'} := fun w hw => by
        by_cases h1 : w = v
        · simp [h1]
        · simp [hno w hw h1]
      have := card_le_card this
      have := card_insert_le v ({v'} : Finset (Fin h → Bool))
      simp at this; omega
    obtain ⟨k'', -, hk''⟩ := mem_image.1 hv''
    have e2 := hlit_other v hv k'' (by rw [hk'']; exact h1)
    have e3 := hlit_other v' hv' k'' (by rw [hk'']; exact h2)
    rw [hzz] at e2; rw [e2] at e3
    cases h4 : bv v <;> cases h5 : bv v' <;> simp_all
  have hDh : D ≤ h := by
    have := card_le_card_of_injOn zv (fun v _ => mem_univ (zv v)) hzinj
    rw [card_univ, Fintype.card_fin] at this; exact this
  -- the set `P` of inputs of shared pairs, the set `Z` of forced auxiliary variables
  let P : Finset (Fin n) := univ.filter fun i => Y i ∈ S
  let Z : Finset (Fin h) := S.image zv
  have hZcard : Z.card = D := card_image_of_injOn hzinj
  have hPcard : P.card = 2 * D := by
    have := card_eq_sum_card_fiberwise (s := P) (t := S) (f := Y) (fun i hi => (mem_filter.1 hi).2)
    rw [this, hD, card_eq_sum_ones S, mul_sum, mul_one]
    apply sum_congr rfl; intro v hv
    rw [← (mem_filter.1 hv).2]; congr 1; ext i
    simp only [P, fib, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨h ▸ hv, h⟩
  -- the forced values
  let fv : Fin h → Bool := fun w => if hw : ∃ v ∈ S, zv v = w then !bv hw.choose else false
  have hfv : ∀ v ∈ S, fv (zv v) = !bv v := by
    intro v hv
    have hw : ∃ v' ∈ S, zv v' = zv v := ⟨v, hv, rfl⟩
    simp only [fv, dif_pos hw]
    have := hzinj (mem_coe.2 hw.choose_spec.1) (mem_coe.2 hv) hw.choose_spec.2
    rw [this]
  -- every model at an input vanishing on `P` takes the forced values
  have hforced : ∀ x : Fin n → Bool, (∀ i ∈ P, x i = false) → ∀ y,
      (∀ C ∈ F, ¬ Fals (Sum.elim x y) C) → ∀ w ∈ Z, y w = fv w := by
    intro x hx y hy w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
    rw [hfv v hv]
    have := hy (K v) (hKF v)
    simp only [Fals, not_forall] at this
    obtain ⟨u, b, hu, hne⟩ := this
    cases u with
    | inl i =>
      have hYi := (hshared v hv).1 i (by rw [hu]; rfl)
      have hiP : i ∈ P := by simp [P, hYi, hv]
      have hb : b = false := by cases b; rfl; exact absurd hu (hpos _ (hKF v) i)
      subst hb; simp only [Sum.elim_inl] at hne; exact absurd (hx i hiP) hne
    | inr j =>
      have hj : j = zv v := by by_contra hne'; rw [hwv v hv j hne'] at hu; cases hu
      subst hj; rw [hzv v hv] at hu; cases hu
      simp only [Sum.elim_inr] at hne
      cases h1 : y (zv v) <;> cases h2 : bv v <;> simp_all
  -- the substituted formula
  let SubV : Fin n ⊕ Fin h → Prop := fun u => Sum.elim (fun i => i ∈ P) (fun w => w ∈ Z) u
  let σ : Fin n ⊕ Fin h → Bool := Sum.elim (fun _ => false) fv
  let SatS : Clause (Fin n ⊕ Fin h) → Prop := fun C => ∃ u, SubV u ∧ ∃ b, C u = some b ∧ σ u ≠ b
  let cut : Clause (Fin n ⊕ Fin h) → Clause (Fin n ⊕ Fin h) := fun C u => if SubV u then none else C u
  let F' := (F.filter fun C => ¬ SatS C).image cut
  let f' : (Fin n → Bool) → Prop := fun x => ∃ k, k ∉ P ∧ x k = true
  have hcutlen : ∀ C, len (cut C) ≤ len C := by
    intro C; unfold len; apply sum_le_sum; intro u _
    by_cases hs : SubV u
    · simp only [cut, if_pos hs, Option.isSome_none, Bool.false_eq_true, if_false]; exact Nat.zero_le _
    · simp only [cut, if_neg hs]; exact le_rfl
  have hrep : Repr 3 n h f' F' := by
    refine ⟨fun C' hC' => ?_, fun x => ?_⟩
    · obtain ⟨C, hC, rfl⟩ := mem_image.1 hC'; exact (hcutlen C).trans (hF.1 C (mem_filter.1 hC).1)
    constructor
    · rintro ⟨k, hkP, hk⟩
      let x' : Fin n → Bool := fun i => if i ∈ P then false else x i
      obtain ⟨y, hy⟩ := (hF.2 x').1 ⟨k, by simp [x', hkP, hk]⟩
      have hyf := hforced x' (fun i hi => by simp [x', hi]) y hy
      refine ⟨y, fun C' hC' hf => ?_⟩
      obtain ⟨C, hC, rfl⟩ := mem_image.1 hC'
      obtain ⟨hCF, hCS⟩ := mem_filter.1 hC
      have := hy C hCF
      simp only [Fals, not_forall] at this
      obtain ⟨u, b, hu, hne⟩ := this
      by_cases hsu : SubV u
      · apply hCS
        refine ⟨u, hsu, b, hu, ?_⟩
        cases u with
        | inl i => simp only [SubV, Sum.elim_inl] at hsu; simpa [σ, x', hsu] using hne
        | inr w => simp only [SubV, Sum.elim_inr] at hsu; simpa [σ, hyf w hsu] using hne
      · have := hf u b (by simp only [cut, if_neg hsu]; exact hu)
        apply hne
        cases u with
        | inl i =>
          simp only [SubV, Sum.elim_inl] at hsu
          simpa [x', hsu] using this
        | inr w => simpa using this
    · rintro ⟨y, hy⟩
      let x'' : Fin n → Bool := fun i => if i ∈ P then false else x i
      let y'' : Fin h → Bool := fun w => if w ∈ Z then fv w else y w
      have hmod : ∀ C ∈ F, ¬ Fals (Sum.elim x'' y'') C := by
        intro C hC hf
        by_cases hCS : SatS C
        · obtain ⟨u, hsu, b, hu, hne⟩ := hCS
          apply hne
          have := hf u b hu
          cases u with
          | inl i => simp only [SubV, Sum.elim_inl] at hsu; simpa [σ, x'', hsu] using this
          | inr w => simp only [SubV, Sum.elim_inr] at hsu; simpa [σ, y'', hsu] using this
        · apply hy (cut C) (mem_image_of_mem _ (mem_filter.2 ⟨hC, hCS⟩))
          intro u b hu
          by_cases hsu : SubV u
          · simp only [cut, if_pos hsu] at hu; cases hu
          · simp only [cut, if_neg hsu] at hu
            have := hf u b hu
            cases u with
            | inl i => simp only [SubV, Sum.elim_inl] at hsu; simpa [x'', hsu] using this
            | inr w => simp only [SubV, Sum.elim_inr] at hsu; simpa [y'', hsu] using this
      obtain ⟨k, hk⟩ := (hF.2 x'').2 ⟨y'', hmod⟩
      have hkP : k ∉ P := fun hkP => by simp [x'', hkP] at hk
      exact ⟨k, hkP, by simpa [x'', hkP] using hk⟩
  -- width argument on the substituted formula
  obtain ⟨Kc, M, hMsub, hMadm, hKM, hK0', hKx⟩ := width_clause_core hrep (fun _ => false)
    (by rintro ⟨k, -, hk⟩; simp at hk)
  have hMZ : ∀ C ∈ M, ∀ w ∈ Z, C w = none := by
    intro C hC w hw
    obtain ⟨C', hC', rfl⟩ := mem_image.1 (hMsub hC)
    obtain ⟨C0, -, rfl⟩ := mem_image.1 hC'
    simp [rho, cut, SubV, hw]
  have hW := nslack_le_W_unused 3 Z hMadm hMZ
  rw [Fintype.card_fin, hZcard] at hW
  have hlenK : n - 2 * D ≤ len Kc := by
    have hsub : univ \ P ⊆ univ.filter fun i => (Kc i).isSome := by
      intro k hk
      have hkP := (mem_sdiff.1 hk).2
      have := hKx (unitv k) ⟨k, hkP, by simp [unitv]⟩
      simp only [Fals, not_forall] at this
      obtain ⟨w, b, hw, hne⟩ := this
      have hb : false = b := hK0' w b hw
      subst hb
      have : w = k := by by_contra hwk; simp [unitv, hwk] at hne
      subst this; simp [hw]
    have := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hPcard] at this
    unfold len; rw [← card_filter]; exact this
  refine ⟨D, hDh, by have := card_le_card (subset_univ P); rw [card_univ, Fintype.card_fin] at this; omega,
    ?_, hlenK.trans (hKM.trans hW)⟩
  -- the all-ones input has at least `|Vs| = n - D` extensions
  have : Vs ⊆ univ.filter fun y : Fin h → Bool => ∀ C ∈ F, ¬ Fals (Sum.elim (fun _ => true) y) C := by
    intro y hy; obtain ⟨i, -, rfl⟩ := mem_image.1 hy; exact mem_filter.2 ⟨mem_univ _, hY1 i⟩
  have := card_le_card this
  omega

/-- Consequence used in the second statement of **`prop:M`**: if moreover `h - D ≥ 7`, then
`n - 2D ≤ C(h-D, 2)`. -/
theorem propM_choose {F : Finset (Clause (Fin n ⊕ Fin h))} (hn : 5 ≤ n) (hF : Repr 3 n h (ORf n) F)
    (hpos : ∀ C ∈ F, ∀ i, C (Sum.inl i) ≠ some true) :
    ∃ D, D ≤ h ∧
      n - D ≤ (univ.filter fun y : Fin h → Bool => ∀ C ∈ F, ¬ Fals (Sum.elim (fun _ => true) y) C).card ∧
      n - 2 * D ≤ W 3 (h - D) ∧ (7 ≤ h - D → n - 2 * D ≤ (h - D).choose 2) := by
  obtain ⟨D, hDh, -, hext, hW⟩ := propM hn hF hpos
  exact ⟨D, hDh, hext, hW, fun h7 => hW.trans (W3_le_choose _ h7)⟩

/-- **`prop:M`**, second statement, in explicit (non-asymptotic) form: for some `D ≤ h` such that `𝟙` has at least
`n - D` extensions, either `n ≤ 2D + 16` (the case `h - D ≤ 6`) or `D (h/2 - 2) ≤ h²/2 - n`. With `h = √(2n) + δ`,
`h²/2 - n = √(2n) δ + δ²/2`, which gives `D ≤ (2 + o(1)) δ` when `δ = o(√n)`. -/
theorem propM_explicit {F : Finset (Clause (Fin n ⊕ Fin h))} (hn : 5 ≤ n) (hF : Repr 3 n h (ORf n) F)
    (hpos : ∀ C ∈ F, ∀ i, C (Sum.inl i) ≠ some true) :
    ∃ D, D ≤ h ∧
      n - D ≤ (univ.filter fun y : Fin h → Bool => ∀ C ∈ F, ¬ Fals (Sum.elim (fun _ => true) y) C).card ∧
      (n ≤ 2 * D + 16 ∨ (D : ℝ) * ((h : ℝ) / 2 - 2) ≤ (h : ℝ) ^ 2 / 2 - n) := by
  obtain ⟨D, hDh, h2D, hext, hW⟩ := propM hn hF hpos
  refine ⟨D, hDh, hext, ?_⟩
  rcases Nat.lt_or_ge (h - D) 7 with hl | hg
  · left; have := W3_le_16 (h - D) (by omega); omega
  · right
    have hc := hW.trans (W3_le_choose _ hg)
    have h2 : (h - D).choose 2 * 2 = (h - D) * (h - D - 1) := by
      rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd
    have hR : ((n : ℝ) - 2 * D) * 2 ≤ ((h : ℝ) - D) * ((h : ℝ) - D - 1) := by
      have : ((n - 2 * D : ℕ) : ℝ) * 2 ≤ (((h - D) * (h - D - 1) : ℕ) : ℝ) := by
        rw [← h2]; exact_mod_cast Nat.mul_le_mul_right 2 hc
      push_cast [Nat.cast_sub h2D, Nat.cast_sub hDh, Nat.cast_sub (by omega : 1 ≤ h - D)] at this
      linarith
    have hDR : (D : ℝ) ≤ h := by exact_mod_cast hDh
    have hD0 : (0 : ℝ) ≤ D := by positivity
    nlinarith

end PropM

end OrIn3CNF


/-! ════════════════ part P20 : vertex cover number ════════════════ -/

namespace OrIn3CNF

/-- The vertex cover number `τ(E)` of a graph on `Fin N` given by its edge set. -/
noncomputable def tau {N : ℕ} (E : Finset (Fin N × Fin N)) : ℕ :=
  sInf {k | ∃ A : Finset (Fin N), (∀ e ∈ E, e.1 ∈ A ∨ e.2 ∈ A) ∧ A.card = k}

/-- **`prop:twocell`**, first statement, with `τ(E)`: `W₃(g) ≥ τ(E)` and `g ≥ H₃(τ(E))`. -/
theorem twocell_tau {N g : ℕ} (Γ : Finset (Clause (Fin N ⊕ Fin g))) (hΓ : ∀ C ∈ Γ, len C ≤ 3)
    (E : Finset (Fin N × Fin N))
    (P1 : ∀ y z, (∀ C ∈ Γ, ¬ Fals (Sum.elim y z) C) → ∃ u v, u ≠ v ∧ y u = true ∧ y v = true)
    (P2 : ∀ e ∈ E, ∃ z, ∀ C ∈ Γ, ¬ Fals (Sum.elim (fun w => decide (w = e.1 ∨ w = e.2)) z) C) :
    tau E ≤ W 3 g ∧ H 3 (tau E) ≤ g := by
  obtain ⟨A, hA, hAW, -⟩ := twocell Γ hΓ E P1 P2
  have hτ : tau E ≤ A.card := Nat.sInf_le ⟨A, hA, rfl⟩
  have hW := hτ.trans hAW
  exact ⟨hW, by rw [H_eq]; exact Nat.sInf_le hW⟩

end OrIn3CNF


/-! ════════════════ part P21 : thresholds in 3-CNF (used for `rem:ml`) ════════════════ -/

namespace OrIn3CNF

/-- `thm:sym`(a) combined with `prop:W78`: a `3`-CNF representing `Th^n_k` with `h` auxiliary variables and
`n - k + 1 ≥ 17` has `C(h,2) ≥ n - k + 1`. (Applies to the CNF encoding of a binarized neuron with `v = 1`,
`rem:ml`.) -/
theorem th_lower_choose {n k h : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (h17 : 17 ≤ n - k + 1)
    {F : Finset (Clause (Fin n ⊕ Fin h))} (hF : Repr 3 n h (Th n k) F) : n - k + 1 ≤ h.choose 2 := by
  have hW := (th_lower hk hkn hF).1
  have h7 : 7 ≤ h := by
    by_contra hlt
    have := W3_le_16 h (by omega); omega
  exact hW.trans (W3_le_choose h h7)

end OrIn3CNF

/-! ## Axioms check -/
#print axioms OrIn3CNF.or4_unique
#print axioms OrIn3CNF.mu_iff_private
#print axioms OrIn3CNF.mu_bot
#print axioms OrIn3CNF.mu_two_slack
#print axioms OrIn3CNF.lem_mu2
#print axioms OrIn3CNF.twosat_complete
#print axioms OrIn3CNF.bollobas_pairs
#print axioms OrIn3CNF.lem_bollobas
#print axioms OrIn3CNF.cor_Wbound
#print axioms OrIn3CNF.W3_le_choose_of_ge_nine
#print axioms OrIn3CNF.W3_le_small
#print axioms OrIn3CNF.W_le_choose_eventually
#print axioms OrIn3CNF.prop_W78
#print axioms OrIn3CNF.W3_le_choose
#print axioms OrIn3CNF.W3_le_choose_of_table
#print axioms OrIn3CNF.lem_unit
#print axioms OrIn3CNF.lem_unit_consequence
#print axioms OrIn3CNF.width_le_W
#print axioms OrIn3CNF.wid_or
#print axioms OrIn3CNF.H_eq
#print axioms OrIn3CNF.H_wid_le
#print axioms OrIn3CNF.cor_lower
#print axioms OrIn3CNF.cor_lower_small
#print axioms OrIn3CNF.cor_lower_fails_at_8
#print axioms OrIn3CNF.cor_lower_general
#print axioms OrIn3CNF.W3_ge_chain
#print axioms OrIn3CNF.W3_lower_table
#print axioms OrIn3CNF.W3_exact_small
#print axioms OrIn3CNF.H3_table_le10
#print axioms OrIn3CNF.H3_table_11_16
#print axioms OrIn3CNF.paircell
#print axioms OrIn3CNF.paircell_th2
#print axioms OrIn3CNF.twocell
#print axioms OrIn3CNF.twocell_complete
#print axioms OrIn3CNF.th_lower
#print axioms OrIn3CNF.propL
#print axioms OrIn3CNF.propL_unique
#print axioms OrIn3CNF.nslack_le_W_unused
#print axioms OrIn3CNF.width_clause_core
#print axioms OrIn3CNF.propM
#print axioms OrIn3CNF.propM_choose
#print axioms OrIn3CNF.propM_explicit
#print axioms OrIn3CNF.twocell_tau
#print axioms OrIn3CNF.th_lower_choose
