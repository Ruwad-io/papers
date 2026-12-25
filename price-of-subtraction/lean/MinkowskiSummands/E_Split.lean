/-
# Part II — `lem:split` (Splitting a `(max,+,-)` circuit into a difference of two STCs)

Part II of `paper/main.tex`, § 7 (after Hertrich–Loho, Proposition 4.2).
-/
import MinkowskiSummands.E_Prune

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace MinkowskiSummands.E

/-- A gate of a `(max,+,-)` circuit with scalar gates `z ↦ λ z`, `λ ≠ 0` (fan-in two). -/
inductive MGate (I : Type) (m : ℕ) where
  | input : I → MGate I m
  | max : Fin m → Fin m → MGate I m
  | add : Fin m → Fin m → MGate I m
  | sub : Fin m → Fin m → MGate I m
  | scal : ℝ → Fin m → MGate I m

/-- A `(max,+,-)` circuit (e.g. a bias-free ReLU network, `ReLU(z) = max(z, 0·z)`): `m` gates, each reading earlier
gates. -/
structure MPC (I : Type) where
  m : ℕ
  gate : Fin m → MGate I m
  out : Fin m
  max_wf : ∀ j a b, gate j = .max a b → a < j ∧ b < j
  add_wf : ∀ j a b, gate j = .add a b → a < j ∧ b < j
  sub_wf : ∀ j a b, gate j = .sub a b → a < j ∧ b < j
  scal_wf : ∀ j c a, gate j = .scal c a → c ≠ 0 ∧ a < j

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Value of a `(max,+,-)` circuit. -/
noncomputable def MPC.eval (Ψ : MPC I) (w : I → ℝ) (j : Fin Ψ.m) : ℝ :=
  match h : Ψ.gate j with
  | .input i => w i
  | .max a b =>
      have : a < j := (Ψ.max_wf j a b h).1
      have : b < j := (Ψ.max_wf j a b h).2
      max (Ψ.eval w a) (Ψ.eval w b)
  | .add a b =>
      have : a < j := (Ψ.add_wf j a b h).1
      have : b < j := (Ψ.add_wf j a b h).2
      Ψ.eval w a + Ψ.eval w b
  | .sub a b =>
      have : a < j := (Ψ.sub_wf j a b h).1
      have : b < j := (Ψ.sub_wf j a b h).2
      Ψ.eval w a - Ψ.eval w b
  | .scal c a =>
      have : a < j := (Ψ.scal_wf j c a h).2
      c * Ψ.eval w a
termination_by j

section
variable (Ψ : MPC I) {j : Fin Ψ.m} (w : I → ℝ)
theorem meval_input {i} (h : Ψ.gate j = .input i) : Ψ.eval w j = w i := by
  rw [MPC.eval]; split <;> simp_all
theorem meval_max {a b} (h : Ψ.gate j = .max a b) : Ψ.eval w j = max (Ψ.eval w a) (Ψ.eval w b) := by
  rw [MPC.eval]; split <;> simp_all
theorem meval_add {a b} (h : Ψ.gate j = .add a b) : Ψ.eval w j = Ψ.eval w a + Ψ.eval w b := by
  rw [MPC.eval]; split <;> simp_all
theorem meval_sub {a b} (h : Ψ.gate j = .sub a b) : Ψ.eval w j = Ψ.eval w a - Ψ.eval w b := by
  rw [MPC.eval]; split <;> simp_all
theorem meval_scal {c a} (h : Ψ.gate j = .scal c a) : Ψ.eval w j = c * Ψ.eval w a := by
  rw [MPC.eval]; split <;> simp_all
end

/-! ## The construction: gate `j` of `Ψ` becomes the block `4j, …, 4j+3` = `(t₁, t₂, g_j, h_j)` -/

/-- index `4j + r`. -/
def bidx {m : ℕ} (j : Fin m) (r : ℕ) (hr : r < 4) : Fin (4 * m) := ⟨4 * j.1 + r, by omega⟩

/-- The gates of the split circuit. -/
noncomputable def splitGate (Ψ : MPC I) (k : Fin (4 * Ψ.m)) : Gate I (4 * Ψ.m) :=
  let j : Fin Ψ.m := ⟨k.1 / 4, by omega⟩
  let r := k.1 % 4
  let G := fun a : Fin Ψ.m => bidx a 2 (by norm_num)
  let H := fun a : Fin Ψ.m => bidx a 3 (by norm_num)
  match Ψ.gate j with
  | .input i => if r = 2 then .input i else .zero
  | .max a b =>
      if r = 0 then .add (G a) (H b) else if r = 1 then .add (G b) (H a)
      else if r = 2 then .max [bidx j 0 (by norm_num), bidx j 1 (by norm_num)] else .add (H a) (H b)
  | .add a b => if r = 2 then .add (G a) (G b) else if r = 3 then .add (H a) (H b) else .zero
  | .sub a b => if r = 2 then .add (G a) (H b) else if r = 3 then .add (H a) (G b) else .zero
  | .scal c a =>
      if 0 < c then (if r = 2 then .scal c (G a) else if r = 3 then .scal c (H a) else .zero)
      else (if r = 2 then .scal (-c) (H a) else if r = 3 then .scal (-c) (G a) else .zero)

theorem splitGate_bidx (Ψ : MPC I) (j : Fin Ψ.m) (r : ℕ) (hr : r < 4) :
    splitGate Ψ (bidx j r hr) =
      (let G := fun a : Fin Ψ.m => bidx a 2 (by norm_num)
       let H := fun a : Fin Ψ.m => bidx a 3 (by norm_num)
       match Ψ.gate j with
       | .input i => if r = 2 then .input i else .zero
       | .max a b =>
           if r = 0 then .add (G a) (H b) else if r = 1 then .add (G b) (H a)
           else if r = 2 then .max [bidx j 0 (by norm_num), bidx j 1 (by norm_num)] else .add (H a) (H b)
       | .add a b => if r = 2 then .add (G a) (G b) else if r = 3 then .add (H a) (H b) else .zero
       | .sub a b => if r = 2 then .add (G a) (H b) else if r = 3 then .add (H a) (G b) else .zero
       | .scal c a =>
           if 0 < c then (if r = 2 then .scal c (G a) else if r = 3 then .scal c (H a) else .zero)
           else (if r = 2 then .scal (-c) (H a) else if r = 3 then .scal (-c) (G a) else .zero)) := by
  have h1 : (bidx j r hr).1 / 4 = j.1 := by simp [bidx]; omega
  have h2 : (bidx j r hr).1 % 4 = r := by simp [bidx]; omega
  have hj : (⟨(bidx j r hr).1 / 4, by omega⟩ : Fin Ψ.m) = j := Fin.ext h1
  unfold splitGate
  simp only [hj, h2]

theorem bidx_surj {m : ℕ} (k : Fin (4 * m)) : ∃ j : Fin m, ∃ r, ∃ hr : r < 4, k = bidx j r hr :=
  ⟨⟨k.1 / 4, by omega⟩, k.1 % 4, Nat.mod_lt _ (by norm_num), Fin.ext (by simp [bidx]; omega)⟩

theorem bidx_lt {m : ℕ} {a j : Fin m} (h : a < j) (r s : ℕ) (hr : r < 4) (hs : s < 4) :
    bidx a r hr < bidx j s hs := by
  rw [Fin.lt_iff_val_lt_val] at h ⊢; simp [bidx]; omega


/-- The split circuit, with output `o` (`o = 4·out + 2` gives `g`, `o = 4·out + 3` gives `h`). -/
noncomputable def splitSTC (Ψ : MPC I) (o : Fin (4 * Ψ.m)) : STC I where
  m := 4 * Ψ.m
  gate := splitGate Ψ
  out := o
  max_wf := by
    intro k l h
    obtain ⟨j, r, hr, rfl⟩ := bidx_surj k
    rw [splitGate_bidx] at h
    cases hg : Ψ.gate j <;> simp only [hg] at h <;> split_ifs at h with h0 h1 h2 <;> cases h
    subst h2
    refine ⟨by simp, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> (rw [Fin.lt_iff_val_lt_val]; simp [bidx])
  add_wf := by
    intro k a b h
    obtain ⟨j, r, hr, rfl⟩ := bidx_surj k
    rw [splitGate_bidx] at h
    cases hg : Ψ.gate j with
    | input i => simp only [hg] at h; split_ifs at h
    | max a' b' =>
      have := Ψ.max_wf j a' b' hg
      simp only [hg] at h; split_ifs at h <;> cases h <;>
        exact ⟨bidx_lt (by omega) _ _ _ _, bidx_lt (by omega) _ _ _ _⟩
    | add a' b' =>
      have := Ψ.add_wf j a' b' hg
      simp only [hg] at h; split_ifs at h <;> cases h <;>
        exact ⟨bidx_lt (by omega) _ _ _ _, bidx_lt (by omega) _ _ _ _⟩
    | sub a' b' =>
      have := Ψ.sub_wf j a' b' hg
      simp only [hg] at h; split_ifs at h <;> cases h <;>
        exact ⟨bidx_lt (by omega) _ _ _ _, bidx_lt (by omega) _ _ _ _⟩
    | scal c a' => simp only [hg] at h; split_ifs at h
  scal_wf := by
    intro k c a h
    obtain ⟨j, r, hr, rfl⟩ := bidx_surj k
    rw [splitGate_bidx] at h
    cases hg : Ψ.gate j with
    | scal c' a' =>
      obtain ⟨hc, ha⟩ := Ψ.scal_wf j c' a' hg
      simp only [hg] at h
      split_ifs at h with h0 <;> cases h
      · exact ⟨h0, bidx_lt ha _ _ _ _⟩
      · exact ⟨h0, bidx_lt ha _ _ _ _⟩
      · exact ⟨by push Not at h0; exact neg_pos.2 (lt_of_le_of_ne h0 hc), bidx_lt ha _ _ _ _⟩
      · exact ⟨by push Not at h0; exact neg_pos.2 (lt_of_le_of_ne h0 hc), bidx_lt ha _ _ _ _⟩
    | input i => simp only [hg] at h; split_ifs at h
    | max a' b' => simp only [hg] at h; split_ifs at h
    | add a' b' => simp only [hg] at h; split_ifs at h
    | sub a' b' => simp only [hg] at h; split_ifs at h



theorem sup'_pair {α : Type} [DecidableEq α] (x y : α) (f : α → ℝ) (h : ([x, y].toFinset).Nonempty) :
    ([x, y].toFinset).sup' h f = max (f x) (f y) := by
  refine le_antisymm (sup'_le _ _ fun c hc => ?_) (max_le (le_sup' f (by simp)) (le_sup' f (by simp)))
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

section
variable (Ψ : MPC I) (o : Fin (4 * Ψ.m))

/-- The value of a gate of `splitSTC Ψ o` does not depend on the chosen output `o`. -/
theorem splitSTC_eval_indep (o' : Fin (4 * Ψ.m)) (w : I → ℝ) :
    ∀ k : Fin (4 * Ψ.m), (splitSTC Ψ o).eval w k = (splitSTC Ψ o').eval w k := by
  intro k
  induction k using WellFoundedLT.induction with
  | _ k ih =>
  have g1 : (splitSTC Ψ o).gate k = splitGate Ψ k := rfl
  have g2 : (splitSTC Ψ o').gate k = splitGate Ψ k := rfl
  cases h : splitGate Ψ k with
  | input i => rw [eval_input _ w (g1.trans h), eval_input _ w (g2.trans h)]
  | zero => rw [eval_zero _ w (g1.trans h), eval_zero _ w (g2.trans h)]
  | add a b =>
    have hab := (splitSTC Ψ o).add_wf k a b (g1.trans h)
    rw [eval_add _ w (g1.trans h), eval_add _ w (g2.trans h), ih a hab.1, ih b hab.2]
  | scal c a =>
    have ha := ((splitSTC Ψ o).scal_wf k c a (g1.trans h)).2
    rw [eval_scal _ w (g1.trans h), eval_scal _ w (g2.trans h), ih a ha]
  | max l =>
    have hl := (splitSTC Ψ o).max_wf k l (g1.trans h)
    have hne : l.toFinset.Nonempty := by
      obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hl.1; exact ⟨x, by simp [hx]⟩
    rw [eval_max _ w (g1.trans h) hne, eval_max _ w (g2.trans h) hne]
    exact sup'_congr hne rfl fun c hc => ih c (hl.2 c (List.mem_toFinset.1 hc))

theorem splitSTC_gate (j : Fin Ψ.m) (r : ℕ) (hr : r < 4) :
    (splitSTC Ψ o).gate (bidx j r hr) = splitGate Ψ (bidx j r hr) := rfl

/-- Semantics: `g_j - h_j = Ψ_j` at every gate. -/
theorem split_eval (w : I → ℝ) : ∀ j : Fin Ψ.m,
    (splitSTC Ψ o).eval w (bidx j 2 (by norm_num)) - (splitSTC Ψ o).eval w (bidx j 3 (by norm_num))
      = Ψ.eval w j := by
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
  have E : ∀ r (hr : r < 4), (splitSTC Ψ o).gate (bidx j r hr) = _ :=
    fun r hr => (splitSTC_gate Ψ o j r hr).trans (splitGate_bidx Ψ j r hr)
  cases h : Ψ.gate j with
  | input i =>
    have e2 := E 2 (by norm_num); have e3 := E 3 (by norm_num)
    simp only [h] at e2 e3; norm_num at e2 e3
    rw [meval_input Ψ w h, eval_input _ w e2, eval_zero _ w e3]; ring
  | max a b =>
    obtain ⟨ha, hb⟩ := Ψ.max_wf j a b h
    have e0 := E 0 (by norm_num); have e1 := E 1 (by norm_num)
    have e3 := E 3 (by norm_num)
    have e2 : (splitSTC Ψ o).gate (bidx j 2 (by norm_num)) =
        Gate.max ([bidx j 0 (by norm_num), bidx j 1 (by norm_num)] : List (Fin (splitSTC Ψ o).m)) := by
      rw [E 2 (by norm_num)]; simp only [h]; rfl
    simp only [h] at e0 e1 e3; norm_num at e0 e1 e3
    have hne : ([bidx j 0 (by norm_num), bidx j 1 (by norm_num)] : List (Fin (splitSTC Ψ o).m)).toFinset.Nonempty :=
      ⟨bidx j 0 (by norm_num), List.mem_toFinset.2 List.mem_cons_self⟩
    have hp : (splitSTC Ψ o).eval w (bidx j 2 (by norm_num)) = max ((splitSTC Ψ o).eval w (bidx j 0 (by norm_num)))
        ((splitSTC Ψ o).eval w (bidx j 1 (by norm_num))) := by
      rw [eval_max _ w e2 hne]; exact sup'_pair _ _ _ _
    rw [meval_max Ψ w h, hp, eval_add _ w e0, eval_add _ w e1,
      eval_add _ w e3, ← ih a ha, ← ih b hb, ← max_sub_sub_right]
    congr 1 <;> ring
  | add a b =>
    obtain ⟨ha, hb⟩ := Ψ.add_wf j a b h
    have e2 := E 2 (by norm_num); have e3 := E 3 (by norm_num)
    simp only [h] at e2 e3; norm_num at e2 e3
    rw [meval_add Ψ w h, eval_add _ w e2, eval_add _ w e3, ← ih a ha, ← ih b hb]; ring
  | sub a b =>
    obtain ⟨ha, hb⟩ := Ψ.sub_wf j a b h
    have e2 := E 2 (by norm_num); have e3 := E 3 (by norm_num)
    simp only [h] at e2 e3; norm_num at e2 e3
    rw [meval_sub Ψ w h, eval_add _ w e2, eval_add _ w e3, ← ih a ha, ← ih b hb]; ring
  | scal c a =>
    obtain ⟨hc, ha⟩ := Ψ.scal_wf j c a h
    have e2 := E 2 (by norm_num); have e3 := E 3 (by norm_num)
    simp only [h] at e2 e3; norm_num at e2 e3
    rw [meval_scal Ψ w h, ← ih a ha]
    by_cases hp : 0 < c
    · simp only [hp, if_true] at e2 e3
      rw [eval_scal _ w e2, eval_scal _ w e3]; ring
    · simp only [hp, if_false] at e2 e3
      rw [eval_scal _ w e2, eval_scal _ w e3]; ring

/-- Every gate of the split circuit has arity `≤ 2`. -/
theorem split_arity_le (k : Fin (4 * Ψ.m)) : (splitSTC Ψ o).arity k ≤ 2 := by
  obtain ⟨j, r, hr, rfl⟩ := bidx_surj k
  unfold STC.arity
  rw [(splitSTC_gate Ψ o j r hr).trans (splitGate_bidx Ψ j r hr)]
  cases Ψ.gate j <;> simp only <;> split_ifs <;> first | exact Nat.le_refl 2 | simp

/-- Size: `2·size₊ + W ≤ 8 s` (one block of four gates per gate of `Ψ`, each of arity `≤ 2`). -/
theorem split_size : 2 * (splitSTC Ψ o).sizePlus + (splitSTC Ψ o).W ≤ 8 * Ψ.m := by
  rw [← STC.sum_arity]
  calc ∑ k, (splitSTC Ψ o).arity k ≤ ∑ _k : Fin (4 * Ψ.m), 2 := sum_le_sum fun k _ => split_arity_le Ψ o k
    _ = 8 * Ψ.m := by simp; ring
end

/-- **Lemma `lem:split`** (after Hertrich–Loho, Prop. 4.2).
*Article:* let `Ψ` be a circuit with inputs `w_i`, fan-in-two gates `max, +, -` and scalar gates `z ↦ λz`, `λ ≠ 0`,
with `s` gates. Then `Ψ = g - h` for STCs `g, h` over the same inputs, and the STC for `g` has `2 size₊ + W ≤ 8s`.
*Lean:* `Ψ.m = s`; `g`, `h` are the gates `4·out+2`, `4·out+3` of one STC `splitSTC Ψ`, whose total
`2 size₊ + W` is `≤ 8s` (the bound holds for both, since they share the same gate set). -/
theorem split (Ψ : MPC I) : ∃ Cg Ch : STC I,
    (∀ w, Ψ.eval w Ψ.out = Cg.eval w Cg.out - Ch.eval w Ch.out) ∧
    2 * Cg.sizePlus + Cg.W ≤ 8 * Ψ.m ∧ 2 * Ch.sizePlus + Ch.W ≤ 8 * Ψ.m := by
  refine ⟨splitSTC Ψ (bidx Ψ.out 2 (by norm_num)), splitSTC Ψ (bidx Ψ.out 3 (by norm_num)),
    fun w => ?_, split_size _ _, split_size _ _⟩
  rw [← split_eval Ψ (bidx Ψ.out 2 (by norm_num)) w Ψ.out,
    splitSTC_eval_indep Ψ (bidx Ψ.out 2 (by norm_num)) (bidx Ψ.out 3 (by norm_num)) w (bidx Ψ.out 3 _)]
  rfl

/-- **Lemma `lem:split`, polytope part.** *Article:* if `Ψ = f_P` then `g = f_R`, `h = f_Q` with `P + Q = R`,
`Q, R ⊂ ℝ^I_{≥0}`. *Lean:* polytopes are given by finite vertex sets (`R = conv Rv`, `Q = conv Qv`, `P = conv Pv`);
`g`, `h` are support functions of `Rv`, `Qv ⊂ ℝ^I_{≥0}`, and `P + Q = R` is stated as `f_P + f_Q = f_R`
(equivalent for polytopes, support functions being additive and determining the convex body). -/
theorem split_polytope (Ψ : MPC I) (Pv : Finset (I → ℝ)) (hP : Pv.Nonempty)
    (hΨ : ∀ w, Ψ.eval w Ψ.out = Pv.sup' hP (fun x => dot x w)) :
    ∃ (Rv Qv : Finset (I → ℝ)) (hR : Rv.Nonempty) (hQ : Qv.Nonempty) (Cg Ch : STC I),
      (∀ x ∈ Rv, 0 ≤ x) ∧ (∀ x ∈ Qv, 0 ≤ x) ∧
      (∀ w, Cg.eval w Cg.out = Rv.sup' hR (fun x => dot x w)) ∧
      (∀ w, Ch.eval w Ch.out = Qv.sup' hQ (fun x => dot x w)) ∧
      2 * Cg.sizePlus + Cg.W ≤ 8 * Ψ.m ∧ 2 * Ch.sizePlus + Ch.W ≤ 8 * Ψ.m ∧
      ∀ w, Pv.sup' hP (fun x => dot x w) + Qv.sup' hQ (fun x => dot x w) = Rv.sup' hR (fun x => dot x w) := by
  set Cg := splitSTC Ψ (bidx Ψ.out 2 (by norm_num))
  set Ch := splitSTC Ψ (bidx Ψ.out 3 (by norm_num))
  refine ⟨Cg.coeff Cg.out, Ch.coeff Ch.out, Cg.coeff_nonempty _, Ch.coeff_nonempty _, Cg, Ch,
    coeff_nonneg Cg _, coeff_nonneg Ch _, fun w => eval_eq Cg w _, fun w => eval_eq Ch w _,
    split_size _ _, split_size _ _, fun w => ?_⟩
  rw [← eval_eq Cg w, ← eval_eq Ch w, ← hΨ, ← split_eval Ψ (bidx Ψ.out 2 (by norm_num)) w Ψ.out]
  rw [splitSTC_eval_indep Ψ (bidx Ψ.out 2 (by norm_num)) (bidx Ψ.out 3 (by norm_num)) w
    (bidx Ψ.out 3 (by norm_num))]
  show (splitSTC Ψ (bidx Ψ.out 2 (by norm_num))).eval w (bidx Ψ.out 2 (by norm_num))
      - (splitSTC Ψ (bidx Ψ.out 3 (by norm_num))).eval w (bidx Ψ.out 3 (by norm_num))
      + (splitSTC Ψ (bidx Ψ.out 3 (by norm_num))).eval w (bidx Ψ.out 3 (by norm_num))
      = (splitSTC Ψ (bidx Ψ.out 2 (by norm_num))).eval w (bidx Ψ.out 2 (by norm_num))
  ring

end MinkowskiSummands.E

#print axioms MinkowskiSummands.E.split
#print axioms MinkowskiSummands.E.split_polytope
