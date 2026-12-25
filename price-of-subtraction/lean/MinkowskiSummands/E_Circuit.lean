/-
# Part II — scalar tropical circuits (STC): syntax, coefficient sets, semantics

Part II of `paper/main.tex`, § 1.1 and § 2.

An STC over the variables `(w_i)_{i ∈ I}` is a list of gates `0, …, m-1`, each one an input `w_i`, the constant `0`,
a maximum gate of arbitrary (non-zero) fan-in, a binary addition gate or a scalar gate `z ↦ c z` with `c > 0`; a gate
only reads gates of smaller index (so the circuit is a DAG, gates may be shared). `size₊` is the number of addition
gates and `W` the number of wires entering maximum gates (with multiplicity).

The coefficient sets `A_g` are defined as in § 2 of the article (`A_{w_i} = {e_i}`, `A_0 = {0}`, union at a maximum
gate, Minkowski sum at an addition gate, `c • A_h` at a scalar gate), and `eval_eq` proves
`f_g(w) = max_{x ∈ A_g} ⟨x, w⟩` for the operational semantics `eval`.
-/
import Mathlib

open Finset

set_option linter.unusedSectionVars false

namespace MinkowskiSummands.E

/-- A gate of a circuit with `m` gates. -/
inductive Gate (I : Type) (m : ℕ) where
  | input : I → Gate I m
  | zero : Gate I m
  | max : List (Fin m) → Gate I m
  | add : Fin m → Fin m → Gate I m
  | scal : ℝ → Fin m → Gate I m

/-- Is this an addition gate? -/
def Gate.isAdd {I : Type} {m : ℕ} : Gate I m → Bool
  | .add _ _ => true
  | _ => false

/-- A scalar tropical circuit (Hertrich–Stargalla), with maximum gates of arbitrary fan-in. -/
structure STC (I : Type) where
  m : ℕ
  gate : Fin m → Gate I m
  out : Fin m
  max_wf : ∀ j l, gate j = .max l → l ≠ [] ∧ ∀ c ∈ l, c < j
  add_wf : ∀ j a b, gate j = .add a b → a < j ∧ b < j
  scal_wf : ∀ j c a, gate j = .scal c a → 0 < c ∧ a < j

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The coefficient set `A_g` of gate `g` (§ 2 of the article). -/
noncomputable def STC.coeff (C : STC I) (j : Fin C.m) : Finset (I → ℝ) :=
  match h : C.gate j with
  | .input i => {Pi.single i 1}
  | .zero => {0}
  | .max l => (l.toFinset.attach).biUnion (fun c =>
      have : c.1 < j := (C.max_wf j l h).2 c.1 (List.mem_toFinset.1 c.2)
      C.coeff c.1)
  | .add a b =>
      have : a < j := (C.add_wf j a b h).1
      have : b < j := (C.add_wf j a b h).2
      Finset.image₂ (· + ·) (C.coeff a) (C.coeff b)
  | .scal c a =>
      have : a < j := (C.scal_wf j c a h).2
      (C.coeff a).image (c • ·)
termination_by j

/-- The value computed by gate `j` on the input `w`. -/
noncomputable def STC.eval (C : STC I) (w : I → ℝ) (j : Fin C.m) : ℝ :=
  match h : C.gate j with
  | .input i => w i
  | .zero => 0
  | .max l => (l.toFinset.attach).sup'
      (attach_nonempty_iff.2 (List.toFinset_nonempty_iff _ |>.2 (C.max_wf j l h).1)) (fun c =>
      have : c.1 < j := (C.max_wf j l h).2 c.1 (List.mem_toFinset.1 c.2)
      C.eval w c.1)
  | .add a b =>
      have : a < j := (C.add_wf j a b h).1
      have : b < j := (C.add_wf j a b h).2
      C.eval w a + C.eval w b
  | .scal c a =>
      have : a < j := (C.scal_wf j c a h).2
      c * C.eval w a
termination_by j

/-- Number of wires entering gate `j` that are counted by `2 size₊ + W`: two for an addition gate, the fan-in for a
maximum gate, none otherwise. -/
def STC.arity (C : STC I) (j : Fin C.m) : ℕ :=
  match C.gate j with
  | .max l => l.length
  | .add _ _ => 2
  | _ => 0

/-- `size₊`: the number of addition gates. -/
def STC.sizePlus (C : STC I) : ℕ := (univ.filter fun j => (C.gate j).isAdd = true).card

/-- `W`: the number of wires entering maximum gates. -/
def STC.W (C : STC I) : ℕ := ∑ j, match C.gate j with
  | .max l => l.length
  | _ => 0

theorem STC.sum_arity (C : STC I) : ∑ j, C.arity j = 2 * C.sizePlus + C.W := by
  rw [STC.sizePlus, STC.W, card_eq_sum_ones, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [STC.arity]
  cases C.gate j <;> simp [Gate.isAdd]

section
variable (C : STC I) {j : Fin C.m}

theorem coeff_input {i : I} (h : C.gate j = .input i) : C.coeff j = {Pi.single i 1} := by
  rw [STC.coeff]; split <;> simp_all
theorem coeff_zero (h : C.gate j = .zero) : C.coeff j = {0} := by
  rw [STC.coeff]; split <;> simp_all
theorem coeff_max {l} (h : C.gate j = .max l) : C.coeff j = l.toFinset.biUnion C.coeff := by
  rw [STC.coeff]; split <;> simp_all
  rename_i h1 _; subst h1; ext x; simp
theorem coeff_add {a b} (h : C.gate j = .add a b) :
    C.coeff j = Finset.image₂ (· + ·) (C.coeff a) (C.coeff b) := by
  rw [STC.coeff]; split <;> simp_all
theorem coeff_scal {c a} (h : C.gate j = .scal c a) : C.coeff j = (C.coeff a).image (c • ·) := by
  rw [STC.coeff]; split <;> simp_all

theorem eval_input (w : I → ℝ) {i : I} (h : C.gate j = .input i) : C.eval w j = w i := by
  rw [STC.eval]; split <;> simp_all
theorem eval_zero (w : I → ℝ) (h : C.gate j = .zero) : C.eval w j = 0 := by
  rw [STC.eval]; split <;> simp_all
theorem eval_add (w : I → ℝ) {a b} (h : C.gate j = .add a b) :
    C.eval w j = C.eval w a + C.eval w b := by
  rw [STC.eval]; split <;> simp_all
theorem eval_scal (w : I → ℝ) {c a} (h : C.gate j = .scal c a) : C.eval w j = c * C.eval w a := by
  rw [STC.eval]; split <;> simp_all
theorem eval_max (w : I → ℝ) {l} (h : C.gate j = .max l) (hne : l.toFinset.Nonempty) :
    C.eval w j = l.toFinset.sup' hne (C.eval w) := by
  rw [STC.eval]; split <;> simp_all
  rename_i h1 _; subst h1
  exact le_antisymm (sup'_le _ _ fun c _ => le_sup' (C.eval w) c.2)
    (sup'_le _ _ fun c hc => le_sup' (fun c : l.toFinset => C.eval w c.1) (mem_attach _ ⟨c, hc⟩))

theorem STC.coeff_nonempty : ∀ j : Fin C.m, (C.coeff j).Nonempty := by
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
  cases h : C.gate j with
  | input i => simp [coeff_input C h]
  | zero => simp [coeff_zero C h]
  | max l =>
    rw [coeff_max C h]
    obtain ⟨hne, hlt⟩ := C.max_wf j l h
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil l hne
    exact ⟨_, mem_biUnion.2 ⟨c, List.mem_toFinset.2 hc, (ih c (hlt c hc)).choose_spec⟩⟩
  | add a b =>
    rw [coeff_add C h]
    exact (ih a (C.add_wf j a b h).1).image₂ (ih b (C.add_wf j a b h).2)
  | scal c a =>
    rw [coeff_scal C h]
    exact (ih a (C.scal_wf j c a h).2).image _

/-- `⟨x, w⟩`. -/
def dot (x w : I → ℝ) : ℝ := ∑ i, x i * w i

theorem dot_add_left (x y w : I → ℝ) : dot (x + y) w = dot x w + dot y w := by
  simp [dot, add_mul, sum_add_distrib]
theorem dot_smul_left (c : ℝ) (x w : I → ℝ) : dot (c • x) w = c * dot x w := by
  simp [dot, mul_sum, mul_assoc]

/-- **Every gate computes the support function of its coefficient set** (§ 2 of the article). -/
theorem eval_eq (w : I → ℝ) :
    ∀ j : Fin C.m, C.eval w j = (C.coeff j).sup' (C.coeff_nonempty j) (fun x => dot x w) := by
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
  cases h : C.gate j with
  | input i =>
    rw [eval_input C w h]; simp only [coeff_input C h, sup'_singleton, dot]
    simp [Pi.single_apply]
  | zero => rw [eval_zero C w h]; simp [coeff_zero C h, dot]
  | max l =>
    obtain ⟨hne, hlt⟩ := C.max_wf j l h
    have hne' : l.toFinset.Nonempty := (List.toFinset_nonempty_iff _).2 hne
    rw [eval_max C w h hne']
    simp only [coeff_max C h]
    rw [sup'_biUnion _ hne' (fun b => C.coeff_nonempty b)]
    exact sup'_congr hne' rfl fun c hc => ih c (hlt c (List.mem_toFinset.1 hc))
  | add a b =>
    rw [eval_add C w h, ih a (C.add_wf j a b h).1, ih b (C.add_wf j a b h).2]
    simp only [coeff_add C h]
    apply le_antisymm
    · obtain ⟨x, hx, hxe⟩ := exists_mem_eq_sup' (C.coeff_nonempty a) (fun x => dot x w)
      obtain ⟨y, hy, hye⟩ := exists_mem_eq_sup' (C.coeff_nonempty b) (fun x => dot x w)
      rw [hxe, hye, ← dot_add_left]
      exact le_sup' (fun x => dot x w) (mem_image₂_of_mem hx hy)
    · apply sup'_le
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_image₂.1 hz
      rw [dot_add_left]
      exact add_le_add (le_sup' (fun x => dot x w) hx) (le_sup' (fun x => dot x w) hy)
  | scal c a =>
    obtain ⟨hc, ha⟩ := C.scal_wf j c a h
    rw [eval_scal C w h, ih a ha]
    simp only [coeff_scal C h]
    rw [sup'_image]
    simp only [Function.comp_def, dot_smul_left]
    exact mul₀_sup' hc.le _ _ _
end
end MinkowskiSummands.E

#print axioms MinkowskiSummands.E.STC.sum_arity
#print axioms MinkowskiSummands.E.eval_eq
