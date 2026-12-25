/-
# Part I — the model: `(max,+,-)` circuits, formal measures, rails (`sec:model`)

Modelling conventions (see `L-ETAT.md`):
* a circuit is a term `Circ E` (inputs `var e`, binary `max`, binary `add`, unary `neg`), and *sharing*
  is accounted for by counting **distinct sub-terms**: `size C = |subs C|` (gates) and
  `wires C = ∑_{t ∈ subs C} arity t`.  A DAG circuit with `s` gates and `W` wires unfolds into a term
  with at most `s` distinct sub-terms and at most `W` wires when all `max` gates have fan-in two;
  a `max` gate of fan-in `k` becomes `k-1` binary gates (`2k-2 ≤ 2k` wires), so `W` changes by a factor
  at most `2`, which is absorbed in the absolute constant `c₀` of the article.
* `deg` = formal degree, `posDeg`/`negDeg` = `(π, η)`, `rail x z` = `(g⁺(x,z), g⁻(x,z))`.
-/
import Mathlib

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace BoundedCoefficients

/-- `(max,+,-)` circuits (terms; sharing measured by distinct sub-terms). -/
inductive Circ (E : Type) : Type
  | var : E → Circ E
  | max : Circ E → Circ E → Circ E
  | add : Circ E → Circ E → Circ E
  | neg : Circ E → Circ E
  deriving DecidableEq

namespace Circ

variable {E : Type}

theorem neg_max_eq_min_neg_aux (a b : ℝ) : -Max.max a b = Min.min (-a) (-b) := (min_neg_neg a b).symm

/-- Value of a gate on `w ∈ ℝ^E`. -/
def eval (w : E → ℝ) : Circ E → ℝ
  | var e => w e
  | max a b => Max.max (eval w a) (eval w b)
  | add a b => eval w a + eval w b
  | neg a => -eval w a

/-- Formal degree. -/
def deg : Circ E → ℕ
  | var _ => 1
  | max a b => Max.max (deg a) (deg b)
  | add a b => deg a + deg b
  | neg a => deg a

/-- The pair `(π, η)` of positive and negative degrees. -/
def pn : Circ E → ℕ × ℕ
  | var _ => (1, 0)
  | max a b => (Max.max (pn a).1 (pn b).1, Max.max (pn a).2 (pn b).2)
  | add a b => ((pn a).1 + (pn b).1, (pn a).2 + (pn b).2)
  | neg a => ((pn a).2, (pn a).1)

/-- Positive degree `π`. -/
def posDeg (C : Circ E) : ℕ := (pn C).1
/-- Negative degree `η`. -/
def negDeg (C : Circ E) : ℕ := (pn C).2

/-- Depth (fan-in two). -/
def depth : Circ E → ℕ
  | var _ => 0
  | max a b => Max.max (depth a) (depth b) + 1
  | add a b => Max.max (depth a) (depth b) + 1
  | neg a => depth a + 1

/-- Negation depth `nd`. -/
def negDepth : Circ E → ℕ
  | var _ => 0
  | max a b => Max.max (negDepth a) (negDepth b)
  | add a b => Max.max (negDepth a) (negDepth b)
  | neg a => negDepth a + 1

/-- Number of wires entering the gate. -/
def arity : Circ E → ℕ
  | var _ => 0
  | max _ _ => 2
  | add _ _ => 2
  | neg _ => 1

variable [DecidableEq E]

/-- The set of gates (distinct sub-terms). -/
def subs : Circ E → Finset (Circ E)
  | var e => {var e}
  | max a b => insert (max a b) (subs a ∪ subs b)
  | add a b => insert (add a b) (subs a ∪ subs b)
  | neg a => insert (neg a) (subs a)

/-- Size: number of gates. -/
def size (C : Circ E) : ℕ := (subs C).card
/-- Number of wires. -/
def wires (C : Circ E) : ℕ := ∑ t ∈ subs C, arity t

theorem mem_subs_self (C : Circ E) : C ∈ subs C := by
  cases C <;> simp [subs]

/-- The rails `(g⁺, g⁻)` as functions of `(x, z)`. -/
def rail (x z : E → ℝ) : Circ E → ℝ × ℝ
  | var e => (x e, z e)
  | max a b => (Max.max (rail x z a).1 (rail x z b).1, Min.min (rail x z a).2 (rail x z b).2)
  | add a b => ((rail x z a).1 + (rail x z b).1, (rail x z a).2 + (rail x z b).2)
  | neg a => ((rail x z a).2, (rail x z a).1)

/-- The positive rail `C'(x) = out⁺(x,0)`. -/
def posRail (C : Circ E) (x : E → ℝ) : ℝ := (rail x 0 C).1

/-! ### Elementary facts -/

theorem posDeg_le_deg (C : Circ E) : posDeg C ≤ deg C ∧ negDeg C ≤ deg C := by
  simp only [posDeg, negDeg]
  induction C with
  | var e => simp [pn, deg]
  | max a b ha hb => simp only [pn, deg]; omega
  | add a b ha hb => simp only [pn, deg]; omega
  | neg a ha => simp only [pn, deg]; omega

theorem one_le_deg (C : Circ E) : 1 ≤ deg C := by
  induction C with
  | var e => simp [deg]
  | max a b ha hb => simp only [deg]; omega
  | add a b ha hb => simp only [deg]; omega
  | neg a ha => simpa [deg] using ha

/-- (F1) the rails are non-decreasing in all `2N` variables. -/
theorem rail_mono {x x' z z' : E → ℝ} (hx : x ≤ x') (hz : z ≤ z') (C : Circ E) :
    (rail x z C).1 ≤ (rail x' z' C).1 ∧ (rail x z C).2 ≤ (rail x' z' C).2 := by
  induction C with
  | var e => exact ⟨hx e, hz e⟩
  | max a b ha hb =>
    simp only [rail]
    exact ⟨max_le_max ha.1 hb.1, min_le_min ha.2 hb.2⟩
  | add a b ha hb => simp only [rail]; exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩
  | neg a ha => simp only [rail]; exact ⟨ha.2, ha.1⟩

/-- (F2) `g⁺(w,-w) = g(w)` and `g⁻(w,-w) = -g(w)`. -/
theorem rail_diag (w : E → ℝ) (C : Circ E) :
    (rail w (-w) C).1 = eval w C ∧ (rail w (-w) C).2 = -eval w C := by
  induction C with
  | var e => simp [rail, eval]
  | max a b ha hb =>
    simp only [rail, eval, ha.1, hb.1, ha.2, hb.2]
    exact ⟨trivial, min_neg_neg _ _⟩
  | add a b ha hb =>
    simp only [rail, eval, ha.1, hb.1, ha.2, hb.2]; exact ⟨trivial, by ring⟩
  | neg a ha => simp only [rail, eval, ha.1, ha.2]; exact ⟨trivial, by ring⟩

/-! ### `lem:grad` — formal expansions and gradients -/

variable [Fintype E]

/-- Formal expansion `𝓕(g) ⊆ ℤ^E` (union at `max`, sums at `+`, negation at `-`). -/
def expand : Circ E → Finset (E → ℤ)
  | var e => {Pi.single e 1}
  | max a b => expand a ∪ expand b
  | add a b => Finset.image₂ (· + ·) (expand a) (expand b)
  | neg a => (expand a).image (fun v => -v)

/-- `ℓ₁`-norm of an integer vector. -/
def l1 (v : E → ℤ) : ℤ := ∑ e, |v e|

/-- Pairing `⟨v, x⟩`. -/
def pair (v : E → ℤ) (x : E → ℝ) : ℝ := ∑ e, (v e : ℝ) * x e

theorem expand_nonempty (C : Circ E) : (expand C).Nonempty := by
  induction C with
  | var e => simp [expand]
  | max a b ha hb => exact ha.mono (by simp [expand])
  | add a b ha hb => simp [expand, ha, hb]
  | neg a ha => simp [expand, ha]

theorem l1_le_deg (C : Circ E) : ∀ v ∈ expand C, l1 v ≤ deg C := by
  induction C with
  | var e =>
    intro v hv
    simp only [expand, mem_singleton] at hv
    subst hv
    simp only [l1, deg]
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  | max a b ha hb =>
    intro v hv
    simp only [expand, mem_union] at hv
    simp only [deg]
    rcases hv with hv | hv
    · exact (ha v hv).trans (by exact_mod_cast le_max_left _ _)
    · exact (hb v hv).trans (by exact_mod_cast le_max_right _ _)
  | add a b ha hb =>
    intro v hv
    simp only [expand, mem_image₂] at hv
    obtain ⟨u, hu, u', hu', rfl⟩ := hv
    simp only [deg, Nat.cast_add]
    calc l1 (u + u') ≤ l1 u + l1 u' := by
          simp only [l1, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun e _ => by simpa using abs_add_le (u e) (u' e)
      _ ≤ _ := add_le_add (ha u hu) (hb u' hu')
  | neg a ha =>
    intro v hv
    simp only [expand, mem_image] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    simpa [l1, deg] using ha u hu

theorem pair_add (u v : E → ℤ) (x : E → ℝ) : pair (u + v) x = pair u x + pair v x := by
  simp [pair, add_mul, Finset.sum_add_distrib]

theorem pair_neg (u : E → ℤ) (x : E → ℝ) : pair (-u) x = -pair u x := by
  simp [pair, Finset.sum_neg_distrib]

/-- Selection: at every point the gate equals one of the linear forms of its formal expansion. -/
theorem eval_mem_expand (x : E → ℝ) (C : Circ E) : ∃ v ∈ expand C, eval x C = pair v x := by
  induction C with
  | var e =>
    refine ⟨Pi.single e 1, by simp [expand], ?_⟩
    simp only [eval, pair]
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  | max a b ha hb =>
    obtain ⟨u, hu, hu'⟩ := ha
    obtain ⟨v, hv, hv'⟩ := hb
    simp only [eval]
    rcases le_total (eval x a) (eval x b) with h | h
    · exact ⟨v, mem_union_right _ hv, by rw [max_eq_right h, hv']⟩
    · exact ⟨u, mem_union_left _ hu, by rw [max_eq_left h, hu']⟩
  | add a b ha hb =>
    obtain ⟨u, hu, hu'⟩ := ha
    obtain ⟨v, hv, hv'⟩ := hb
    exact ⟨u + v, mem_image₂_of_mem hu hv, by simp [eval, hu', hv', pair_add]⟩
  | neg a ha =>
    obtain ⟨u, hu, hu'⟩ := ha
    exact ⟨-u, mem_image_of_mem _ hu, by simp [eval, hu', pair_neg]⟩

/-- Some input occurring in the circuit. -/
def aVar : Circ E → E
  | var e => e
  | max a _ => aVar a
  | add a _ => aVar a
  | neg a => aVar a

/-- Lipschitz bound: `|g(x) - g(y)| ≤ deg g · ‖x - y‖_∞`. -/
theorem eval_lipschitz (x y : E → ℝ) (δ : ℝ) (hδ : ∀ e, |x e - y e| ≤ δ) (C : Circ E) :
    |eval x C - eval y C| ≤ deg C * δ := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ (aVar C))
  clear hδ0
  induction C with
  | var e => simpa [eval, deg] using hδ e
  | max a b ha hb =>
    have h0 : 0 ≤ δ := (abs_nonneg _).trans (hδ (aVar a))
    simp only [eval, deg]
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    push_cast
    refine max_le (ha.trans ?_) (hb.trans ?_)
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) h0
  | add a b ha hb =>
    simp only [eval, deg]; push_cast
    calc |eval x a + eval x b - (eval y a + eval y b)|
        = |(eval x a - eval y a) + (eval x b - eval y b)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  | neg a ha =>
    simp only [eval, deg]
    rw [show -eval x a - -eval y a = -(eval x a - eval y a) by ring, abs_neg]; exact ha

/-- **`lem:grad`** (selection form).  Every gate is a continuous function which at every point
coincides with one of finitely many integer linear forms `⟨v,·⟩`, `v ∈ 𝓕(g) ⊆ ℤ^E`, all of
`ℓ₁`-norm `≤ deg g`; and `g` is `deg g`-Lipschitz for `‖·‖_∞`. -/
theorem lem_grad (C : Circ E) :
    (∀ v ∈ expand C, l1 v ≤ deg C) ∧ (∀ x, ∃ v ∈ expand C, eval x C = pair v x) ∧
    (∀ x y δ, (∀ e, |x e - y e| ≤ δ) → |eval x C - eval y C| ≤ deg C * δ) :=
  ⟨l1_le_deg C, fun x => eval_mem_expand x C, fun x y δ h => eval_lipschitz x y δ h C⟩

/-! ### `lem:sandwich` -/

/-- Unit cube. -/
def InCube (x : E → ℝ) : Prop := ∀ e, 0 ≤ x e ∧ x e ≤ 1

theorem sandwich_a {x : E → ℝ} (hx : InCube x) (C : Circ E) :
    eval x C ≤ (rail x 0 C).1 ∧ -eval x C ≤ (rail x 0 C).2 := by
  have h := rail_mono (x := x) (x' := x) (z := -x) (z' := 0) le_rfl
    (fun e => by simp only [Pi.neg_apply, Pi.zero_apply, neg_nonpos]; exact (hx e).1) C
  rw [(rail_diag x C).1, (rail_diag x C).2] at h
  exact h

theorem sandwich_b {x : E → ℝ} (hx : InCube x) (C : Circ E) :
    (rail x 0 C).1 - negDeg C ≤ eval x C ∧ (rail x 0 C).2 - posDeg C ≤ -eval x C := by
  simp only [posDeg, negDeg]
  induction C with
  | var e => simp [rail, eval, pn]; linarith [(hx e).2]
  | max a b ha hb =>
    simp only [rail, eval, pn]; push_cast
    constructor
    · rcases le_total (rail x 0 a).1 (rail x 0 b).1 with h | h
      · rw [max_eq_right h]
        have := hb.1; have : ((pn b).2 : ℝ) ≤ Max.max ((pn a).2 : ℝ) ((pn b).2) := le_max_right _ _
        have : eval x b ≤ Max.max (eval x a) (eval x b) := le_max_right _ _
        linarith
      · rw [max_eq_left h]
        have := ha.1; have : ((pn a).2 : ℝ) ≤ Max.max ((pn a).2 : ℝ) ((pn b).2) := le_max_left _ _
        have : eval x a ≤ Max.max (eval x a) (eval x b) := le_max_left _ _
        linarith
    · rw [neg_max_eq_min_neg_aux]
      have h1 : ((pn a).1 : ℝ) ≤ Max.max ((pn a).1 : ℝ) ((pn b).1) := le_max_left _ _
      have h2 : ((pn b).1 : ℝ) ≤ Max.max ((pn a).1 : ℝ) ((pn b).1) := le_max_right _ _
      refine le_min ?_ ?_
      · linarith [min_le_left (rail x 0 a).2 (rail x 0 b).2, ha.2]
      · linarith [min_le_right (rail x 0 a).2 (rail x 0 b).2, hb.2]
  | add a b ha hb =>
    simp only [rail, eval, pn]; push_cast
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  | neg a ha =>
    simp only [rail, eval, pn, neg_neg]
    exact ⟨ha.2, ha.1⟩

theorem sandwich_c {x : E → ℝ} (hx : InCube x) (C : Circ E) :
    2 * (rail x 0 C).1 - deg C ≤ eval x C ∧ 2 * (rail x 0 C).2 - deg C ≤ -eval x C := by
  induction C with
  | var e => simp [rail, eval, deg]; constructor <;> linarith [(hx e).2, (hx e).1]
  | max a b ha hb =>
    simp only [rail, eval, deg]; push_cast
    have h1 : ((deg a) : ℝ) ≤ Max.max ((deg a) : ℝ) (deg b) := le_max_left _ _
    have h2 : ((deg b) : ℝ) ≤ Max.max ((deg a) : ℝ) (deg b) := le_max_right _ _
    constructor
    · rcases le_total (rail x 0 a).1 (rail x 0 b).1 with h | h
      · rw [max_eq_right h]; linarith [hb.1, le_max_right (eval x a) (eval x b)]
      · rw [max_eq_left h]; linarith [ha.1, le_max_left (eval x a) (eval x b)]
    · rw [neg_max_eq_min_neg_aux]
      refine le_min ?_ ?_
      · linarith [min_le_left (rail x 0 a).2 (rail x 0 b).2, ha.2]
      · linarith [min_le_right (rail x 0 a).2 (rail x 0 b).2, hb.2]
  | add a b ha hb =>
    simp only [rail, eval, deg]; push_cast
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  | neg a ha =>
    simp only [rail, eval, deg, neg_neg]
    exact ⟨ha.2, ha.1⟩

/-- Boolean points. -/
def IsBool (x : E → ℝ) : Prop := ∀ e, x e = 0 ∨ x e = 1

theorem sandwich_d {x : E → ℝ} (hx : IsBool x) (C : Circ E) :
    (∃ k : ℕ, (rail x 0 C).1 = k ∧ k ≤ posDeg C) ∧ (∃ k : ℕ, (rail x 0 C).2 = k ∧ k ≤ negDeg C) := by
  simp only [posDeg, negDeg]
  induction C with
  | var e =>
    simp only [rail, pn, Pi.zero_apply]
    refine ⟨?_, ⟨0, by simp, le_rfl⟩⟩
    rcases hx e with h | h
    · exact ⟨0, by simp [h], by omega⟩
    · exact ⟨1, by simp [h], le_rfl⟩
  | max a b ha hb =>
    obtain ⟨⟨k1, hk1, hk1'⟩, ⟨k2, hk2, hk2'⟩⟩ := ha
    obtain ⟨⟨k3, hk3, hk3'⟩, ⟨k4, hk4, hk4'⟩⟩ := hb
    simp only [rail, pn, hk1, hk2, hk3, hk4]
    exact ⟨⟨Max.max k1 k3, by push_cast; rfl, by omega⟩, ⟨Min.min k2 k4, by push_cast; rfl, by omega⟩⟩
  | add a b ha hb =>
    obtain ⟨⟨k1, hk1, hk1'⟩, ⟨k2, hk2, hk2'⟩⟩ := ha
    obtain ⟨⟨k3, hk3, hk3'⟩, ⟨k4, hk4, hk4'⟩⟩ := hb
    simp only [rail, pn, hk1, hk2, hk3, hk4]
    exact ⟨⟨k1 + k3, by push_cast; rfl, by omega⟩, ⟨k2 + k4, by push_cast; rfl, by omega⟩⟩
  | neg a ha => simp only [rail, pn]; exact ⟨ha.2, ha.1⟩

/-- **`lem:sandwich`**, all four items, and the summary `C ≤ C' ≤ min(C + η, (C + Δ)/2)` on `[0,1]^E`. -/
theorem lem_sandwich (C : Circ E) :
    (∀ x, InCube x → eval x C ≤ (rail x 0 C).1 ∧ -eval x C ≤ (rail x 0 C).2) ∧
    (∀ x, InCube x → (rail x 0 C).1 - negDeg C ≤ eval x C ∧ (rail x 0 C).2 - posDeg C ≤ -eval x C) ∧
    (∀ x, InCube x → 2 * (rail x 0 C).1 - deg C ≤ eval x C ∧ 2 * (rail x 0 C).2 - deg C ≤ -eval x C) ∧
    (∀ x, IsBool x → (∃ k : ℕ, (rail x 0 C).1 = k ∧ k ≤ posDeg C) ∧
      (∃ k : ℕ, (rail x 0 C).2 = k ∧ k ≤ negDeg C)) ∧
    (∀ x, InCube x → eval x C ≤ posRail C x ∧
      posRail C x ≤ Min.min (eval x C + negDeg C) ((eval x C + deg C) / 2)) := by
  refine ⟨fun x hx => sandwich_a hx C, fun x hx => sandwich_b hx C, fun x hx => sandwich_c hx C,
    fun x hx => sandwich_d hx C, fun x hx => ⟨(sandwich_a hx C).1, le_min ?_ ?_⟩⟩
  · linarith [(sandwich_b hx C).1, show posRail C x = (rail x 0 C).1 from rfl]
  · linarith [(sandwich_c hx C).1, show posRail C x = (rail x 0 C).1 from rfl]

end Circ

end BoundedCoefficients

#print axioms BoundedCoefficients.Circ.lem_grad
#print axioms BoundedCoefficients.Circ.lem_sandwich
