/-
# Paper A1 (spanning trees): circuits with sharing, coefficient sets, walk, criterion

Model: `Circ I`, a scalar tropical circuit (`def:stc`) given as a DAG in topological order:
gate `k` is `var i`, `zero`, `max s` (`s` a nonempty finite set of earlier gates: arbitrary
fan-in), `add a b` (two earlier gates, possibly equal) or `smul c a` (`c > 0`).
`sizePlus` = number of `add` gates (all of them, reachable from the output or not).
-/
import Mathlib

open Finset

set_option linter.unusedSectionVars false

namespace TropicalSpanningTrees.A

/-- Kind of gate number `k`: its inputs are earlier gates, i.e. elements of `Fin k`. -/
inductive Kind (I : Type) (k : ℕ) : Type
  | var (i : I)
  | zero
  | max (s : Finset (Fin k)) (hs : s.Nonempty)
  | add (a b : Fin k)
  | smul (c : ℝ) (hc : 0 < c) (a : Fin k)

/-- A scalar tropical circuit (`def:stc`): a DAG given in topological order, with an output gate. -/
structure Circ (I : Type) where
  size : ℕ
  kind : (k : Fin size) → Kind I k
  out : Fin size

variable {I : Type}

namespace Circ

/-- An input `a : Fin k` of gate `k`, seen as a gate of the circuit. -/
def lift (Φ : Circ I) {k : Fin Φ.size} (a : Fin k) : Fin Φ.size := ⟨a.val, a.2.trans k.2⟩

theorem lift_lt (Φ : Circ I) {k : Fin Φ.size} (a : Fin k) : (Φ.lift a).val < k.val := a.2

/-- The function `f_k` computed by gate `k`. -/
noncomputable def eval (Φ : Circ I) (w : I → ℝ) (k : Fin Φ.size) : ℝ :=
  match Φ.kind k with
  | .var i => w i
  | .zero => 0
  | .max s hs => s.sup' hs (fun a => eval Φ w (Φ.lift a))
  | .add a b => eval Φ w (Φ.lift a) + eval Φ w (Φ.lift b)
  | .smul c _ a => c * eval Φ w (Φ.lift a)
termination_by k.val
decreasing_by all_goals exact Φ.lift_lt _

/-- The function computed by the circuit, `Φ(w) = f_out(w)`. -/
noncomputable def value (Φ : Circ I) (w : I → ℝ) : ℝ := Φ.eval w Φ.out

def isAdd (Φ : Circ I) (k : Fin Φ.size) : Bool :=
  match Φ.kind k with
  | .add _ _ => true
  | _ => false

def isInput (Φ : Circ I) (k : Fin Φ.size) : Bool :=
  match Φ.kind k with
  | .var _ => true
  | .zero => true
  | _ => false

/-- The addition gates. -/
def addGates (Φ : Circ I) : Finset (Fin Φ.size) := univ.filter (fun k => Φ.isAdd k)

/-- `size₊(Φ)`: the number of addition gates. -/
def sizePlus (Φ : Circ I) : ℕ := Φ.addGates.card

/-- The (one or two) inputs of an addition gate; empty for other gates. -/
def addInputs (Φ : Circ I) (k : Fin Φ.size) : Finset (Fin Φ.size) :=
  match Φ.kind k with
  | .add a b => {Φ.lift a, Φ.lift b}
  | _ => ∅

/-- `𝒢_top`: the output gate and the inputs of addition gates. -/
def Gtop (Φ : Circ I) : Finset (Fin Φ.size) := insert Φ.out (univ.biUnion Φ.addInputs)

/-- `𝒢_src`: addition gates and input gates. -/
def Gsrc (Φ : Circ I) : Finset (Fin Φ.size) := univ.filter (fun k => Φ.isAdd k || Φ.isInput k)

/-- `𝒢_A = 𝒢_top ∪ {+ gates}`. -/
def GA (Φ : Circ I) : Finset (Fin Φ.size) := Φ.Gtop ∪ Φ.addGates

theorem card_addInputs_le (Φ : Circ I) (k : Fin Φ.size) : (Φ.addInputs k).card ≤ 2 := by
  unfold addInputs
  split
  · exact card_le_two
  · simp

theorem addInputs_eq_empty (Φ : Circ I) (k : Fin Φ.size) (hk : Φ.isAdd k = false) :
    Φ.addInputs k = ∅ := by
  unfold addInputs; unfold isAdd at hk
  split
  · next h => rw [h] at hk; simp at hk
  · rfl

theorem card_Gtop_le (Φ : Circ I) : Φ.Gtop.card ≤ 2 * Φ.sizePlus + 1 := by
  unfold Gtop
  refine (card_insert_le _ _).trans ?_
  have : univ.biUnion Φ.addInputs = Φ.addGates.biUnion Φ.addInputs := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, addGates, mem_filter]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_, hk⟩
      by_contra h
      rw [addInputs_eq_empty Φ k (by simpa using h)] at hk; simp at hk
    · rintro ⟨k, -, hk⟩; exact ⟨k, hk⟩
  rw [this]
  have := card_biUnion_le (s := Φ.addGates) (t := Φ.addInputs)
  have h2 : ∑ k ∈ Φ.addGates, (Φ.addInputs k).card ≤ ∑ _k ∈ Φ.addGates, 2 :=
    sum_le_sum fun k _ => Φ.card_addInputs_le k
  simp only [sum_const, smul_eq_mul] at h2
  unfold sizePlus; omega

theorem card_GA_le (Φ : Circ I) : Φ.GA.card ≤ 3 * Φ.sizePlus + 1 := by
  unfold GA
  have := card_union_le Φ.Gtop Φ.addGates
  have := Φ.card_Gtop_le
  unfold sizePlus at *; omega

theorem out_mem_Gtop (Φ : Circ I) : Φ.out ∈ Φ.Gtop := mem_insert_self _ _

theorem lift_mem_Gtop_left (Φ : Circ I) {k : Fin Φ.size} {a b : Fin k}
    (h : Φ.kind k = .add a b) : Φ.lift a ∈ Φ.Gtop := by
  unfold Gtop; apply mem_insert_of_mem; rw [mem_biUnion]
  refine ⟨k, mem_univ _, ?_⟩; unfold addInputs; rw [h]; simp

theorem lift_mem_Gtop_right (Φ : Circ I) {k : Fin Φ.size} {a b : Fin k}
    (h : Φ.kind k = .add a b) : Φ.lift b ∈ Φ.Gtop := by
  unfold Gtop; apply mem_insert_of_mem; rw [mem_biUnion]
  refine ⟨k, mem_univ _, ?_⟩; unfold addInputs; rw [h]; simp

theorem mem_addGates (Φ : Circ I) {k : Fin Φ.size} {a b : Fin k} (h : Φ.kind k = .add a b) :
    k ∈ Φ.addGates := by
  unfold addGates isAdd; simp [h]

theorem mem_Gsrc_of_add (Φ : Circ I) {k : Fin Φ.size} {a b : Fin k} (h : Φ.kind k = .add a b) :
    k ∈ Φ.Gsrc := by
  unfold Gsrc isAdd; simp [h]

/-! ### Values of the gates -/

theorem eval_var (Φ : Circ I) (w : I → ℝ) {k : Fin Φ.size} {i : I} (h : Φ.kind k = .var i) :
    Φ.eval w k = w i := by rw [eval, h]

theorem eval_zero (Φ : Circ I) (w : I → ℝ) {k : Fin Φ.size} (h : Φ.kind k = .zero) :
    Φ.eval w k = 0 := by rw [eval, h]

theorem eval_max (Φ : Circ I) (w : I → ℝ) {k : Fin Φ.size} {s : Finset (Fin k)} {hs : s.Nonempty}
    (h : Φ.kind k = .max s hs) : Φ.eval w k = s.sup' hs (fun a => Φ.eval w (Φ.lift a)) := by
  rw [eval, h]

theorem eval_add (Φ : Circ I) (w : I → ℝ) {k : Fin Φ.size} {a b : Fin k}
    (h : Φ.kind k = .add a b) : Φ.eval w k = Φ.eval w (Φ.lift a) + Φ.eval w (Φ.lift b) := by
  rw [eval, h]

theorem eval_smul (Φ : Circ I) (w : I → ℝ) {k : Fin Φ.size} {c : ℝ} {hc : 0 < c} {a : Fin k}
    (h : Φ.kind k = .smul c hc a) : Φ.eval w k = c * Φ.eval w (Φ.lift a) := by
  rw [eval, h]


/-! ### Coefficient sets (§ Coefficient sets) and `lem:sets` -/

variable [Fintype I] [DecidableEq I]

/-- The coefficient set `A_k ⊂ ℝ^I_{≥0}` of gate `k`. -/
noncomputable def A (Φ : Circ I) (k : Fin Φ.size) : Finset (I → ℝ) :=
  match Φ.kind k with
  | .var i => {Pi.single i 1}
  | .zero => {0}
  | .max s _ => s.biUnion (fun a => A Φ (Φ.lift a))
  | .add a b => image₂ (· + ·) (A Φ (Φ.lift a)) (A Φ (Φ.lift b))
  | .smul c _ a => (A Φ (Φ.lift a)).image (c • ·)
termination_by k.val
decreasing_by all_goals exact Φ.lift_lt _

theorem A_var (Φ : Circ I) {k : Fin Φ.size} {i : I} (h : Φ.kind k = .var i) :
    Φ.A k = {Pi.single i 1} := by rw [A, h]

theorem A_zero (Φ : Circ I) {k : Fin Φ.size} (h : Φ.kind k = .zero) : Φ.A k = {0} := by
  rw [A, h]

theorem A_max (Φ : Circ I) {k : Fin Φ.size} {s : Finset (Fin k)} {hs : s.Nonempty}
    (h : Φ.kind k = .max s hs) : Φ.A k = s.biUnion (fun a => Φ.A (Φ.lift a)) := by rw [A, h]

theorem A_add (Φ : Circ I) {k : Fin Φ.size} {a b : Fin k} (h : Φ.kind k = .add a b) :
    Φ.A k = image₂ (· + ·) (Φ.A (Φ.lift a)) (Φ.A (Φ.lift b)) := by rw [A, h]

theorem A_smul (Φ : Circ I) {k : Fin Φ.size} {c : ℝ} {hc : 0 < c} {a : Fin k}
    (h : Φ.kind k = .smul c hc a) : Φ.A k = (Φ.A (Φ.lift a)).image (c • ·) := by rw [A, h]

/-- The pairing `⟨x, w⟩`. -/
def dot (x w : I → ℝ) : ℝ := ∑ i, x i * w i

theorem dot_add (x y w : I → ℝ) : dot (x + y) w = dot x w + dot y w := by
  simp [dot, add_mul, sum_add_distrib]

theorem dot_smul (c : ℝ) (x w : I → ℝ) : dot (c • x) w = c * dot x w := by
  simp [dot, mul_sum, mul_assoc]

theorem A_nonempty (Φ : Circ I) (k : Fin Φ.size) : (Φ.A k).Nonempty := by
  rcases h : Φ.kind k with i | _ | ⟨s, hs⟩ | ⟨a, b⟩ | ⟨c, hc, a⟩
  · rw [Φ.A_var h]; simp
  · rw [Φ.A_zero h]; simp
  · rw [Φ.A_max h]; obtain ⟨a, ha⟩ := hs
    exact ⟨_, mem_biUnion.2 ⟨a, ha, (A_nonempty Φ (Φ.lift a)).choose_spec⟩⟩
  · rw [Φ.A_add h]; exact (A_nonempty Φ _).image₂ (A_nonempty Φ _)
  · rw [Φ.A_smul h]; exact (A_nonempty Φ _).image _
termination_by k.val
decreasing_by all_goals exact Φ.lift_lt _

/-- Coefficient vectors are nonnegative. -/
theorem A_nonneg (Φ : Circ I) (k : Fin Φ.size) : ∀ x ∈ Φ.A k, 0 ≤ x := by
  intro x hx
  rcases h : Φ.kind k with i | _ | ⟨s, hs⟩ | ⟨a, b⟩ | ⟨c, hc, a⟩
  · rw [Φ.A_var h, mem_singleton] at hx; subst hx
    intro j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · rw [Φ.A_zero h, mem_singleton] at hx; subst hx; exact le_rfl
  · rw [Φ.A_max h, mem_biUnion] at hx; obtain ⟨a, -, ha⟩ := hx
    exact A_nonneg Φ (Φ.lift a) x ha
  · rw [Φ.A_add h, mem_image₂] at hx; obtain ⟨y, hy, z, hz, rfl⟩ := hx
    exact add_nonneg (A_nonneg Φ _ y hy) (A_nonneg Φ _ z hz)
  · rw [Φ.A_smul h, mem_image] at hx; obtain ⟨y, hy, rfl⟩ := hx
    exact smul_nonneg hc.le (A_nonneg Φ _ y hy)
termination_by k.val
decreasing_by all_goals exact Φ.lift_lt _

/-- `lem:sets`, in the form « `f_k(w)` is the greatest value of `⟨x,w⟩` on `A_k` ». -/
theorem isGreatest_eval (Φ : Circ I) (w : I → ℝ) (k : Fin Φ.size) :
    (∀ x ∈ Φ.A k, dot x w ≤ Φ.eval w k) ∧ ∃ x ∈ Φ.A k, dot x w = Φ.eval w k := by
  rcases h : Φ.kind k with i | _ | ⟨s, hs⟩ | ⟨a, b⟩ | ⟨c, hc, a⟩
  · rw [Φ.A_var h, Φ.eval_var w h]
    refine ⟨?_, Pi.single i 1, by simp, by simp [dot, Pi.single_apply]⟩
    intro x hx; rw [mem_singleton] at hx; subst hx; simp [dot, Pi.single_apply]
  · rw [Φ.A_zero h, Φ.eval_zero w h]
    refine ⟨?_, 0, by simp, by simp [dot]⟩
    intro x hx; rw [mem_singleton] at hx; subst hx; simp [dot]
  · rw [Φ.A_max h, Φ.eval_max w h]
    refine ⟨?_, ?_⟩
    · intro x hx; rw [mem_biUnion] at hx; obtain ⟨a, ha, hx⟩ := hx
      exact ((isGreatest_eval Φ w (Φ.lift a)).1 x hx).trans
        (le_sup' (fun a => Φ.eval w (Φ.lift a)) ha)
    · obtain ⟨a, ha, hmax⟩ := exists_mem_eq_sup' hs (fun a => Φ.eval w (Φ.lift a))
      obtain ⟨x, hx, hxe⟩ := (isGreatest_eval Φ w (Φ.lift a)).2
      exact ⟨x, mem_biUnion.2 ⟨a, ha, hx⟩, by rw [hmax, hxe]⟩
  · rw [Φ.A_add h, Φ.eval_add w h]
    obtain ⟨ha, xa, hxa, exa⟩ := isGreatest_eval Φ w (Φ.lift a)
    obtain ⟨hb, xb, hxb, exb⟩ := isGreatest_eval Φ w (Φ.lift b)
    refine ⟨?_, xa + xb, mem_image₂_of_mem hxa hxb, by rw [dot_add, exa, exb]⟩
    intro x hx; rw [mem_image₂] at hx; obtain ⟨y, hy, z, hz, rfl⟩ := hx
    rw [dot_add]; exact add_le_add (ha y hy) (hb z hz)
  · rw [Φ.A_smul h, Φ.eval_smul w h]
    obtain ⟨ha, xa, hxa, exa⟩ := isGreatest_eval Φ w (Φ.lift a)
    refine ⟨?_, c • xa, mem_image_of_mem _ hxa, by rw [dot_smul, exa]⟩
    intro x hx; rw [mem_image] at hx; obtain ⟨y, hy, rfl⟩ := hx
    rw [dot_smul]; exact mul_le_mul_of_nonneg_left (ha y hy) hc.le
termination_by k.val
decreasing_by all_goals exact Φ.lift_lt _

/-- **`lem:sets`.** For every gate `k` and every `w ∈ ℝ^I`, `f_k(w) = max_{x ∈ A_k} ⟨x, w⟩`. -/
theorem eval_eq_sup' (Φ : Circ I) (w : I → ℝ) (k : Fin Φ.size) :
    Φ.eval w k = (Φ.A k).sup' (Φ.A_nonempty k) (fun x => dot x w) := by
  obtain ⟨h1, x, hx, hxe⟩ := Φ.isGreatest_eval w k
  apply le_antisymm
  · rw [← hxe]; exact le_sup' (fun x => dot x w) hx
  · exact sup'_le _ _ h1


/-! ### Substitution (`lem:subst`), in the form used by the walk

`Good u k x` says: `x ∈ A_k`, and there are `α > 0`, `y ≥ 0` with `u = α x + y` and `α x' + y ∈ A_out`
for every `x' ∈ A_k`.  This is the conclusion of `lem:subst` at a node labelled `(k, x)`; the lemmas
`Good_out`, `Good_max`, `Good_smul`, `Good_add` are the induction steps of its proof (root, `max`
gate, scalar gate, `+` gate).  The statement with derivation trees (`def:derivation`) is `TropicalSpanningTrees.A.Circ.subst` in `A_STMain.lean`. -/

def Good (Φ : Circ I) (u : I → ℝ) (k : Fin Φ.size) (x : I → ℝ) : Prop :=
  x ∈ Φ.A k ∧ ∃ α : ℝ, 0 < α ∧ ∃ y : I → ℝ, 0 ≤ y ∧ u = α • x + y ∧
    ∀ x' ∈ Φ.A k, α • x' + y ∈ Φ.A Φ.out

theorem Good_out (Φ : Circ I) {u : I → ℝ} (hu : u ∈ Φ.A Φ.out) : Φ.Good u Φ.out u :=
  ⟨hu, 1, one_pos, 0, le_rfl, by simp, fun x' hx' => by simpa using hx'⟩

theorem Good_max (Φ : Circ I) {u x : I → ℝ} {k : Fin Φ.size} {s : Finset (Fin k)} {hs : s.Nonempty}
    (h : Φ.kind k = .max s hs) (hg : Φ.Good u k x) : ∃ a ∈ s, Φ.Good u (Φ.lift a) x := by
  obtain ⟨hx, α, hα, y, hy, hu, hsub⟩ := hg
  rw [Φ.A_max h, mem_biUnion] at hx
  obtain ⟨a, ha, hxa⟩ := hx
  refine ⟨a, ha, hxa, α, hα, y, hy, hu, fun x' hx' => hsub x' ?_⟩
  rw [Φ.A_max h]; exact mem_biUnion.2 ⟨a, ha, hx'⟩

theorem Good_smul (Φ : Circ I) {u x : I → ℝ} {k : Fin Φ.size} {c : ℝ} {hc : 0 < c} {a : Fin k}
    (h : Φ.kind k = .smul c hc a) (hg : Φ.Good u k x) :
    ∃ x₀, x = c • x₀ ∧ Φ.Good u (Φ.lift a) x₀ := by
  obtain ⟨hx, α, hα, y, hy, hu, hsub⟩ := hg
  rw [Φ.A_smul h, mem_image] at hx
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  refine ⟨x₀, rfl, hx₀, α * c, mul_pos hα hc, y, hy, by rw [hu, smul_smul], fun x' hx' => ?_⟩
  have := hsub (c • x') (by rw [Φ.A_smul h]; exact mem_image_of_mem _ hx')
  rwa [smul_smul] at this

theorem Good_add (Φ : Circ I) {u x : I → ℝ} {k : Fin Φ.size} {a b : Fin k}
    (h : Φ.kind k = .add a b) (hg : Φ.Good u k x) :
    ∃ x₁ x₂, x = x₁ + x₂ ∧ Φ.Good u (Φ.lift a) x₁ ∧ Φ.Good u (Φ.lift b) x₂ := by
  obtain ⟨hx, α, hα, y, hy, hu, hsub⟩ := hg
  rw [Φ.A_add h, mem_image₂] at hx
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
  refine ⟨x₁, x₂, rfl, ⟨hx₁, α, hα, α • x₂ + y, ?_, ?_, ?_⟩, ⟨hx₂, α, hα, α • x₁ + y, ?_, ?_, ?_⟩⟩
  · exact add_nonneg (smul_nonneg hα.le (Φ.A_nonneg _ x₂ hx₂)) hy
  · rw [hu, smul_add, add_assoc]
  · intro x' hx'
    have := hsub (x' + x₂) (by rw [Φ.A_add h]; exact mem_image₂_of_mem hx' hx₂)
    rwa [smul_add, add_assoc] at this
  · exact add_nonneg (smul_nonneg hα.le (Φ.A_nonneg _ x₁ hx₁)) hy
  · rw [hu, smul_add]; abel
  · intro x' hx'
    have := hsub (x₁ + x') (by rw [Φ.A_add h]; exact mem_image₂_of_mem hx₁ hx')
    rw [smul_add] at this
    convert this using 1; abel

/-! ### Tests -/

/-- Indicator vector `𝟙_F`. -/
def ind (F : Finset I) : I → ℝ := fun i => if i ∈ F then 1 else 0

theorem dot_ind (x : I → ℝ) (F : Finset I) : dot x (ind F) = ∑ i ∈ F, x i := by
  simp [dot, ind, mul_ite, sum_ite_mem]

/-- The reduced tests `(eq:tests3)` for `(𝒯, 𝒞)`; the members of `𝒯` have `d` elements.
(No matroid structure is assumed: `𝒯` and `𝒞` are arbitrary finite families.) -/
structure ReducedTests (Φ : Circ I) (𝒯 𝒞 : Finset (Finset I)) (d : ℕ) : Prop where
  card_basis : ∀ B ∈ 𝒯, B.card = d
  single : ∀ e : I, Φ.value (ind {e}) ≤ 1
  circuit : ∀ Q ∈ 𝒞, Φ.value (ind Q) ≤ (Q.card : ℝ) - 1
  basis : ∀ B ∈ 𝒯, (d : ℝ) ≤ Φ.value (ind B)

/-- The tests `(eq:tests)`: the reduced tests and `Φ(𝟙_E) ≤ d`. -/
structure Tests (Φ : Circ I) (𝒯 𝒞 : Finset (Finset I)) (d : ℕ) : Prop
    extends ReducedTests Φ 𝒯 𝒞 d where
  all : Φ.value (ind univ) ≤ d

theorem le_value (Φ : Circ I) {u : I → ℝ} (hu : u ∈ Φ.A Φ.out) (F : Finset I) :
    ∑ e ∈ F, u e ≤ Φ.value (ind F) := by
  rw [← dot_ind]; exact (Φ.isGreatest_eval (ind F) Φ.out).1 u hu

/-- **`lem:Q3`.** -/
theorem Q3 (Φ : Circ I) {𝒯 𝒞 : Finset (Finset I)} {d : ℕ} (hT : Φ.ReducedTests 𝒯 𝒞 d) :
    (∀ u ∈ Φ.A Φ.out, ∀ e, 0 ≤ u e ∧ u e ≤ 1) ∧
    (∀ u ∈ Φ.A Φ.out, ∀ Q ∈ 𝒞, ∑ e ∈ Q, u e ≤ (Q.card : ℝ) - 1) ∧
    (∀ B ∈ 𝒯, ∃ u ∈ Φ.A Φ.out, ∀ e ∈ B, u e = 1) ∧
    (∀ B ∈ 𝒯, ∀ u ∈ Φ.A Φ.out, (∀ e ∈ B, u e = 1) →
      ∀ Q ∈ 𝒞, ∀ f ∈ Q, Q.erase f ⊆ B → u f = 0 ∧ ∑ e ∈ Q, u e = (Q.card : ℝ) - 1) := by
  have h1 : ∀ u ∈ Φ.A Φ.out, ∀ e, 0 ≤ u e ∧ u e ≤ 1 := fun u hu e =>
    ⟨Φ.A_nonneg _ u hu e, by simpa using (Φ.le_value hu {e}).trans (hT.single e)⟩
  have h2 : ∀ u ∈ Φ.A Φ.out, ∀ Q ∈ 𝒞, ∑ e ∈ Q, u e ≤ (Q.card : ℝ) - 1 := fun u hu Q hQ =>
    (Φ.le_value hu Q).trans (hT.circuit Q hQ)
  refine ⟨h1, h2, ?_, ?_⟩
  · intro B hB
    obtain ⟨-, u, hu, hue⟩ := Φ.isGreatest_eval (ind B) Φ.out
    refine ⟨u, hu, ?_⟩
    rw [dot_ind] at hue
    have hsum : (B.card : ℝ) ≤ ∑ e ∈ B, u e := by
      rw [hue, hT.card_basis B hB]; exact hT.basis B hB
    have hle1 : ∀ e ∈ B, u e ≤ 1 := fun e _ => (h1 u hu e).2
    by_contra hne
    push Not at hne
    obtain ⟨e₀, he₀, hne₀⟩ := hne
    have hlt : ∑ e ∈ B, u e < ∑ e ∈ B, (1 : ℝ) :=
      sum_lt_sum hle1 ⟨e₀, he₀, lt_of_le_of_ne (hle1 e₀ he₀) hne₀⟩
    simp at hlt
    linarith
  · intro B _ u hu hB Q hQ f hf hsub
    have hcard : ((Q.erase f).card : ℝ) = (Q.card : ℝ) - 1 := by
      rw [card_erase_of_mem hf, Nat.cast_sub (one_le_card.2 ⟨f, hf⟩)]; simp
    have hsplit : ∑ e ∈ Q, u e = u f + ∑ e ∈ Q.erase f, u e := (add_sum_erase Q u hf).symm
    have hrest : ∑ e ∈ Q.erase f, u e = (Q.card : ℝ) - 1 := by
      rw [← hcard, card_eq_sum_ones, Nat.cast_sum]
      exact sum_congr rfl fun e he => by simp [hB e (hsub he)]
    have hQ' := h2 u hu Q hQ
    have hf0 : 0 ≤ u f := (h1 u hu f).1
    exact ⟨by linarith, by linarith⟩

/-- **`lem:Q`.** Under the (full) tests, every `u ∈ A_out` has `0 ≤ u_e ≤ 1`, `u(C) ≤ |C| - 1`,
`u(E) ≤ d`, and `𝟙_B ∈ A_out` for every `B ∈ 𝒯`. -/
theorem Q (Φ : Circ I) {𝒯 𝒞 : Finset (Finset I)} {d : ℕ} (hT : Φ.Tests 𝒯 𝒞 d) :
    (∀ u ∈ Φ.A Φ.out, ∀ e, 0 ≤ u e ∧ u e ≤ 1) ∧
    (∀ u ∈ Φ.A Φ.out, ∀ Q ∈ 𝒞, ∑ e ∈ Q, u e ≤ (Q.card : ℝ) - 1) ∧
    (∀ u ∈ Φ.A Φ.out, ∑ e, u e ≤ d) ∧
    (∀ B ∈ 𝒯, ind B ∈ Φ.A Φ.out) := by
  obtain ⟨h1, h2, h3, -⟩ := Φ.Q3 hT.toReducedTests
  have h4 : ∀ u ∈ Φ.A Φ.out, ∑ e, u e ≤ d := fun u hu => (Φ.le_value hu univ).trans hT.all
  refine ⟨h1, h2, h4, fun B hB => ?_⟩
  obtain ⟨u, hu, hB1⟩ := h3 B hB
  convert hu using 1
  funext e
  by_cases he : e ∈ B
  · simp [ind, he, hB1 e he]
  · -- `u(E) ≤ d = |B| = u(B)` and `u ≥ 0` force `u_e = 0` off `B`
    have hsum := h4 u hu
    have hB' : ∑ e ∈ B, u e = d := by
      rw [← hT.card_basis B hB, card_eq_sum_ones, Nat.cast_sum]
      exact sum_congr rfl fun e he => by simp [hB1 e he]
    have hsplit : ∑ e, u e = ∑ e ∈ B, u e + ∑ e ∈ univ \ B, u e := by
      rw [add_comm, sum_sdiff (subset_univ B)]
    have hrest : ∑ e ∈ univ \ B, u e = 0 := by
      have h0 : 0 ≤ ∑ e ∈ univ \ B, u e := sum_nonneg fun e _ => (h1 u hu e).1
      linarith
    rw [sum_eq_zero_iff_of_nonneg (fun e _ => (h1 u hu e).1)] at hrest
    simp [ind, he, hrest e (by simp [he])]

/-! ### Profiles -/

/-- `p^k_e = max_{x ∈ A_k} x_e`. -/
noncomputable def p (Φ : Circ I) (k : Fin Φ.size) (e : I) : ℝ :=
  (Φ.A k).sup' (Φ.A_nonempty k) (fun x => x e)

/-- `μ^k(C) = max_{x ∈ A_k} x(C)`. -/
noncomputable def μ (Φ : Circ I) (k : Fin Φ.size) (Q : Finset I) : ℝ :=
  (Φ.A k).sup' (Φ.A_nonempty k) (fun x => ∑ e ∈ Q, x e)

/-- The red set `R_k = {e : p^k_e > 0}`. -/
noncomputable def R (Φ : Circ I) (k : Fin Φ.size) : Finset I := univ.filter (fun e => 0 < Φ.p k e)

theorem le_p (Φ : Circ I) {k : Fin Φ.size} {x : I → ℝ} (hx : x ∈ Φ.A k) (e : I) : x e ≤ Φ.p k e :=
  le_sup' (fun x => x e) hx

theorem p_nonneg (Φ : Circ I) (k : Fin Φ.size) (e : I) : 0 ≤ Φ.p k e := by
  obtain ⟨x, hx⟩ := Φ.A_nonempty k
  exact (Φ.A_nonneg k x hx e).trans (Φ.le_p hx e)

theorem mem_R_of_pos (Φ : Circ I) {k : Fin Φ.size} {x : I → ℝ} (hx : x ∈ Φ.A k) {e : I}
    (he : 0 < x e) : e ∈ Φ.R k := by
  simp only [R, mem_filter, mem_univ, true_and]; exact he.trans_le (Φ.le_p hx e)

theorem exists_of_mem_R (Φ : Circ I) {k : Fin Φ.size} {e : I} (he : e ∈ Φ.R k) :
    ∃ x ∈ Φ.A k, 0 < x e := by
  simp only [R, mem_filter, mem_univ, true_and] at he
  obtain ⟨x, hx, hxe⟩ := exists_mem_eq_sup' (Φ.A_nonempty k) (fun x => x e)
  exact ⟨x, hx, by rw [p, hxe] at he; exact he⟩

theorem R_add_subset (Φ : Circ I) {k : Fin Φ.size} {a b : Fin k} (h : Φ.kind k = .add a b) :
    Φ.R k ⊆ Φ.R (Φ.lift a) ∪ Φ.R (Φ.lift b) := by
  intro e he
  obtain ⟨x, hx, hxe⟩ := Φ.exists_of_mem_R he
  rw [Φ.A_add h, mem_image₂] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  simp only [Pi.add_apply] at hxe
  rw [mem_union]
  by_cases hye : 0 < y e
  · exact Or.inl (Φ.mem_R_of_pos hy hye)
  · have : 0 < z e := by linarith [Φ.A_nonneg _ y hy e]
    exact Or.inr (Φ.mem_R_of_pos hz this)

theorem R_input (Φ : Circ I) {k : Fin Φ.size} (hk : Φ.isInput k = true) :
    Φ.R k = ∅ ∨ ∃ e, Φ.R k = {e} := by
  unfold isInput at hk
  rcases h : Φ.kind k with i | _ | ⟨s, hs⟩ | ⟨a, b⟩ | ⟨c, hc, a⟩ <;> rw [h] at hk <;> simp at hk
  · right; refine ⟨i, ?_⟩
    ext e
    simp only [R, p, Φ.A_var h, sup'_singleton, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases he : e = i
    · subst he; simp
    · simp [he]
  · left; ext e
    simp [R, p, Φ.A_zero h]

theorem card_R_input (Φ : Circ I) {k : Fin Φ.size} (hk : Φ.isInput k = true) :
    (Φ.R k).card ≤ 1 := by
  rcases Φ.R_input hk with h | ⟨e, h⟩ <;> simp [h]

/-- Admissibility of `B` for a profile `(p, μ)`: no forbidden pair `(C, f)` with `C ∖ {f} ⊆ B`. -/
def Admissible (p : I → ℝ) (μ : Finset I → ℝ) (𝒞 : Finset (Finset I)) (B : Finset I) : Prop :=
  ∀ Q ∈ 𝒞, ∀ f ∈ Q, Q.erase f ⊆ B → ∑ e ∈ Q.erase f, p e = μ Q

/-- **`lem:profile3`** at a node: (a) `x_e = p^k_e` on `B`; (b) `x_f = 0` and `p^k(C ∖ {f}) = μ^k(C)`
whenever `C ∖ {f} ⊆ B`; in particular `B` is admissible for `(p^k, μ^k)`. -/
theorem profile3 (Φ : Circ I) {𝒯 𝒞 : Finset (Finset I)} {d : ℕ} (hT : Φ.ReducedTests 𝒯 𝒞 d)
    {B : Finset I} (hB : B ∈ 𝒯) {u : I → ℝ} (huA : u ∈ Φ.A Φ.out) (hBu : ∀ e ∈ B, u e = 1)
    {k : Fin Φ.size} {x : I → ℝ} (hg : Φ.Good u k x) :
    (∀ e ∈ B, x e = Φ.p k e) ∧
    (∀ Q ∈ 𝒞, ∀ f ∈ Q, Q.erase f ⊆ B → x f = 0 ∧ ∑ e ∈ Q.erase f, Φ.p k e = Φ.μ k Q) := by
  obtain ⟨hQ1, hQ2, -, hQ4⟩ := Φ.Q3 hT
  obtain ⟨hx, α, hα, y, hy, hu, hsub⟩ := hg
  have hx0 : 0 ≤ x := Φ.A_nonneg k x hx
  have hue : ∀ e, u e = α * x e + y e := fun e => by rw [hu]; simp
  have ha : ∀ e ∈ B, x e = Φ.p k e := by
    intro e he
    apply le_antisymm (Φ.le_p hx e)
    apply sup'_le
    intro x' hx'
    have h1 := (hQ1 _ (hsub x' hx') e).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : α * x e + y e = 1 := by rw [← hue, hBu e he]
    have : α * x' e ≤ α * x e := by linarith
    exact le_of_mul_le_mul_left this hα
  refine ⟨ha, ?_⟩
  intro Q hQ f hf hsub'
  obtain ⟨huf, huQ⟩ := hQ4 B hB u huA hBu Q hQ f hf hsub'
  have hxf : x f = 0 := by
    have h := hue f
    rw [huf] at h
    have h3 : 0 ≤ y f := hy f
    have hαx : 0 ≤ α * x f := mul_nonneg hα.le (hx0 f)
    have : α * x f = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hα.ne'
    · exact h'
  refine ⟨hxf, ?_⟩
  have hxQ : ∑ e ∈ Q, x e = Φ.μ k Q := by
    apply le_antisymm (le_sup' (fun x => ∑ e ∈ Q, x e) hx)
    apply sup'_le
    intro x' hx'
    have h1 := hQ2 _ (hsub x' hx') Q hQ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum] at h1
    have h2 : α * ∑ e ∈ Q, x e + ∑ e ∈ Q, y e = (Q.card : ℝ) - 1 := by
      rw [← huQ, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun e _ => (hue e).symm
    have : α * ∑ e ∈ Q, x' e ≤ α * ∑ e ∈ Q, x e := by linarith
    exact le_of_mul_le_mul_left this hα
  rw [← hxQ, ← add_sum_erase Q x hf, hxf, zero_add]
  exact sum_congr rfl fun e he => (ha e (hsub' he)).symm

theorem admissible_of_good (Φ : Circ I) {𝒯 𝒞 : Finset (Finset I)} {d : ℕ}
    (hT : Φ.ReducedTests 𝒯 𝒞 d) {B : Finset I} (hB : B ∈ 𝒯) {u : I → ℝ} (huA : u ∈ Φ.A Φ.out)
    (hBu : ∀ e ∈ B, u e = 1) {k : Fin Φ.size} {x : I → ℝ} (hg : Φ.Good u k x) :
    Admissible (Φ.p k) (Φ.μ k) 𝒞 B :=
  fun Q hQ f hf hs => ((Φ.profile3 hT hB huA hBu hg).2 Q hQ f hf hs).2

/-- **`lem:profile`** (full tests): at a node `(k, x)` of a derivation of `𝟙_B`,
(a) `x_e = p^k_e` for `e ∈ B` and `x_e = 0` for `e ∉ B`; (b) `B` is admissible for `(p^k, μ^k)`. -/
theorem profile (Φ : Circ I) {𝒯 𝒞 : Finset (Finset I)} {d : ℕ} (hT : Φ.Tests 𝒯 𝒞 d)
    {B : Finset I} (hB : B ∈ 𝒯) {k : Fin Φ.size} {x : I → ℝ} (hg : Φ.Good (ind B) k x) :
    (∀ e ∈ B, x e = Φ.p k e) ∧ (∀ e ∉ B, x e = 0) ∧ Admissible (Φ.p k) (Φ.μ k) 𝒞 B := by
  have huA := (Φ.Q hT).2.2.2 B hB
  have hBu : ∀ e ∈ B, ind B e = 1 := fun e he => by simp [ind, he]
  refine ⟨(Φ.profile3 hT.toReducedTests hB huA hBu hg).1, ?_,
    Φ.admissible_of_good hT.toReducedTests hB huA hBu hg⟩
  intro e he
  obtain ⟨hx, α, hα, y, hy, hu, -⟩ := hg
  have h := congrFun hu e
  simp only [ind, he, ite_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  have h1 : 0 ≤ x e := Φ.A_nonneg k x hx e
  have h2 : 0 ≤ y e := hy e
  have : α * x e = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' hα.ne'
  · exact h'


/-! ### The walk (`lem:walk`) -/

/-- `k` is light: `ρ(k) < 1/3`. -/
def Light (Φ : Circ I) (k : Fin Φ.size) : Prop := 3 * (Φ.R k).card < Fintype.card I
/-- `k` is heavy: `ρ(k) > 2/3`. -/
def Heavy (Φ : Circ I) (k : Fin Φ.size) : Prop := 2 * Fintype.card I < 3 * (Φ.R k).card
/-- `k` is balanced: `1/3 ≤ ρ(k) ≤ 2/3`. -/
def Balanced (Φ : Circ I) (k : Fin Φ.size) : Prop :=
  Fintype.card I ≤ 3 * (Φ.R k).card ∧ 3 * (Φ.R k).card ≤ 2 * Fintype.card I

theorem trichotomy (Φ : Circ I) (k : Fin Φ.size) : Φ.Light k ∨ Φ.Balanced k ∨ Φ.Heavy k := by
  unfold Light Balanced Heavy; omega

/-- From a node, follow `max` and scalar gates down to a `+` gate or an input gate (the source). -/
theorem source (Φ : Circ I) {u : I → ℝ} : ∀ (k : Fin Φ.size) (x : I → ℝ), Φ.Good u k x →
    ∃ κ : Fin Φ.size, ∃ xκ : I → ℝ, Φ.Good u κ xκ ∧ (Φ.isAdd κ = true ∨ Φ.isInput κ = true) ∧
      κ.val ≤ k.val ∧ ∃ c : ℝ, 0 < c ∧ x = c • xκ := by
  intro k x hg
  rcases h : Φ.kind k with i | _ | ⟨s, hs⟩ | ⟨a, b⟩ | ⟨c, hc, a⟩
  · exact ⟨k, x, hg, Or.inr (by simp [isInput, h]), le_rfl, 1, one_pos, by simp⟩
  · exact ⟨k, x, hg, Or.inr (by simp [isInput, h]), le_rfl, 1, one_pos, by simp⟩
  · obtain ⟨a, -, hga⟩ := Φ.Good_max h hg
    obtain ⟨κ, xκ, hκ, hk, hle, hc⟩ := source Φ (Φ.lift a) x hga
    exact ⟨κ, xκ, hκ, hk, hle.trans (Φ.lift_lt a).le, hc⟩
  · exact ⟨k, x, hg, Or.inl (by simp [isAdd, h]), le_rfl, 1, one_pos, by simp⟩
  · obtain ⟨x₀, rfl, hg₀⟩ := Φ.Good_smul h hg
    obtain ⟨κ, xκ, hκ, hk, hle, c', hc', rfl⟩ := source Φ (Φ.lift a) x₀ hg₀
    exact ⟨κ, xκ, hκ, hk, hle.trans (Φ.lift_lt a).le, c * c', mul_pos hc hc', by rw [smul_smul]⟩
termination_by k => k.val
decreasing_by all_goals exact Φ.lift_lt _

section walk

variable {Φ : Circ I} {𝒯 𝒞 : Finset (Finset I)} {d : ℕ} {B : Finset I} {u : I → ℝ}

theorem not_heavy_input (hN : 4 ≤ Fintype.card I) {k : Fin Φ.size} (hk : Φ.isInput k = true) :
    ¬ Φ.Heavy k := by
  have := Φ.card_R_input hk; unfold Heavy; omega

theorem not_balanced_input (hN : 4 ≤ Fintype.card I) {k : Fin Φ.size}
    (hk : Φ.isInput k = true) : ¬ Φ.Balanced k := by
  have := Φ.card_R_input hk; unfold Balanced; omega

theorem kind_of_isAdd {k : Fin Φ.size} (hk : Φ.isAdd k = true) :
    ∃ a b : Fin k, Φ.kind k = .add a b := by
  unfold isAdd at hk
  rcases h : Φ.kind k with i | _ | ⟨s, hs⟩ | ⟨a, b⟩ | ⟨c, hc, a⟩ <;> rw [h] at hk <;> simp at hk
  exact ⟨a, b, rfl⟩

theorem mem_Gsrc {k : Fin Φ.size} (hk : Φ.isAdd k = true ∨ Φ.isInput k = true) : k ∈ Φ.Gsrc := by
  unfold Gsrc; simp only [mem_filter, mem_univ, true_and, Bool.or_eq_true]; exact hk

/-- The heart of `lem:walk`: starting from a heavy gate of `𝒢_top` at a node. -/
theorem walk_aux (hN : 4 ≤ Fintype.card I) (hT : Φ.ReducedTests 𝒯 𝒞 d) (hB : B ∈ 𝒯)
    (huA : u ∈ Φ.A Φ.out) (hBu : ∀ e ∈ B, u e = 1) :
    ∀ (τ : Fin Φ.size) (xτ : I → ℝ), τ ∈ Φ.Gtop → Φ.Good u τ xτ → Φ.Heavy τ →
      (∃ g ∈ Φ.GA, Φ.Balanced g ∧ Admissible (Φ.p g) (Φ.μ g) 𝒞 B) ∨
      (∃ g ∈ Φ.Gtop, Φ.Heavy g ∧ ∃ k ∈ Φ.Gsrc, Φ.Light k ∧ B ⊆ Φ.R k ∪ (univ \ Φ.R g)) := by
  intro τ xτ hτ hgτ hheavy
  obtain ⟨κ, xκ, hgκ, hκ, hκτ, c, hc, hx⟩ := Φ.source τ xτ hgτ
  rcases Φ.trichotomy κ with hl | hbal | hh
  · -- light source: case (B)
    right
    refine ⟨τ, hτ, hheavy, κ, mem_Gsrc hκ, hl, fun e he => ?_⟩
    rw [mem_union, mem_sdiff]
    by_cases heτ : e ∈ Φ.R τ
    · left
      have h1 := (Φ.profile3 hT hB huA hBu hgτ).1 e he
      have hpos : 0 < xτ e := by
        rw [h1]; simpa [R] using heτ
      rw [hx] at hpos
      simp only [Pi.smul_apply, smul_eq_mul] at hpos
      exact Φ.mem_R_of_pos hgκ.1 (pos_of_mul_pos_right hpos hc.le)
    · right; exact ⟨mem_univ _, heτ⟩
  · -- balanced source: case (A); the source is a `+` gate
    left
    have hadd : Φ.isAdd κ = true := by
      rcases hκ with h | h
      · exact h
      · exact absurd hbal (not_balanced_input hN h)
    obtain ⟨a, b, hab⟩ := kind_of_isAdd hadd
    exact ⟨κ, mem_union_right _ (Φ.mem_addGates hab), hbal,
      Φ.admissible_of_good hT hB huA hBu hgκ⟩
  · -- heavy source: it is a `+` gate, and one of its inputs is not light
    have hadd : Φ.isAdd κ = true := by
      rcases hκ with h | h
      · exact h
      · exact absurd hh (not_heavy_input hN h)
    obtain ⟨a, b, hab⟩ := kind_of_isAdd hadd
    obtain ⟨x₁, x₂, -, hg₁, hg₂⟩ := Φ.Good_add hab hgκ
    have hcard : (Φ.R κ).card ≤ (Φ.R (Φ.lift a)).card + (Φ.R (Φ.lift b)).card :=
      (card_le_card (Φ.R_add_subset hab)).trans (card_union_le _ _)
    have hta := Φ.lift_mem_Gtop_left hab
    have htb := Φ.lift_mem_Gtop_right hab
    have hlta := Φ.lift_lt a
    have hltb := Φ.lift_lt b
    rcases Φ.trichotomy (Φ.lift a) with hla | hba | hha
    · rcases Φ.trichotomy (Φ.lift b) with hlb | hbb | hhb
      · exfalso; unfold Light at hla hlb; unfold Heavy at hh; omega
      · left; exact ⟨Φ.lift b, mem_union_left _ htb, hbb, Φ.admissible_of_good hT hB huA hBu hg₂⟩
      · exact walk_aux hN hT hB huA hBu (Φ.lift b) x₂ htb hg₂ hhb
    · left; exact ⟨Φ.lift a, mem_union_left _ hta, hba, Φ.admissible_of_good hT hB huA hBu hg₁⟩
    · exact walk_aux hN hT hB huA hBu (Φ.lift a) x₁ hta hg₁ hha
termination_by τ => τ.val
decreasing_by all_goals omega

/-- **`lem:walk`, under the reduced tests (`thm:three`(a))**.  For every `B ∈ 𝒯`:
(A) there is a balanced gate `g ∈ 𝒢_A` with `B` admissible for `(p^g, μ^g)`; or
(B) there are a heavy `g ∈ 𝒢_top` and a light `k ∈ 𝒢_src` with `B ⊆ R_k ∪ (E ∖ R_g)`, or the output is
light and `B ⊆ R_out`. -/
theorem walk (hN : 4 ≤ Fintype.card I) (hT : Φ.ReducedTests 𝒯 𝒞 d) (hB : B ∈ 𝒯) :
    (∃ g ∈ Φ.GA, Φ.Balanced g ∧ Admissible (Φ.p g) (Φ.μ g) 𝒞 B) ∨
    (∃ g ∈ Φ.Gtop, Φ.Heavy g ∧ ∃ k ∈ Φ.Gsrc, Φ.Light k ∧ B ⊆ Φ.R k ∪ (univ \ Φ.R g)) ∨
    (Φ.Light Φ.out ∧ B ⊆ Φ.R Φ.out) := by
  obtain ⟨u, huA, hBu⟩ := (Φ.Q3 hT).2.2.1 B hB
  have hg := Φ.Good_out huA
  rcases Φ.trichotomy Φ.out with hl | hbal | hh
  · right; right
    refine ⟨hl, fun e he => Φ.mem_R_of_pos huA (by rw [hBu e he]; exact one_pos)⟩
  · left
    exact ⟨Φ.out, mem_union_left _ Φ.out_mem_Gtop, hbal, Φ.admissible_of_good hT hB huA hBu hg⟩
  · rcases walk_aux hN hT hB huA hBu Φ.out u Φ.out_mem_Gtop hg hh with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- **`lem:walk`** (full tests). -/
theorem walk_tests (hN : 4 ≤ Fintype.card I) (hT : Φ.Tests 𝒯 𝒞 d) (hB : B ∈ 𝒯) :
    (∃ g ∈ Φ.GA, Φ.Balanced g ∧ Admissible (Φ.p g) (Φ.μ g) 𝒞 B) ∨
    (∃ g ∈ Φ.Gtop, Φ.Heavy g ∧ ∃ k ∈ Φ.Gsrc, Φ.Light k ∧ B ⊆ Φ.R k ∪ (univ \ Φ.R g)) ∨
    (Φ.Light Φ.out ∧ B ⊆ Φ.R Φ.out) := walk hN hT.toReducedTests hB

/-- Last sentence of `lem:walk`: in case (B) the set `F` has fewer than `2|E|/3` elements. -/
theorem card_F_lt {g k : Fin Φ.size} (hg : Φ.Heavy g) (hk : Φ.Light k) :
    3 * (Φ.R k ∪ (univ \ Φ.R g)).card < 2 * Fintype.card I := by
  have h1 := card_union_le (Φ.R k) (univ \ Φ.R g)
  have h2 : (univ \ Φ.R g).card = Fintype.card I - (Φ.R g).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  have h3 : (Φ.R g).card ≤ Fintype.card I := card_le_univ _
  unfold Heavy at hg; unfold Light at hk; omega

end walk


/-! ### The criterion (`thm:G`) -/

section criterion

open scoped Classical

variable {Ω : Type} [Fintype Ω]

/-- The weight `P[S] = ∑_{ω ∈ S} P(ω)` of an event `S ⊆ Ω`. -/
noncomputable def prob (P : Ω → ℝ) (S : Ω → Prop) : ℝ := ∑ ω ∈ univ.filter S, P ω

theorem prob_nonneg {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (S : Ω → Prop) : 0 ≤ prob P S :=
  sum_nonneg fun ω _ => hP ω

/-- Union bound for two finite families of events. -/
theorem prob_le_sum_sum {ι κ : Type} {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (S : Ω → Prop)
    (s₁ : Finset ι) (T₁ : ι → Ω → Prop) (s₂ : Finset κ) (T₂ : κ → Ω → Prop)
    (h : ∀ ω, S ω → (∃ i ∈ s₁, T₁ i ω) ∨ (∃ j ∈ s₂, T₂ j ω)) :
    prob P S ≤ ∑ i ∈ s₁, prob P (T₁ i) + ∑ j ∈ s₂, prob P (T₂ j) := by
  have hpt : ∀ ω, S ω → P ω ≤ ∑ i ∈ s₁, (if T₁ i ω then P ω else 0) +
      ∑ j ∈ s₂, (if T₂ j ω then P ω else 0) := by
    intro ω hω
    have h0₁ : 0 ≤ ∑ i ∈ s₁, (if T₁ i ω then P ω else 0) :=
      sum_nonneg fun i _ => by split_ifs <;> simp [hP ω]
    have h0₂ : 0 ≤ ∑ j ∈ s₂, (if T₂ j ω then P ω else 0) :=
      sum_nonneg fun i _ => by split_ifs <;> simp [hP ω]
    rcases h ω hω with ⟨i, hi, hT⟩ | ⟨j, hj, hT⟩
    · have := single_le_sum (f := fun i => if T₁ i ω then P ω else 0)
        (fun i _ => by split_ifs <;> simp [hP ω]) hi
      simp only [hT, ite_true] at this; linarith
    · have := single_le_sum (f := fun j => if T₂ j ω then P ω else 0)
        (fun j _ => by split_ifs <;> simp [hP ω]) hj
      simp only [hT, ite_true] at this; linarith
  unfold prob
  calc ∑ ω ∈ univ.filter S, P ω
      ≤ ∑ ω ∈ univ.filter S, (∑ i ∈ s₁, (if T₁ i ω then P ω else 0) +
          ∑ j ∈ s₂, (if T₂ j ω then P ω else 0)) :=
        sum_le_sum fun ω hω => hpt ω (mem_filter.1 hω).2
    _ ≤ ∑ ω, (∑ i ∈ s₁, (if T₁ i ω then P ω else 0) +
          ∑ j ∈ s₂, (if T₂ j ω then P ω else 0)) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro ω _ _
        exact add_nonneg (sum_nonneg fun i _ => by split_ifs <;> simp [hP ω])
          (sum_nonneg fun i _ => by split_ifs <;> simp [hP ω])
    _ = ∑ i ∈ s₁, ∑ ω ∈ univ.filter (T₁ i), P ω + ∑ j ∈ s₂, ∑ ω ∈ univ.filter (T₂ j), P ω := by
        rw [sum_add_distrib, sum_comm, sum_comm (s := univ)]
        congr 1
        · exact sum_congr rfl fun i _ => (sum_filter _ _).symm
        · exact sum_congr rfl fun i _ => (sum_filter _ _).symm

/-- A profile of density in `[1/3, 2/3]` exists when `|E| ≥ 2`. -/
theorem exists_balanced_profile (hN : 2 ≤ Fintype.card I) :
    ∃ p : I → ℝ, (∀ e, 0 ≤ p e) ∧ Fintype.card I ≤ 3 * (univ.filter (fun e => 0 < p e)).card ∧
      3 * (univ.filter (fun e => 0 < p e)).card ≤ 2 * Fintype.card I := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset I))
    (n := (Fintype.card I + 2) / 3) (by rw [card_univ]; omega)
  refine ⟨ind S, fun e => by unfold ind; split_ifs <;> norm_num, ?_⟩
  have : univ.filter (fun e => 0 < ind S e) = S := by
    ext e; rw [Finset.mem_filter]; by_cases he : e ∈ S <;> simp [ind, he]
  rw [this, hS]; omega

/-- **`thm:G` (Criterion), in the form of `thm:three`(a)** (reduced tests; the full tests imply them,
see `criterion_tests`).  `Ω` is a finite set with weights `P ≥ 0` and `β : Ω → Finset I` a random
basis (the article's probability measure `P` on `𝒯` is the case `Ω = 𝒯`, `β = id`, or its image).
`εA`, `εB` are any upper bounds for the two suprema of the article (an upper bound in place of the
supremum is equivalent, since the conclusion is monotone in `εA`, `εB`). -/
theorem criterion (hN : 4 ≤ Fintype.card I) {𝒞 : Finset (Finset I)} {d : ℕ}
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (β : Ω → Finset I) (εA εB : ℝ)
    (hεA : ∀ (p : I → ℝ) (μ : Finset I → ℝ), (∀ e, 0 ≤ p e) →
      Fintype.card I ≤ 3 * (univ.filter (fun e => 0 < p e)).card →
      3 * (univ.filter (fun e => 0 < p e)).card ≤ 2 * Fintype.card I →
      prob P (fun ω => Admissible p μ 𝒞 (β ω)) ≤ εA)
    (hεB : ∀ F : Finset I, 3 * F.card < 2 * Fintype.card I → prob P (fun ω => β ω ⊆ F) ≤ εB)
    (Φ : Circ I) (𝒯' : Finset (Finset I)) (hT : Φ.ReducedTests 𝒯' 𝒞 d) :
    prob P (fun ω => β ω ∈ 𝒯') ≤
      (3 * Φ.sizePlus + 1 : ℝ) * εA +
        ((2 * Φ.sizePlus + 1) * (Φ.sizePlus + Fintype.card I + 1) + 1 : ℝ) * εB := by
  set N := Fintype.card I
  set s := Φ.sizePlus
  -- the two families of events
  set 𝓐 := Φ.GA.filter (fun g => Φ.Balanced g)
  set 𝓡 : Finset (Finset I) := (Φ.addGates.image Φ.R ∪ {∅}) ∪ univ.image (fun e => {e})
  set 𝓕 : Finset (Finset I) := (insert (Φ.R Φ.out)
    ((Φ.Gtop ×ˢ 𝓡).image (fun q => q.2 ∪ (univ \ Φ.R q.1)))).filter
      (fun F => 3 * F.card < 2 * N)
  have hεA0 : 0 ≤ εA := by
    obtain ⟨p, hp, h1, h2⟩ := exists_balanced_profile (I := I) (by omega)
    exact (prob_nonneg hP _).trans (hεA p (fun _ => 0) hp h1 h2)
  have hεB0 : 0 ≤ εB := (prob_nonneg hP _).trans (hεB ∅ (by simp; omega))
  have hcover : ∀ ω, β ω ∈ 𝒯' →
      (∃ g ∈ 𝓐, Admissible (Φ.p g) (Φ.μ g) 𝒞 (β ω)) ∨ (∃ F ∈ 𝓕, β ω ⊆ F) := by
    intro ω hω
    rcases walk hN hT hω with ⟨g, hg, hbal, hadm⟩ | ⟨g, hg, hh, k, hk, hl, hsub⟩ | ⟨hl, hsub⟩
    · left; exact ⟨g, mem_filter.2 ⟨hg, hbal⟩, hadm⟩
    · right
      refine ⟨Φ.R k ∪ (univ \ Φ.R g), mem_filter.2 ⟨mem_insert_of_mem (mem_image.2
        ⟨(g, Φ.R k), mem_product.2 ⟨hg, ?_⟩, rfl⟩), card_F_lt hh hl⟩, hsub⟩
      have hk' : Φ.isAdd k = true ∨ Φ.isInput k = true := by
        simpa [Gsrc] using hk
      rcases hk' with ha | hi
      · obtain ⟨a, b, hab⟩ := kind_of_isAdd ha
        exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (Φ.mem_addGates hab)))
      · rcases Φ.R_input hi with h0 | ⟨e, he⟩
        · rw [h0]; exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
        · rw [he]; exact mem_union_right _ (mem_image_of_mem _ (mem_univ e))
    · right
      refine ⟨Φ.R Φ.out, mem_filter.2 ⟨mem_insert_self _ _, ?_⟩, hsub⟩
      unfold Light at hl; omega
  have hmain := prob_le_sum_sum hP (fun ω => β ω ∈ 𝒯') 𝓐
    (fun g ω => Admissible (Φ.p g) (Φ.μ g) 𝒞 (β ω)) 𝓕 (fun F ω => β ω ⊆ F) hcover
  -- bounds for the two sums
  have h1 : ∑ g ∈ 𝓐, prob P (fun ω => Admissible (Φ.p g) (Φ.μ g) 𝒞 (β ω)) ≤ 𝓐.card * εA := by
    have := sum_le_card_nsmul 𝓐 (fun g => prob P (fun ω => Admissible (Φ.p g) (Φ.μ g) 𝒞 (β ω)))
      εA (fun g hg => by
        have hb := (mem_filter.1 hg).2
        exact hεA _ _ (Φ.p_nonneg g) hb.1 hb.2)
    simpa [nsmul_eq_mul] using this
  have h2 : ∑ F ∈ 𝓕, prob P (fun ω => β ω ⊆ F) ≤ 𝓕.card * εB := by
    have := sum_le_card_nsmul 𝓕 (fun F => prob P (fun ω => β ω ⊆ F)) εB
      (fun F hF => hεB F (mem_filter.1 hF).2)
    simpa [nsmul_eq_mul] using this
  have hcA : (𝓐.card : ℝ) ≤ 3 * s + 1 := by
    have := (card_filter_le Φ.GA (fun g => Φ.Balanced g)).trans Φ.card_GA_le
    exact_mod_cast this
  have hcR : 𝓡.card ≤ s + 1 + N := by
    refine (card_union_le _ _).trans ?_
    have := card_union_le (Φ.addGates.image Φ.R) {∅}
    have := card_image_le (s := Φ.addGates) (f := Φ.R)
    have := card_image_le (s := (univ : Finset I)) (f := fun e => ({e} : Finset I))
    simp only [card_singleton, card_univ] at *
    unfold s sizePlus; omega
  have hF1 : 𝓕.card ≤ (Φ.Gtop ×ˢ 𝓡).card + 1 :=
    calc 𝓕.card ≤ (insert (Φ.R Φ.out)
          ((Φ.Gtop ×ˢ 𝓡).image (fun q => q.2 ∪ (univ \ Φ.R q.1)))).card := card_filter_le _ _
      _ ≤ ((Φ.Gtop ×ˢ 𝓡).image (fun q => q.2 ∪ (univ \ Φ.R q.1))).card + 1 := card_insert_le _ _
      _ ≤ (Φ.Gtop ×ˢ 𝓡).card + 1 := Nat.add_le_add_right card_image_le 1
  have hF2 : (Φ.Gtop ×ˢ 𝓡).card ≤ (2 * s + 1) * (s + N + 1) := by
    rw [card_product]; exact Nat.mul_le_mul Φ.card_Gtop_le (by omega)
  have hcF : (𝓕.card : ℝ) ≤ (2 * s + 1) * (s + N + 1) + 1 := by
    have : 𝓕.card ≤ (2 * s + 1) * (s + N + 1) + 1 := by omega
    exact_mod_cast this
  calc prob P (fun ω => β ω ∈ 𝒯') ≤ _ := hmain
    _ ≤ 𝓐.card * εA + 𝓕.card * εB := add_le_add h1 h2
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hcA hεA0)
        (mul_le_mul_of_nonneg_right hcF hεB0)

/-- **`thm:G` (Criterion)** with the tests `(eq:tests)` of the article. -/
theorem criterion_tests (hN : 4 ≤ Fintype.card I) {𝒞 : Finset (Finset I)} {d : ℕ}
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (β : Ω → Finset I) (εA εB : ℝ)
    (hεA : ∀ (p : I → ℝ) (μ : Finset I → ℝ), (∀ e, 0 ≤ p e) →
      Fintype.card I ≤ 3 * (univ.filter (fun e => 0 < p e)).card →
      3 * (univ.filter (fun e => 0 < p e)).card ≤ 2 * Fintype.card I →
      prob P (fun ω => Admissible p μ 𝒞 (β ω)) ≤ εA)
    (hεB : ∀ F : Finset I, 3 * F.card < 2 * Fintype.card I → prob P (fun ω => β ω ⊆ F) ≤ εB)
    (Φ : Circ I) (𝒯' : Finset (Finset I)) (hT : Φ.Tests 𝒯' 𝒞 d) :
    prob P (fun ω => β ω ∈ 𝒯') ≤
      (3 * Φ.sizePlus + 1 : ℝ) * εA +
        ((2 * Φ.sizePlus + 1) * (Φ.sizePlus + Fintype.card I + 1) + 1 : ℝ) * εB :=
  criterion hN P hP β εA εB hεA hεB Φ 𝒯' hT.toReducedTests

end criterion

end Circ
end TropicalSpanningTrees.A

#print axioms TropicalSpanningTrees.A.Circ.eval_eq_sup'
#print axioms TropicalSpanningTrees.A.Circ.Q3
#print axioms TropicalSpanningTrees.A.Circ.Q
#print axioms TropicalSpanningTrees.A.Circ.profile3
#print axioms TropicalSpanningTrees.A.Circ.profile
#print axioms TropicalSpanningTrees.A.Circ.walk
#print axioms TropicalSpanningTrees.A.Circ.walk_tests
#print axioms TropicalSpanningTrees.A.Circ.criterion
#print axioms TropicalSpanningTrees.A.Circ.criterion_tests
