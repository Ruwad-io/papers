import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic

/-!
Reduction to zero boundary weights in a max-plus representation with three states. A special
letter resets the row to the initial weights, shifted by the terminal score minus one. The
number of states does not change.
-/

namespace GMachine.Tropical

abbrev Scores := Fin 3 → ℤ
abbrev Op := Scores → Scores

variable {A : Type}

/-- Letters act on rows in the order of reading. -/
def run (F : A → Op) : List A → Scores → Scores
  | [], x => x
  | a :: w, x => run F w (F a x)

@[simp] theorem run_nil (F : A → Op) (x : Scores) : run F [] x = x := rfl

@[simp] theorem run_cons (F : A → Op) (a : A) (w : List A) (x : Scores) :
    run F (a :: w) x = run F w (F a x) := rfl

theorem run_append (F : A → Op) (u v : List A) (x : Scores) :
    run F (u ++ v) x = run F v (run F u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih (F a x)

abbrev Weights := Fin 3 → Fin 3 → Option ℤ

/-- The value none means that there is no arc. Every column has a maximum that is attained. -/
def MatrixLetter (f : Op) : Prop :=
  ∃ w : Fin 3 → Fin 3 → Option ℤ, ∀ x : Scores, ∀ j,
    (∃ i e, w i j = some e ∧ f x j = x i + e) ∧
    (∀ i e, w i j = some e → x i + e ≤ f x j)

def Represents (w : Weights) (f : Op) : Prop :=
  ∀ x : Scores, ∀ j,
    (∃ i e, w i j = some e ∧ f x j = x i + e) ∧
    (∀ i e, w i j = some e → x i + e ≤ f x j)

/-- An additive bound that holds for all inputs also holds for the outputs. -/
def ShiftBound (f : Op) : Prop :=
  ∀ (x y : Scores) (c : ℤ), (∀ i, x i ≤ y i + c) → ∀ j, f x j ≤ f y j + c

theorem ShiftBound.of_mono_translate {f : Op}
    (hm : ∀ x y, (∀ i, x i ≤ y i) → ∀ j, f x j ≤ f y j)
    (ht : ∀ x c j, f (fun i => x i + c) j = f x j + c) :
    ShiftBound f := by
  intro x y c h j
  rw [← ht]
  exact hm _ _ h j

theorem MatrixLetter.shiftBound {f : Op} (h : MatrixLetter f) : ShiftBound f := by
  obtain ⟨w, hw⟩ := h
  intro x y c hxy j
  obtain ⟨i,e,hi,he⟩ := (hw x j).1
  have := (hw y j).2 i e hi
  specialize hxy i
  omega

theorem ShiftBound.mono {f : Op} (h : ShiftBound f) {x y : Scores}
    (hxy : ∀ i, x i ≤ y i) (j : Fin 3) : f x j ≤ f y j := by
  simpa using h x y 0 (by simpa using hxy) j

theorem ShiftBound.translate {f : Op} (h : ShiftBound f)
    (x : Scores) (c : ℤ) (j : Fin 3) : f (fun i => x i + c) j = f x j + c := by
  have h₁ := h (fun i => x i + c) x c (fun _ => le_rfl) j
  have h₂ := h x (fun i => x i + c) (-c) (by intro i; omega) j
  omega

theorem run_shift {F : A → Op} (hF : ∀ a, ShiftBound (F a)) (w : List A) :
    ShiftBound (run F w) := by
  induction w with
  | nil => exact fun _ _ _ h => h
  | cons a w ih => exact fun x y c h => ih _ _ c (hF a x y c h)

def upper (x : Scores) : ℤ := Finset.univ.sup' Finset.univ_nonempty x

theorem le_upper (x : Scores) (j : Fin 3) : x j ≤ upper x :=
  Finset.le_sup' x (Finset.mem_univ j)

theorem upper_eq (x : Scores) : ∃ j, upper x = x j := by
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  exact ⟨j,hj⟩

def reset (ι τ : Scores) : Op :=
  fun x j => upper (fun i => x i + τ i) - 1 + ι j

def extended (F : A → Op) (ι τ : Scores) : Option A → Op
  | some a => F a
  | none => reset ι τ

def resetWeights (ι τ : Scores) : Weights := fun i j => some (τ i - 1 + ι j)

def extendedWeights (M : A → Weights) (ι τ : Scores) : Option A → Weights
  | some a => M a
  | none => resetWeights ι τ

theorem reset_represents (ι τ : Scores) : Represents (resetWeights ι τ) (reset ι τ) := by
  intro x j
  unfold reset
  constructor
  · obtain ⟨i,hi⟩ := upper_eq (fun k => x k + τ k)
    refine ⟨i,_,rfl,?_⟩
    rw [hi]
    omega
  · intro i e he
    have := Option.some.inj he
    have hu := le_upper (fun k => x k + τ k) i
    omega

theorem reset_matrix (ι τ : Scores) : MatrixLetter (reset ι τ) :=
  ⟨_,reset_represents ι τ⟩

theorem extended_matrix {F : A → Op} (hF : ∀ a, MatrixLetter (F a))
    (ι τ : Scores) (a : Option A) : MatrixLetter (extended F ι τ a) := by
  cases a with
  | none => exact reset_matrix ι τ
  | some a => exact hF a

theorem extended_shift {F : A → Op} (hF : ∀ a, ShiftBound (F a))
    (ι τ : Scores) (a : Option A) : ShiftBound (extended F ι τ a) := by
  cases a with
  | none => exact (reset_matrix ι τ).shiftBound
  | some a => exact hF a

/-- A word that strictly decreases the three coordinates of a potential can lower any initial
potential arbitrarily far. -/
theorem descent {F : A → Op} (hF : ∀ a, ShiftBound (F a)) (w : List A) (y : Scores)
    (h : ∀ j, run F w y j < y j) (x : Scores) (n : ℕ) :
    ∃ v : List A, ∀ j, run F v x j ≤ y j + upper (fun i => x i - y i) - n := by
  induction n with
  | zero =>
    refine ⟨[], fun j => ?_⟩
    rw [run_nil]
    have := le_upper (fun i => x i - y i) j
    omega
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v ++ w, fun j => ?_⟩
    rw [run_append]
    have hh := run_shift hF w (run F v x) y (upper (fun i => x i - y i) - n)
      (by intro i; specialize hv i; omega) j
    specialize h j
    omega

/-- A single orbit whose maximum is bounded below excludes any word that strictly decreases the
three coordinates of another point. -/
theorem potential {F : A → Op} (hF : ∀ a, ShiftBound (F a))
    (x : Scores) (b : ℤ) (hx : ∀ v, ∃ i, b ≤ run F v x i)
    (w : List A) (y : Scores) : ∃ j, y j ≤ run F w y j := by
  by_contra hn
  have hd : ∀ j, run F w y j < y j := fun j => lt_of_not_ge (fun z => hn ⟨j,z⟩)
  obtain ⟨v,hv⟩ := descent hF w y hd x
    (upper y + upper (fun i => x i - y i) - b + 1).toNat
  obtain ⟨i,hi⟩ := hx v
  have := le_upper y i
  specialize hv i
  omega

theorem extended_some (F : A → Op) (ι τ : Scores) (w : List A) (x : Scores) :
    run (extended F ι τ) (w.map some) x = run F w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (F a x)

/-- After any extended reading from the initial row, an ordinary block gives a lower bound
coordinate by coordinate. -/
theorem block_bound {F : A → Op} (hF : ∀ a, ShiftBound (F a)) (ι τ : Scores)
    (h : ∀ w : List A, ∃ j, 1 ≤ run F w ι j + τ j) (v : List (Option A)) :
    ∃ w : List A, ∀ i, run F w ι i ≤ run (extended F ι τ) v ι i := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨[], fun _ => le_rfl⟩
  | append_singleton v a ih =>
    obtain ⟨w,hw⟩ := ih
    rw [run_append]
    cases a with
    | some a =>
      refine ⟨w ++ [a], ?_⟩
      rw [run_append]
      exact (hF a).mono hw
    | none =>
      obtain ⟨j,hj⟩ := h w
      have hu := le_upper (fun i => run (extended F ι τ) v ι i + τ i) j
      specialize hw j
      refine ⟨[], fun i => ?_⟩
      change ι i ≤ upper (fun k => run (extended F ι τ) v ι k + τ k) - 1 + ι i
      omega

/-- Removal of the two boundary weights with a single reset and no additional state. The hypothesis
suffices even without a matrix representation. -/
theorem reset_iff_shift {F : A → Op} (hF : ∀ a, ShiftBound (F a)) (ι τ : Scores) :
    (∀ w : List A, ∃ j, 1 ≤ run F w ι j + τ j) ↔
      ∀ w : List (Option A), ∃ j, 0 ≤ run (extended F ι τ) w (fun _ => 0) j := by
  have he := extended_shift hF ι τ
  constructor
  · intro h w
    have hb : ∀ v, ∃ i, 1 - upper τ ≤ run (extended F ι τ) v ι i := by
      intro v
      obtain ⟨u,hu⟩ := block_bound hF ι τ h v
      obtain ⟨i,hi⟩ := h u
      have := le_upper τ i
      specialize hu i
      exact ⟨i,by omega⟩
    exact potential he ι _ hb w (fun _ => 0)
  · intro h w
    obtain ⟨j,hj⟩ := potential he (fun _ => 0) 0 h (w.map some ++ [none]) ι
    rw [run_append, extended_some] at hj
    change ι j ≤ upper (fun i => run F w ι i + τ i) - 1 + ι j at hj
    obtain ⟨i,hi⟩ := upper_eq (fun k => run F w ι k + τ k)
    rw [hi] at hj
    exact ⟨i, by omega⟩

theorem reset_iff {F : A → Op} (hF : ∀ a, MatrixLetter (F a)) (ι τ : Scores) :
    (∀ w : List A, ∃ j, 1 ≤ run F w ι j + τ j) ↔
      ∀ w : List (Option A), ∃ j, 0 ≤ run (extended F ι τ) w (fun _ => 0) j :=
  reset_iff_shift (fun a => (hF a).shiftBound) ι τ

/- Explicit semantics of paths on the weight matrices. -/

inductive PathScore (M : A → Weights) : Fin 3 → List A → Fin 3 → ℤ → Prop
  | nil (i) : PathScore M i [] i 0
  | cons {i j k : Fin 3} {a : A} {w : List A} {e s : ℤ}
      (arc : M a i j = some e) (tail : PathScore M j w k s) :
      PathScore M i (a :: w) k (e + s)

/-- Convention of MFCS 2017, all states are initial and final. -/
def Positive (M : A → Weights) : Prop :=
  ∀ w : List A, w ≠ [] → ∃ i j s, PathScore M i w j s ∧ 0 ≤ s

variable {F : A → Op} {M : A → Weights}

theorem run_attained (h : ∀ a, Represents (M a) (F a)) (w : List A)
    (x : Scores) (j : Fin 3) : ∃ i s, PathScore M i w j s ∧ run F w x j = x i + s := by
  induction w generalizing x with
  | nil =>
    exact ⟨j,0,.nil j,by simp⟩
  | cons a w ih =>
    obtain ⟨k,s,hks,hs⟩ := ih (F a x)
    obtain ⟨i,e,he,he'⟩ := (h a x k).1
    refine ⟨i,e+s,.cons he hks,?_⟩
    rw [run_cons,hs,he',Int.add_assoc]

theorem PathScore.le_run (h : ∀ a, Represents (M a) (F a))
    {i j : Fin 3} {w : List A} {s : ℤ} (p : PathScore M i w j s)
    (x : Scores) : x i + s ≤ run F w x j := by
  induction p generalizing x with
  | nil => simp
  | @cons i k j a w e s he _ ih =>
    have := (h a x k).2 i e he
    specialize ih (F a x)
    rw [run_cons]
    omega

theorem positive_iff (h : ∀ a, Represents (M a) (F a)) :
    Positive M ↔ ∀ w : List A, ∃ j, 0 ≤ run F w (fun _ => 0) j := by
  constructor
  · intro hm w
    by_cases hw : w = []
    · subst w
      exact ⟨0,le_rfl⟩
    · obtain ⟨i,j,s,p,hs⟩ := hm w hw
      have := p.le_run h (fun _ => 0)
      exact ⟨j,by omega⟩
  · intro hf w _
    obtain ⟨j,hj⟩ := hf w
    obtain ⟨i,s,p,hs⟩ := run_attained h w (fun _ => 0) j
    exact ⟨i,j,s,p,by omega⟩

theorem extended_represents (h : ∀ a, Represents (M a) (F a)) (ι τ : Scores)
    (a : Option A) : Represents (extendedWeights M ι τ a) (extended F ι τ a) := by
  cases a with
  | none => exact reset_represents ι τ
  | some a => exact h a

theorem reset_walk_iff (h : ∀ a, Represents (M a) (F a)) (ι τ : Scores) :
    (∀ w : List A, ∃ j, 1 ≤ run F w ι j + τ j) ↔ Positive (extendedWeights M ι τ) :=
  (reset_iff (F := F) (fun a => ⟨M a,h a⟩) ι τ).trans
    (positive_iff (extended_represents h ι τ)).symm

/-- The same ordinary matrices work for all inputs. Only the matrix of the reset depends on the two
boundary vectors. -/
theorem fixed_ordinary (hF : ∀ a, MatrixLetter (F a)) :
    ∃ M : A → Weights, (∀ a, Represents (M a) (F a)) ∧ ∀ ι τ : Scores,
      (∀ w : List A, ∃ j, 1 ≤ run F w ι j + τ j) ↔ Positive (extendedWeights M ι τ) := by
  have he : ∀ a, ∃ m : Weights, Represents m (F a) := hF
  obtain ⟨M,hM⟩ := Classical.axiomOfChoice he
  exact ⟨M,hM,reset_walk_iff hM⟩

#print axioms GMachine.Tropical.extended_matrix
#print axioms GMachine.Tropical.potential
#print axioms GMachine.Tropical.reset_iff
#print axioms GMachine.Tropical.fixed_ordinary

end GMachine.Tropical
