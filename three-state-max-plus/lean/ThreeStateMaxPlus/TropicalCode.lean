import ThreeStateMaxPlus.TropicalReset
import Mathlib.Computability.RE
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option

/-!
Instances are finite tables of matrices of size three. A cell contains the absence of an arc or
an integer given as a difference of two natural numbers. The instances of the reduction use the
canonical form.
-/

namespace GMachine.Tropical

abbrev Table (k : ℕ) := Fin k → Fin 3 → Fin 3 → Option (ℕ × ℕ)

def codeInt (z : ℤ) : ℕ × ℕ := (z.toNat, (-z).toNat)
def readInt (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

@[simp] theorem readInt_codeInt (z : ℤ) : readInt (codeInt z) = z := by
  unfold readInt codeInt
  dsimp
  omega

variable {A B : Type} {k : ℕ}

/-- Each letter is an explicit matrix with nine cells. -/
def readTable (m : Table k) : Fin k → Weights :=
  fun a i j => (m a i j).map readInt

def TablePositive (m : Table k) := Positive (readTable m)

def writeTable (M : Fin k → Weights) : Table k :=
  fun a i j => (M a i j).map codeInt

@[simp] theorem read_write (M : Fin k → Weights) : readTable (writeTable M) = M := by
  funext a i j
  simp only [readTable, writeTable]
  cases M a i j <;> simp

theorem path_map (M : A → Weights) (f : B → A) (w : List B)
    (i j : Fin 3) (s : ℤ) :
    PathScore M i (w.map f) j s ↔ PathScore (M ∘ f) i w j s := by
  induction w generalizing i s with
  | nil =>
    constructor <;> intro h <;> cases h <;> exact .nil _
  | cons a w ih =>
    rw [List.map_cons]
    constructor
    · intro h
      cases h with
      | cons he ht => exact .cons he ((ih _ _).mp ht)
    · intro h
      cases h with
      | cons he ht => exact .cons he ((ih _ _).mpr ht)

theorem Positive.pullback {M : A → Weights} (h : Positive M) (f : B → A) :
    Positive (M ∘ f) := by
  intro w hw
  obtain ⟨i,j,s,hp,hs⟩ := h (w.map f) (by simpa using hw)
  exact ⟨i,j,s,(path_map M f w i j s).mp hp,hs⟩

theorem positive_relabel (M : A → Weights) (e : B ≃ A) :
    Positive (M ∘ e) ↔ Positive M := by
  constructor
  · intro h
    simpa [Function.comp_def] using h.pullback e.symm
  · exact fun h => h.pullback e

private theorem tabulate {β : Type} [Primcodable β] {m : ℕ} {f : ℕ → Fin m → β}
    (h : ∀ i, Primrec fun n => f n i) : Primrec f := by
  exact Primrec.fin_curry.mpr ((Primrec.fin_curry₁ (f := fun i n => f n i)).mpr h).swap

private theorem prim_code_sub {p q : ℕ → ℕ} (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun n => codeInt ((p n : ℤ) - q n)) := by
  refine ((Primrec.nat_sub.comp hp hq).pair (Primrec.nat_sub.comp hq hp)).of_eq ?_
  intro n
  unfold codeInt
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

/-- The only variable datum is the natural height of the reset. -/
def initial (h : ℕ) : Scores := fun j => if j = 2 then 2*(h:ℤ) else -(h:ℤ)

theorem reset_cell {h : ℕ → ℕ} (hh : Primrec h) (τ : Scores) (i j : Fin 3) :
    Primrec (fun n => codeInt (τ i - 1 + initial (h n) j)) := by
  let c := τ i - 1
  by_cases hj : j = 2
  · refine (prim_code_sub
      (Primrec.nat_add.comp (Primrec.const c.toNat) (Primrec.nat_double.comp hh))
      (Primrec.const (-c).toNat)).of_eq ?_
    intro n
    apply congrArg codeInt
    simp only [initial, ite_eq_left hj, c]
    omega
  · refine (prim_code_sub (Primrec.const c.toNat)
      (Primrec.nat_add.comp (Primrec.const (-c).toNat) hh)).of_eq ?_
    intro n
    apply congrArg codeInt
    simp only [initial, ite_eq_right hj, c]
    omega

theorem prim_table {h : ℕ → ℕ} (hh : Primrec h) (M : A → Weights)
    (τ : Scores) (e : Fin k ≃ Option A) :
    Primrec (fun n => writeTable (extendedWeights M (initial (h n)) τ ∘ e)) := by
  refine tabulate (fun a => tabulate (fun i => tabulate (fun j => ?_)))
  simp only [writeTable, Function.comp_apply]
  cases e a with
  | some a => exact Primrec.const ((M a i j).map codeInt)
  | none => exact Primrec.option_some.comp (reset_cell hh τ i j)


/-- Primitive recursive reduction to a concrete table, with a fixed alphabet. -/
theorem table_reduction {h : ℕ → ℕ} (hh : Primrec h) (M : A → Weights)
    (τ : Scores) (e : Fin k ≃ Option A) :
    ∃ f : ℕ → Table k, Primrec f ∧ ∀ n,
      TablePositive (f n) ↔ Positive (extendedWeights M (initial (h n)) τ) := by
  refine ⟨_,prim_table hh M τ e,fun n => ?_⟩
  rw [TablePositive,read_write]
  exact positive_relabel _ e

theorem non_re_table {h : ℕ → ℕ} (hh : Primrec h) (M : A → Weights)
    (τ : Scores) (e : Fin k ≃ Option A)
    (hn : ¬ REPred (fun n => Positive (extendedWeights M (initial (h n)) τ))) :
    ¬ REPred (@TablePositive k) := by
  obtain ⟨f,hf,he⟩ := table_reduction hh M τ e
  intro hp
  have hc : REPred (fun n => TablePositive (f n)) := by
    unfold REPred at *
    exact hp.comp hf.to_comp
  exact hn (hc.of_eq he)

/-- The hypothesis concerns only the fixed matrices and one variable height. The conclusion concerns
all tables, whose letters are data. -/
theorem non_re_of_family
    (H : ∃ (A : Type) (_ : Fintype A) (M : A → Weights) (τ : Scores) (h : ℕ → ℕ),
      Primrec h ∧ ¬ REPred (fun n => Positive (extendedWeights M
        (fun j => if j = 2 then 2*(h n:ℤ) else -(h n:ℤ)) τ))) :
    ∃ k : ℕ, 0 < k ∧ ¬ REPred (@TablePositive k) := by
  obtain ⟨A,hA,M,τ,h,hh,hn⟩ := H
  let _ : Fintype A := hA
  exact ⟨Fintype.card (Option A), Fintype.card_pos,
    non_re_table hh M τ (Fintype.equivFin (Option A)).symm hn⟩

#print axioms GMachine.Tropical.table_reduction
#print axioms GMachine.Tropical.non_re_of_family

end GMachine.Tropical
