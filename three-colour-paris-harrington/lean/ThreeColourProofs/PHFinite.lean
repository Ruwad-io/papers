import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Iterate
import Mathlib.Data.Nat.Basic

/-! The finite levels with the successor-index convention of Freund. -/
namespace DescentPH

def ff : ℕ → ℕ → ℕ
  | 0, x => x+1
  | i+1, x => (ff i)^[x+1] x

@[simp] theorem ff_zero (x : ℕ) : ff 0 x = x+1 := rfl
theorem ff_succ (i x : ℕ) : ff (i+1) x = (ff i)^[x+1] x := rfl

theorem iterates_mono {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n) (x : ℕ) :
    Monotone (fun k : ℕ => f^[k] x) := by
  apply monotone_nat_of_le_succ
  intro k
  exact (hf (f^[k] x)).trans_eq (Function.iterate_succ_apply' f k x).symm

theorem ff_grow (i x : ℕ) : x < ff i x := by
  induction i generalizing x with
  | zero => exact Nat.lt_succ_self x
  | succ i ih =>
    rw [ff_succ]
    have hi : ∀ y, y ≤ ff i y := by
      intro y
      exact (ih y).le
    exact (ih x).trans_le (iterates_mono hi x (show 1 ≤ x+1 by omega))

theorem ff_count (i x : ℕ) {j k : ℕ} (h : j ≤ k) :
    (ff i)^[j] x ≤ (ff i)^[k] x :=
  iterates_mono (fun y => (ff_grow i y).le) x h

theorem ff_mono (i : ℕ) : Monotone (ff i) := by
  induction i with
  | zero => exact fun _ _ h => Nat.succ_le_succ h
  | succ i ih =>
    intro x y h
    rw [ff_succ, ff_succ]
    exact (ih.iterate _ h).trans (ff_count i y (Nat.succ_le_succ h))

theorem ff_level {i j : ℕ} (h : i ≤ j) (x : ℕ) : ff i x ≤ ff j x := by
  suffices Monotone (fun t => ff t x) from this h
  apply monotone_nat_of_le_succ
  intro k
  exact ff_count k x (show 1 ≤ x+1 by omega)

end DescentPH
#print axioms DescentPH.ff_mono
#print axioms DescentPH.ff_level
