import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
/-! Fixed height Cantor normal forms for the ordinal colouring.
For positive k the bottom exponents are exactly 0,...,k-1. -/
namespace DescentPH
noncomputable section

def family : ℕ → ℕ → Type
  | 0, k => Fin (max k 1)
  | h+1, k => Colex (family h k →₀ ℕ)

instance (h k : ℕ) : LinearOrder (family h k) :=
  Nat.rec (motive := fun m => LinearOrder (family m k))
    (inferInstanceAs (LinearOrder (Fin (max k 1))))
    (fun m ord => by
      letI := ord
      exact inferInstanceAs (LinearOrder (Colex (family m k →₀ ℕ)))) h

instance (h k : ℕ) : Inhabited (family h k) := by
  cases h with
  | zero => exact ⟨(⟨0, by omega⟩ : Fin (max k 1))⟩
  | succ h => exact ⟨toColex (0 : family h k →₀ ℕ)⟩

abbrev lt {h k : ℕ} (a b : family h k) : Prop := a < b

def coeff {h k : ℕ} (a : family (h+1) k) : family h k →₀ ℕ :=
  ofColex a

def bottom {k : ℕ} (a : family 0 k) : ℕ := (a : Fin (max k 1)).val

theorem bottom_lt {k : ℕ} (hk : 1 ≤ k) (a : family 0 k) : bottom a < k := by
  simpa only [bottom, max_eq_left hk] using (a : Fin (max k 1)).isLt

def norm : {h k : ℕ} → family h k → ℕ
  | 0, _, a => bottom a
  | _+1, _, a => max (coeff a).support.card
    ((coeff a).support.sup fun e => max (coeff a e) (norm e))

theorem greater_iff {h k : ℕ} {a b : family (h+1) k} :
    b < a ↔ ∃ e, (∀ d, e < d → coeff b d = coeff a d) ∧ coeff b e < coeff a e := by
  rfl

def delta {h k : ℕ} (a b : family (h+1) k) : family h k :=
  if H : b < a then (greater_iff.mp H).choose else default

def diffs {h k : ℕ} (a : ℕ → family (h+1) k) (i : ℕ) : family h k :=
  delta (a i) (a (i+1))

def falling {h k : ℕ} (d : ℕ → family h k) (i : ℕ) : Prop :=
  ∀ j, j < h → d (i+j+1) < d (i+j)

open Classical in
def color : {h k : ℕ} → (ℕ → family h k) → ℕ → ℕ
  | 0, _, _, _ => 0
  | 1, _, a, i => bottom (diffs a i)
  | h+2, k, a, i =>
    if diffs a i < diffs a (i+1) then k+3*h
    else if diffs a i = diffs a (i+1) then k+3*h+1
    else if falling (diffs a) i then color (diffs a) i else k+3*h+2

end
end DescentPH
