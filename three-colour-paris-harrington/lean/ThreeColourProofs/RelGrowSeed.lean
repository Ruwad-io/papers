import ThreeColourProofs.RelGrowBase
import ThreeColourProofs.PHGrade

/-! The oracle is measured by the least available answer, independently
of the cost of computing or recognizing that answer. -/
namespace GCut.Syntax
open DescentPH
noncomputable section
open scoped Classical

variable {Q : Rule} (hQ : ∀ i, ∃ y, Q i y) {i x : ℕ}

def replyMax : ℕ → ℕ
  | 0 => Nat.find (hQ 0)
  | j+1 => max (replyMax j) (Nat.find (hQ (j+1)))

theorem reply_mono : Monotone (replyMax hQ) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [replyMax]
  exact le_max_left _ _

theorem reply_le (hix : i ≤ x) : Nat.find (hQ i) ≤ replyMax hQ x := by
  refine le_trans ?_ (reply_mono hQ hix)
  cases i with
  | zero => exact le_rfl
  | succ i => exact le_max_right _ _

theorem reply_attained (x : ℕ) :
    ∃ i ≤ x, replyMax hQ x = Nat.find (hQ i) := by
  induction x with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ x ih =>
    rw [replyMax]
    rcases max_choice (replyMax hQ x) (Nat.find (hQ (x+1))) with h|h
    · obtain ⟨i,hi,he⟩ := ih
      exact ⟨i,by omega,h.trans he⟩
    · exact ⟨x+1,le_rfl,h⟩

def replySeed : Seed where
  run x := 2*x+2+replyMax hQ x
  strict := by
    intro x y h
    have := reply_mono hQ h.le
    dsimp only
    omega
  big _ := Nat.le_add_right _ _

theorem reply_answer (hix : i ≤ x) : ∃ y ≤ (replySeed hQ).run x, Q i y :=
  ⟨_,(reply_le hQ hix).trans (Nat.le_add_left _ _),Nat.find_spec (hQ i)⟩

end
#print axioms reply_attained
#print axioms replySeed
#print axioms reply_answer
end GCut.Syntax
