import ThreeColourProofs.DescentPHStep
import Mathlib.Logic.Function.Iterate
/-! Fast growing hierarchy at bounded height, via the canonical steps. -/
namespace DescentPH
noncomputable section

variable {h k : ℕ}

local instance : WellFoundedRelation (family h k) where
  rel := (· < ·)
  wf := wellFounded_lt

def fast (a : family h k) : ℕ → ℕ := fun x =>
  match hs : step a x with
  | none => x+1
  | some (b, flag) => (fast b)^[times flag x] x
termination_by a
decreasing_by exact step_lt hs

theorem fast_zero {a : family h k} {x : ℕ} (H : step a x = none) :
    fast a x = x+1 := by
  rw [fast]
  split <;> simp_all

theorem fast_step {a b : family h k} {x : ℕ} {flag : Bool} (H : step a x = some (b,flag)) :
    fast a x = (fast b)^[times flag x] x := by
  rw [fast]
  split <;> simp_all

theorem fast_limit {a b : family h k} {x : ℕ} (H : step a x = some (b,false)) :
    fast a x = fast b x := fast_step H

theorem fast_succ {a b : family h k} {x : ℕ} (H : step a x = some (b,true)) :
    fast a x = (fast b)^[x+1] x := fast_step H

/-- For h,k positive, F_{T_{h-1}(k)}(x), evaluated after its first step. -/
def endPoint : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x+1
  | h+1, k, x =>
    (fast (topStep h k x).1)^[times (topStep h k x).2 x] x

end
end DescentPH
#print axioms DescentPH.endPoint
#print axioms DescentPH.fast_step
