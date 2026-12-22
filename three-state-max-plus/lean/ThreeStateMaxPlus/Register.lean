import ThreeStateMaxPlus.Machine
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Group.Finsupp

noncomputable section

namespace GMachine

abbrev Store := ℕ →₀ ℕ
abbrev unitR (i : ℕ) : Store := Finsupp.single i 1

inductive Reg : Rel Store → Prop
  | inc (i : ℕ) : Reg (fun s t => t = s + unitR i)
  | dec (i : ℕ) : Reg (fun s t => s = t + unitR i)
  | check (i : ℕ) : Reg (fun s t => t = s ∧ s i = 0)

def start (n : ℕ) : Store := Finsupp.single 0 n

@[simp] theorem start_zero (n : ℕ) : start n 0 = n := Finsupp.single_eq_same

end GMachine
end
