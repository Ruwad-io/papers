import ThreeColourProofs.UniformRiseLocal
import ThreeColourProofs.RamseyPairUniformCode

/-!
The last jump needs a program that reads the exponent. The new parameter is bounded by a fixed
function of the old challenge, whatever the number of variables and the exponent.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section

open Profile
variable {d n k s b N : ℕ} (P : Profile 2 (k+1) s)

def programForm (e : family 1 (k+1)) : Play (s+2) :=
  fun i : ℕ =>
    let a := decode e (Nat.unpair i).1
    meet (P.formula a) (pad (act (P.formula (appendTerm a e 1)) (Nat.unpair i).2))

def programAdjust (e : family 1 (k+1)) (i : ℕ) :=
  let a := decode e (Nat.unpair i).1
  Nat.pair (backCode (Nat.unpair i).1) (P.adjust (appendTerm a e 1) (Nat.unpair i).2)

def program (hP : Contractive P) : Profile 1 (k+1) (s+1) where
  formula := programForm P
  index := fun i => P.index (Nat.unpair i).2
  adjust := programAdjust P
  le := fun i => (P.le _).trans (Nat.unpair_right_le i)
  bound := by
    intro n E v _ hv
    exact (((hv.left.pair (Small.const 0)).add (Small.const 1))).pair
      (hv.right.mono (fun _ => hP _ _))
  limit := by
    intro e f i he
    let a := decode e (Nat.unpair i).1
    have ht := step_app (decode_high e (Nat.unpair i).1) (P.index (Nat.unpair i).2)
    rw [he,advance] at ht
    have hm := P.limit (Nat.unpair i).2 ht
    change meet (P.formula a) (pad (act (P.formula (appendTerm a e 1)) (Nat.unpair i).2)) =
      act (programForm P f) (programAdjust P e i)
    simp only [programAdjust,act,programForm,Nat.unpair_pair]
    rw [decode_back he]
    exact congrArg (fun z => meet (P.formula a) (pad z)) hm

variable {P}

theorem program_budget (hP : Contractive P) (hl : LocalCost d b) (hb : 3*(s+1)+6 ≤ b) :
    FiniteBudget (program P hP) d b N := by
  refine ⟨hb,?_⟩
  intro n A w _ _ hw
  apply hl.one
  intro ρ
  apply (hw ρ).trans
  apply max_le (localMax_ge _)
  exact pair_le (backCode_le (Nat.unpair_left_le _))
    ((hP _ _).trans (Nat.unpair_right_le _))

theorem contracted_budget {P : Profile 1 (k+1) s}
    (hP : Contractive P) (hl : LocalCost d b) (hb : 3*s+6 ≤ b) :
    FiniteBudget P d b N := by
  refine ⟨hb,?_⟩
  intro n A w _ _ hw
  exact hl.one (fun ρ => (hw ρ).trans ((max_le le_rfl (hP _ _)).trans (localMax_ge _)))

end
#print axioms program
#print axioms program_budget
end GCut.Syntax.Rise.Uniform
