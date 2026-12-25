import ThreeColourProofs.RamseyUpperPairs
import ThreeColourProofs.CutRiseCodec

/-!
For every fixed positive number q of colours and arity d+2, a bad
colouring yields a primitive-recursively controlled descent below
T_{d+1}(q). Only the majorant for the norms has to be primitive recursive.
-/
namespace GPalette.Upper
open DescentPH GCut Finset
noncomputable section

variable {q d h k : ℕ} {S : Nodes} {f : Paint q} {g R : ℕ → ℕ}

theorem lift_bad {α : Type} [LinearOrder α] {s : α → ℕ} {a : α}
    (L : Lift s g R q d h k) (hq : 1 ≤ q) (hR : Monotone R)
    (ih : ∀ {Y : Nodes} {p : Paint q}, Bad (d+1) p Y → Trace s g a Y)
    (hb : Bad (d+2) f S) :
    Trace norm (allowance R q d 0) (charge (L.expo a) (L.copies a)) S := by
  apply L.build (A := ∅) hq hR (by simp [Before]) ?_
  · intro Y hY h
    rw [empty_union] at h
    obtain ⟨p,hp⟩ := h.reduce (fun T hT => hb T (hT.trans hY))
    exact ih hp
  · intro U hu hU
    simp [subset_empty.mp hu] at hU

def ordinalLift (q d h k : ℕ) (g : ℕ → ℕ) :
    Lift (@norm h k) g (fun x => g x+1) q d h k where
  expo := id
  copies _ := 1
  finite j := Finite.of_injective _ (GCut.Syntax.Rise.book h k j).injective
  size _ _ hn := pow_norm (hn.trans (Nat.le_succ _)) (Nat.succ_pos _)
  strict _ _ h _ _ _ := replace_last _ h _

def control (q : ℕ) : ℕ → ℕ → ℕ
  | 0 => allowance (pairCost q) q 0 0
  | d+1 => allowance (fun x => control q d x + 1) q (d+1) 0

theorem cost_mono (q : ℕ) : Monotone (pairCost q) :=
  fun _ _ h => Nat.add_le_add_left (Nat.pow_le_pow_right (Nat.succ_pos _)
    (Nat.mul_le_mul_left q h)) _

theorem control_mono (hq : 1 ≤ q) (d : ℕ) : Monotone (control q d) := by
  induction d with
  | zero => exact allowance_mono hq (cost_mono _) _ _
  | succ d ih =>
    rw [control]
    exact allowance_mono hq (fun _ _ h => Nat.succ_le_succ (ih h)) _ _

theorem allowance_pr (hR : Primrec R) (q d : ℕ) : Primrec (allowance R q d 0) := by
  have pow := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hw : Primrec (width q d) :=
    pow.comp (Primrec.const q) (pow.comp Primrec.id (Primrec.const _))
  exact Primrec.nat_mul.comp (pow.comp hw (Primrec.nat_add.comp Primrec.id (Primrec.const 1))) hR

theorem control_pr (q d : ℕ) : Primrec (control q d) := by
  induction d with
  | zero =>
    rw [control]
    apply allowance_pr
    exact Primrec.nat_add.comp (Primrec.const _)
      ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.const _)
        (Primrec.nat_mul.comp (Primrec.const _) Primrec.id))
  | succ d ih =>
    rw [control]
    exact allowance_pr (Primrec.nat_add.comp ih (Primrec.const 1)) _ _

theorem descent (hq : 1 ≤ q) (hb : Bad (d+2) f S) :
    Trace norm (control q d) (reserve q (d+1)) S := by
  induction d generalizing S f with
  | zero =>
    exact lift_bad (a := start q) (pairs q) hq (cost_mono _) unary hb
  | succ d ih =>
    exact lift_bad (a := reserve q (d+1))
      (ordinalLift q (d+1) _ _ (control q d)) hq
      (fun _ _ h => Nat.succ_le_succ (control_mono hq d h)) (fun H => ih H) hb

end
#print axioms control_pr
#print axioms descent
end GPalette.Upper
