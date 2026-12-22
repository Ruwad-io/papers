import ThreeColourProofs.RamseyPairLift

/-! Each arity after three costs one ordinal exponentiation. -/
namespace GPalette.Pair
open DescentPH GCut Finset Upper
noncomputable section
open scoped Classical

variable {q k l m n d s p x : ℕ} {S T U : Nodes} {f : Paint 2} {c : Fin 2}

def cost (q : ℕ) : ℕ → ℕ → ℕ
  | 0 => allowance (expense q) 2 1 0
  | i+1 => allowance (fun x => cost q i x + 1) 2 (i+2) 0

theorem cost_mono (q d : ℕ) : Monotone (cost q d) := by
  induction d with
  | zero => exact allowance_mono (by decide : 1 ≤ 2) (expense_mono q) _ _
  | succ d ih =>
    rw [cost]
    exact allowance_mono (by decide : 1 ≤ 2) (fun _ _ h => Nat.succ_le_succ (ih h)) _ _

theorem skip_anchor (R : ℕ → ℕ) (d x : ℕ) :
    allowance R 2 d ({0} : Nodes).card x ≤ allowance R 2 d 0 x :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 2))
    (Nat.sub_le_sub_left (Nat.zero_le _) _))

theorem start_coherent (f : Paint 2) (d : ℕ) (S : Nodes) : Coherent (d+2) f {0} S := by
  intro U hu hU
  have := card_le_card hu
  rw [card_singleton] at this
  omega

theorem descent (hb : Avoid s k (d+3) f S) (hlo : ∀ x ∈ S, s+(d+3)+k ≤ x) :
    Trace norm (cost (k+k+1) d) (reserve (k+k+1) (d+1)) S := by
  induction d generalizing s f S with
  | zero =>
    have ho : Before {0} S := by
      intro i hi x hx
      rw [mem_singleton.mp hi]
      have := hlo _ hx
      omega
    rw [cost]
    refine (build (a := start (k+k+1)) ho (start_coherent f 0 S) ?_).mono
      (fun x _ => skip_anchor _ _ x)
    intro Y hY hs
    rw [singleton_union] at hs
    obtain ⟨g,hg⟩ := hb.reduce hY hs
    exact (hg.classes (fun x hx => by have := hlo x (hY hx); omega)).trace
  | succ d ih =>
    have ho : Before {0} S := by
      intro i hi x hx
      rw [mem_singleton.mp hi]
      have := hlo _ hx
      omega
    rw [cost]
    refine ((ordinalLift 2 (d+2) _ _ (cost (k+k+1) d)).build
      (a := reserve (k+k+1) (d+1)) (by decide)
      (fun _ _ h => Nat.succ_le_succ (cost_mono _ _ h)) ho (start_coherent f (d+1) S)
      ?_).mono (fun x _ => skip_anchor _ _ x)
    intro Y hY hs
    rw [singleton_union] at hs
    obtain ⟨g,hg⟩ := hb.reduce hY hs
    exact ih hg (fun x hx => by have := hlo x (hY hx); omega)

end
#print axioms descent
end GPalette.Pair
