import ThreeColourProofs.CutRiseIterate

/-!
The parameter i grows from 0 to x+1. The law in negative form concerns the index x+1−i. Beyond
x, the step from index 0 to itself follows by weakening the majorant.
-/
namespace GCut.Syntax.Rise
variable {d n s : ℕ}

theorem Pr.reverse (u : Term n) {A : Formula (n+1)} {Γ : Seqn n}
    (hs : s ≤ d) (hp : Positive s A.dual)
    (base : Pr d ((A.inst .zero).dual :: Γ))
    (step : Pr d [A,A.inc.dual]) :
    Pr d ((A.inst u).dual :: Γ) := by
  apply Pr.ind u hs hp _ _ _ base step <;> simp [List.cons_subset]

theorem diagonal_major (hd : 2 ≤ d) (F : Env n → ℕ → ℕ → ℕ)
    (mono : ∀ ρ i x, F ρ i x ≤ F ρ (i+1) x)
    (step : ∀ (σ : Env (n+2) → Env n) (i : Env (n+2) → ℕ),
      Pr d [major (fun ρ => F (σ ρ) (i ρ+1)),(major (fun ρ => F (σ ρ) (i ρ))).dual]) :
    Pr d [major (fun ρ x => F ρ (x+1) x),(major (fun ρ => F ρ 0)).dual] := by
  apply introduce_major
  let I : Rate (n+2) := fun ρ => F (tail (tail ρ)) (tail ρ 0+1-ρ 0)
  let A := need (atHead (fun ρ x => F ρ (x+1) x))
  have base : Pr d [((major I).inst .zero).dual,A] := by
    simp only [major_inst,I,tail_push,push_zero,Term.eval,Nat.sub_zero]
    exact apply_major (.var 0) (fun _ => le_rfl)
  have st : Pr d [major I,(major I).inc.dual] := by
    let σ := fun ρ : Env (n+2) => tail (tail ρ)
    let i := fun ρ : Env (n+2) => tail ρ 0 - ρ 0
    rw [major_inc]
    have hi : (fun ρ : Env (n+2) => I (push (ρ 0+1) (tail ρ))) =
        (fun ρ => F (σ ρ) (i ρ)) := by
      funext ρ
      simp [I,σ,i]
    rw [hi]
    apply major_trans hd (step σ i)
    apply major_smaller
    intro ρ y
    have hh : tail ρ 0+1-ρ 0 = i ρ+1 ∨ tail ρ 0+1-ρ 0 = i ρ := by
      unfold i
      omega
    unfold I
    rcases hh with hh|hh
    · rw [hh]
    · rw [hh]; exact mono _ _ _
  have final := Pr.reverse (.succ (.var 0)) hd (major_neg I) base st
  simpa only [major_inst,I,tail_push,push_zero,Term.eval,Nat.sub_self] using final

#print axioms Pr.reverse
#print axioms diagonal_major
end GCut.Syntax.Rise
