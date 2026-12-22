import ThreeColourProofs.RelGrowSeed
import ThreeColourProofs.RelGrowTower

/-! Any primitive-recursively bounded choice of an input is available
in the interpreted calculus. A single such input attains the largest
least answer in a finite prefix. Its selection need not be computable. -/
namespace GCut.Syntax.Rise
open DescentPH
noncomputable section
open scoped Classical

variable {d : ℕ} {Q : Rule} {v f : ℕ → ℕ}

theorem oracle_at (hd : 2 ≤ d) (hv : Small (fun ρ : Env 1 => v (ρ 0)))
    (hf : ∀ x y, Q (v x) y → f x ≤ max (x+1) y) :
    Pr d [major (fun _ : Env 0 => f),(law Q).dual] := by
  let G : Env 1 → Play 2 := fun _ => Q
  let H : Amount 1 := fun ρ => f (ρ 0)
  have he : (law Q).dual.weaken = (game 2 G).dual := by
    rw [game,game_no]
    rfl
  apply Pr.all (B := need H) (.head _) (Ξ := [need H,(law Q).dual.weaken])
  · apply List.cons_subset_cons
    simp
  rw [he]
  apply swap
  apply Pr.choose_small (s := 1) hd (by omega) hv
  let R : Env 2 → Prop := fun ρ => ¬ Q (v (ρ 1)) (ρ 0)
  apply Pr.all (B := .atom R) (.head _) (Ξ := [.atom R,(need H).weaken])
  · apply List.cons_subset_cons
    simp
  rw [need_weaken]
  let S : Env 3 → Prop := fun ρ => f (ρ 2) ≤ ρ 0
  let target : Formula 2 := .ex (.atom S)
  let A := (.atom S : Formula 3).inst (.succ (.var 1))
  let B := (.atom S : Formula 3).inst (.var 0)
  apply Pr.ex (B := .atom S) (.succ (.var 1)) (.tail _ (.head _))
    (Δ := [A,.atom R,target])
  · exact List.Subset.refl _
  apply Pr.ex (B := .atom S) (.var 0) (.tail _ (.tail _ (.head _)))
    (Δ := [B,A,.atom R])
  · apply List.cons_subset_cons
    exact List.cons_subset_cons _ (List.cons_subset_cons _ (List.nil_subset _))
  apply Pr.ax
  intro ρ
  by_cases h : Q (v (ρ 1)) (ρ 0)
  · rcases le_max_iff.mp (hf _ _ h) with ha|hb
    · exact ⟨_,.tail _ (.head _),ha⟩
    · exact ⟨_,.head _,hb⟩
  · exact ⟨_,.tail _ (.tail _ (.head _)),h⟩

theorem oracle_max (hd : 2 ≤ d) (hQ : ∀ i, ∃ y, Q i y) :
    Pr d [major (fun _ : Env 0 => fun x => max (x+1) (replyMax hQ x)),(law Q).dual] := by
  choose v hv he using reply_attained hQ
  apply oracle_at (v := v) hd ((Small.proj 0).mono (fun ρ => hv (ρ 0)))
  intro x y h
  exact max_le_max le_rfl ((he x).le.trans (Nat.find_min' (hQ _) h))

theorem oracle_major (hd : 2 ≤ d) (hQ : ∀ i, ∃ y, Q i y) :
    Pr d [major (fun _ : Env 0 => (replySeed hQ).run),(law Q).dual] := by
  have ht : Nat.Primrec (fun x => 3*x) :=
    Primrec.nat_iff.mp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
  have hp := Pr.chain (G := fun _ : Env 0 => fun x => 3*x) hd
    (fun _ _ _ h => Nat.mul_le_mul_left 3 h) (oracle_max hd hQ)
    (Pr.side (List.cons_subset_cons _ (List.nil_subset _)) (primitive_major hd ht))
  apply Pr.apply_rate hd hp
  apply major_smaller
  intro ρ x
  change 2*x+2+replyMax hQ x ≤ 3*max (x+1) (replyMax hQ x)
  omega

end
#print axioms oracle_at
#print axioms oracle_max
#print axioms oracle_major
end GCut.Syntax.Rise
