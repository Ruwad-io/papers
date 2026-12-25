import ThreeColourProofs.RelGrowBase
import ThreeColourProofs.CutRiseTower

/-! Gentzen's construction is independent of the bottom function.
Only strict growth at each level, successor iteration and the law at
limits are used to derive the tower from the base. -/
namespace GCut.Syntax.Rise
open DescentPH
noncomputable section

variable {d n h k : ℕ} (g : Seed)

def seeded (h k : ℕ) : Profile h k 1 where
  formula a := fun x y : ℕ => g.fast a x ≤ y
  index := id
  adjust _ := id
  le _ := le_rfl
  bound _ hv := hv
  limit := by
    intro a b x he
    change (fun y : ℕ => g.fast a x ≤ y) = (fun y : ℕ => g.fast b x ≤ y)
    change step a x = some (b,false) at he
    rw [g.limit he]

theorem seeded_eq (A : Env n → family h k) :
    (seeded g h k).stmt A = major (fun ρ => g.fast (A ρ)) := by
  rw [Profile.stmt,game,game_no]
  rfl

theorem seeded_succ (hd : 1 ≤ d) (h k : ℕ) :
    Profile.Successor (seeded g (h+1) k) d := by
  intro n A _
  rw [seeded_eq,seeded_eq]
  have eq : (fun ρ => g.fast (appendTerm (A ρ) (nilCNF h k) 1)) =
      (fun ρ x => (g.fast (A ρ))^[x+1] x) := by
    funext ρ x
    exact g.succ (Profile.successor_step _ _)
  rw [eq]
  exact iterate_major hd (fun ρ => g.mono _)

theorem seeded_tower (hd : h+2 ≤ d) (k : ℕ) :
    Pr d [major (fun _ : Env 0 => g.endPoint (h+2) k),
      (major (fun _ : Env 0 => g.run)).dual] := by
  have hp := Profile.tower_power (h := h) (seeded g (h+1) (k+1))
    (by omega : 2 ≤ d) (by omega) (seeded_succ g (by omega) _ _)
  let A : Env 0 → family (h+1) (k+1) := fun _ => nilCNF _ _
  have hx := hp 0 A (Small.const _) (fun _ => high_nil _)
  rw [seeded_eq,seeded_eq] at hx
  have eq : (fun ρ => g.fast (A ρ)) = (fun _ : Env 0 => g.run) := by
    funext ρ x
    exact g.nil _ _ _
  rw [eq] at hx
  exact hx

variable {Γ : Seqn n} {F G : Rate n}

theorem Pr.apply_rate (hd : 2 ≤ d) (p : Pr d (major F :: Γ))
    (q : Pr d [major G,(major F).dual]) : Pr d (major G :: Γ) := by
  apply Pr.cut hd (major_neg F) _ _ q p
  · simp [List.cons_subset]
  · rw [Formula.dual_dual]
    exact List.cons_subset_cons _ (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem Pr.chain (hd : 2 ≤ d) (mono : ∀ ρ, Monotone (G ρ))
    (p : Pr d (major F :: Γ)) (q : Pr d (major G :: Γ)) :
    Pr d (major (fun ρ x => G ρ (F ρ x)) :: Γ) := by
  let R : Rate n := fun ρ x => G ρ (F ρ x)
  have hc : Pr d (major R :: (major G).dual :: Γ) := by
    apply Pr.cut hd (major_neg F) _ _ (compose (by omega) mono (F := F)) p
    · simp [R,List.cons_subset]
    · rw [Formula.dual_dual]
      apply List.cons_subset_cons
      exact List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (List.Subset.refl _))
  apply Pr.cut hd (major_neg G) _ _ hc q
  · simp [List.cons_subset,R]
  · rw [Formula.dual_dual]
    exact List.cons_subset_cons _ (List.subset_cons_of_subset _ (List.Subset.refl _))

end
#print axioms seeded_tower
#print axioms Pr.apply_rate
#print axioms Pr.chain
end GCut.Syntax.Rise
