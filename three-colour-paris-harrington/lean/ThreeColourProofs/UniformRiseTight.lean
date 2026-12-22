import ThreeColourProofs.UniformRiseProgramTower
import ThreeColourProofs.UniformRiseHalf

/-!
An absolute constant, a linear dependence on d and the optimal coefficient two in k, with no
remaining logarithmic term.
-/
namespace GCut.Syntax.Rise
open DescentPH
noncomputable section

namespace Uniform

theorem tight_climb {d h b k : ℕ} (g : Seed) (hd : h+2 = d)
    (hl : LocalCost d b) (hb : 3*d+6 ≤ b)
    (H : ∀ {i j : ℕ} (Q : Profile (i+1) (k+1) j),
      j+1+i ≤ d → Contractive Q → Ready Q d (b+2*k) (2*k+4)) :
    U d (b+38+2*k+2*h) (climb (seeded g (h+1) (k+1))) := by
  cases h with
  | zero =>
    have r : FiniteBudget (seeded g 1 (k+1)) d b (2*k+4) :=
      contracted_budget (fun _ _ => le_rfl) hl (by omega)
    exact U.up (finite_local (by omega) (by omega) r
      (seeded_first g (by omega) (by omega))) (by omega)
  | succ h =>
    exact climb_positive (by omega) (seeded g (h+2) (k+1)) (by omega) hl hb H
      (fun _ _ => le_rfl) (seeded_first g (by omega) (by omega))

end Uniform
open Uniform

theorem uniform_seeded_tight :
    ∃ C, ∀ {d : ℕ}, 2 ≤ d → ∀ k (g : Seed), Z d 1 (C+5*d+2*k)
      [major (fun _ : Env 0 => g.endPoint d k),(major (fun _ : Env 0 => g.run)).dual] := by
  obtain ⟨A,hA⟩ := common_ready
  obtain ⟨B,hB⟩ := local_cost
  refine ⟨max A B+40,?_⟩
  intro d hd k g
  obtain ⟨h,rfl⟩ : ∃ h, d = h+2 := ⟨d-2,by omega⟩
  let b := max A B+3*(h+2)+6
  have hc : provision A (h+2) k ≤ b+2*k := by
    have := provision_le A (h+2) k
    have hi : Nat.clog 2 (k+1) ≤ k := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
    unfold b
    omega
  have hl : LocalCost (h+2) b := LocalCost.raise (hB hd) (by unfold b; omega)
  have H := tight_climb (k := k) g (h := h) rfl hl (by unfold b; omega)
    (fun P hs hp => (hA hd P hs hp).raise hc)
  unfold climb at H
  rw [seeded_eq,seeded_eq] at H
  have eq : (fun _ : Env 0 => g.fast (nilCNF (h+1) (k+1))) = (fun _ => g.run) := by
    funext ρ x
    exact g.nil _ _ _
  rw [eq] at H
  exact U.up H (by unfold b; omega)

/-- The minimum over proofs of free term depth exists. The upper bound always uses depth one. -/
theorem seeded_height_window :
    ∃ C, ∀ {d : ℕ}, 2 ≤ d → ∀ k (g : Seed), ∃ m,
      2*k ≤ m+2 ∧ m ≤ C+5*d+2*k ∧
      (∃ t, Z d t m [major (fun _ : Env 0 => g.endPoint d k),(major (fun _ : Env 0 => g.run)).dual]) ∧
      ∀ l t, Z d t l [major (fun _ : Env 0 => g.endPoint d k),(major (fun _ : Env 0 => g.run)).dual] →
        m ≤ l := by
  classical
  obtain ⟨C,hC⟩ := uniform_seeded_tight
  refine ⟨C,?_⟩
  intro d hd k g
  let Γ : Seqn 0 := [major (fun _ => g.endPoint d k),(major (fun _ => g.run)).dual]
  have h : ∃ l t, Z d t l Γ := ⟨_,_,hC hd k g⟩
  obtain ⟨t,p⟩ := Nat.find_spec h
  exact ⟨Nat.find h,seeded_height_lower hd p,Nat.find_min' h ⟨_,hC hd k g⟩,
    ⟨t,p⟩,fun l t q => Nat.find_min' h ⟨t,q⟩⟩

end
#print axioms Uniform.tight_climb
#print axioms uniform_seeded_tight
#print axioms seeded_height_window
end GCut.Syntax.Rise
