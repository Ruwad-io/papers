import ThreeColourProofs.UniformRiseProgramStep
import ThreeColourProofs.RamseyPairUniform

/-!
At the last jump, the 2k rules and the cost of the first use of the previous profile belong to
two different branches. The other jumps use the estimates of RamseyPairUniform.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section

open Profile
variable {d n h k s b : ℕ}

theorem finite_local {P : Profile 1 (k+1) s}
    (hd : 2 ≤ d) (hs : s+1 ≤ d) (r : FiniteBudget P d b (2*k+4)) (hp : Succ P d b (2*k+4)) :
    U d (b+2*k+2) (climb P) := by
  let A : Env 0 → family 1 (k+1) := fun _ => nilCNF _ _
  have ha : Fits A (band (DescentPH.tower 0 k)) := by intro ρ x _; simp [A]
  exact finite_power_direct hd hs r hp (DescentPH.tower 0 k)
    (show 0+2*bottom (DescentPH.tower 0 k)+3 ≤ 2*k+4 by change 0+2*k+3 ≤ _; omega)
    A ha (fun _ => high_nil _) (fun _ => 1) (fun _ => le_rfl)

theorem program_step {P : Profile 2 (k+1) s} {c : ℕ} (hP : Contractive P)
    (hd : 2 ≤ d) (hs : s+2 ≤ d) (hl : LocalCost d b) (hb : 3*s+6 ≤ b)
     (hp : Succ P d b (2*k+4))
    (p : U d c (climb (program P hP))) : U d (max (b+13) c+2) (climb P) := by
  let B : Env 0 → family 1 (k+1) := fun _ => nilCNF _ _
  let E : Env 0 → family 1 (k+1) := fun _ => DescentPH.tower 1 k
  let A : Env 0 → family 2 (k+1) := fun _ => nilCNF _ _
  have ha : ∀ ρ, decode (E ρ) 0 = A ρ := fun _ => decode_zero _
  have pb : U d (b+12) [(program P hP).stmt B] := program_zero hP hd (by omega) hl hb hp (by omega)
  have pe : U d (max (b+13) c+1) [(program P hP).stmt E] := by
    refine U.up (game_cut hs (fun ρ => (program P hP).formula (B ρ)) ?_ ?_ pb p) (by omega)
    · exact List.cons_subset_cons _ (List.nil_subset _)
    · simp [climb,Profile.stmt,List.cons_subset,B,E]
  have hz : U d b [need (fun ρ : Env 1 => Nat.pair 0 (ρ 0))] :=
    hl.pair 0 (by decide)
  have hu := program_use (E := E) hP hd (by omega) hb (fun _ => 0) hz ha
  refine U.up (game_cut hs (fun ρ => (program P hP).formula (E ρ)) ?_ ?_ pe hu) (by omega)
  · exact List.cons_subset_cons _ (List.nil_subset _)
  · simp [climb,Profile.stmt,List.cons_subset,A,E,DescentPH.tower]

theorem climb_positive (hd : 2 ≤ d) (P : Profile (h+2) (k+1) s) (hs : s+2+h ≤ d)
    (hl : LocalCost d b) (hb : 3*d+6 ≤ b)
    (H : ∀ {i j : ℕ} (Q : Profile (i+1) (k+1) j),
      j+1+i ≤ d → Contractive Q → Ready Q d (b+2*k) (2*k+4))
    (hP : Contractive P) (hp : Succ P d (b+2*k+25) (2*k+4)) :
    U d (b+38+2*k+2*(h+1)) (climb P) := by
  induction h generalizing s with
  | zero =>
    have h₀ : FiniteBudget (program P hP) d (b+25) (2*k+4) :=
      program_budget hP (hl.raise (by omega)) (by omega)
    have h₁ := finite_local hd (by omega) h₀ (program_successor hP hd (by omega) hl (by omega))
    have h₂ := program_step hP hd (by omega) (hl.raise (by omega)) (by omega) hp h₁
    exact U.up h₂ (by omega)
  | succ h ih =>
    have r := H P (by omega) hP
    have hc := ih P.jump (by omega) hP.jump (jump_successor hd (by omega) r)
    exact U.up (climb_step hd (by omega) (r.raise (Nat.le_add_right _ 25)) hp hc) (by omega)

end
#print axioms finite_local
#print axioms program_step
#print axioms climb_positive
end GCut.Syntax.Rise.Uniform
