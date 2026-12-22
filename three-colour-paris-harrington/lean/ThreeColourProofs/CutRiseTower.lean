import ThreeColourProofs.CutRiseSuccessor

/-!
The active rank s+1 increases by one at each descent of one level in the tower. At the last
level the lemma on finite exponents works directly at the active rank.
-/
namespace GCut.Syntax.Rise
open DescentPH
noncomputable section
variable {d n h k s : ℕ}

namespace Profile

theorem tower_power (P : Profile (h+1) (k+1) s)
    (hd : 2 ≤ d) (hs : s+1+h ≤ d) (hp : Successor P d) :
    Power P d (tower h k) := by
  induction h generalizing s with
  | zero => exact finite_power hd (by omega) hp _
  | succ h ih =>
    have hjs : s+1+1 ≤ d := by omega
    have hj := ih P.jump (by omega) (jump_successor hd (by omega))
    intro n A ha hh
    let B : Env n → family (h+1) (k+1) := fun _ => nilCNF _ _
    let E : Env n → family (h+1) (k+1) := fun _ => tower (h+1) k
    have pp : Pr d [P.jump.stmt E,(P.jump.stmt B).dual] :=
      hj n B (Small.const _) (fun _ => high_nil _)
    have pb : Pr d [P.jump.stmt B] := jump_zero hd (by omega) hp n
    have pe : Pr d [P.jump.stmt E] := by
      apply game_cut hjs (fun ρ => P.jump.formula (B ρ)) _ _ pb pp
      · exact List.cons_subset_cons _ (List.nil_subset _)
      · simp [stmt,List.cons_subset]
    have hu := P.jump_use (E := E) hd (by omega) ha hh
    apply game_cut hjs (fun ρ => P.jump.formula (E ρ)) _ _ pe hu
    · exact List.cons_subset_cons _ (List.nil_subset _)
    · simp [stmt,List.cons_subset,E]

end Profile

theorem growth_succ (hd : 2 ≤ d) (h k : ℕ) :
    Profile.Successor (growth (h+1) k) d := by
  intro n A _
  unfold Profile.stmt
  rw [growth_eq,growth_eq]
  exact boost_zero (by omega : 1 ≤ d) (nil_step h k) _ A
    (fun _ i hi => False.elim ((nil_le i).not_gt hi))

theorem full_tower (hd : h+2 ≤ d) (hk : 1 ≤ k) :
    Pr d [major (fun _ : Env 0 => endPoint (h+2) k)] := by
  have hd' : 2 ≤ d := by omega
  have hp := Profile.tower_power (h := h) (growth (h+1) (k+1))
    hd' (by omega) (growth_succ hd' _ _)
  let A : Env 0 → family (h+1) (k+1) := fun _ => nilCNF _ _
  have hx := hp 0 A (Small.const _) (fun _ => high_nil _)
  unfold Profile.stmt at hx
  rw [growth_eq,growth_eq] at hx
  have htop : (fun ρ => fast (appendTerm (A ρ) (tower h k) 1)) =
      (fun _ : Env 0 => endPoint (h+2) k) := by
    funext ρ x
    exact tower_endPoint (h+1) k x hk
  rw [htop] at hx
  let F : Rate 0 := fun ρ => fast (A ρ)
  have hz : Pr d [major F] := by
    apply Pr.all (B := need (atHead F)) (.head _) (Ξ := [need (atHead F)])
    · simp [List.cons_subset]
    apply need_of_term (.succ (.var 0))
    intro ρ
    exact (fast_zero (nil_step _ _ (ρ 0))).le
  apply Pr.cut hd' (major_neg F) _ _ hx hz
  · simp [List.cons_subset,F]
  · simp [List.cons_subset]

end
#print axioms Profile.tower_power
#print axioms growth_succ
#print axioms full_tower
end GCut.Syntax.Rise
