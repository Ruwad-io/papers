import ThreeColourProofs.RamseyPairUniform

/-! The same absolute constants for the successor base, which
is smaller than the bases admitted by Seed. -/
namespace GCut.Syntax.Rise.Uniform
open DescentPH Profile
noncomputable section

variable {d n h k s b : ℕ}

theorem growth_first (hd : 1 ≤ d) (hb : 7 ≤ b) :
    Succ (growth (h+1) (k+1)) d b (2*k+4) := by
  intro n _ A _
  unfold Profile.stmt
  rw [growth_eq,growth_eq]
  have eq : (fun ρ => fast (appendTerm (A ρ) (nilCNF h (k+1)) 1)) =
      (fun ρ x => (fast (A ρ))^[x+1] x) := by
    funext ρ x
    exact fast_succ (successor_step _ _)
  rw [eq]
  exact U.up (iterate_major hd (fun _ => (fast_strict _).monotone)) (by omega)

theorem initial (d h k : ℕ) :
    U d 2 [major (fun _ : Env 0 => fast (nilCNF (h+1) (k+1)))] := by
  apply U.all (.head _) (Ξ := [need (atHead (fun _ => fast (nilCNF (h+1) (k+1))))])
  · simp [List.cons_subset]
  apply need_of_term (.succ (.var 0)) (by simp [Term.depth])
  intro ρ
  exact (fast_zero (nil_step _ _ (ρ 0))).le

end
#print axioms growth_first
end GCut.Syntax.Rise.Uniform

namespace GCut.Syntax.Rise
open DescentPH Uniform
noncomputable section

theorem uniform_tower_absolute :
    ∃ C, ∀ {d : ℕ}, 2 ≤ d → ∀ {k : ℕ}, 1 ≤ k → Z d 1 (C+5*d+2*k+Nat.clog 2 (k+1))
      [major (fun _ : Env 0 => endPoint d k)] := by
  obtain ⟨C,hC⟩ := common_ready
  refine ⟨C+41,?_⟩
  intro d hd k hk
  obtain ⟨h,rfl⟩ : ∃ h, d = h+2 := ⟨d-2,by omega⟩
  have H := climb_common (b := provision C (h+2) k) hd (growth (h+1) (k+1))
    (by omega) (hC hd) (fun _ _ => le_rfl) (growth_first (by omega) (by omega))
  unfold climb Profile.stmt at H
  rw [growth_eq,growth_eq] at H
  have eq : (fun _ : Env 0 => fast (tower (h+1) k)) =
      (fun _ => endPoint (h+2) k) := by
    funext ρ x
    exact tower_endPoint (h+1) k x hk
  rw [eq] at H
  have := provision_le C (h+2) k
  let F : Rate 0 := fun _ => fast (nilCNF (h+1) (k+1))
  refine U.up (U.cut hd (major_neg F) ?_ ?_ H (initial _ h k)) (by omega)
  · simp [List.cons_subset,F]
  · simp [List.cons_subset,F]

end
#print axioms uniform_tower_absolute
end GCut.Syntax.Rise
