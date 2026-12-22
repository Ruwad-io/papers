import ThreeColourProofs.RamseyPairUniformReady

/-! A single constant for all ranks, seeds and endpoint parameters.
The contribution of a level is two additional inference steps above
the more expensive premise. -/
namespace GCut.Syntax.Rise.Uniform
open DescentPH Profile
noncomputable section

variable {d n h k s b : ℕ}

theorem climb_common (hd : 2 ≤ d) (P : Profile (h+1) (k+1) s) (hs : s+1+h ≤ d)
    (H : ∀ {i j : ℕ} (Q : Profile (i+1) (k+1) j),
      j+1+i ≤ d → Contractive Q → Ready Q d b (2*k+4))
    (hP : Contractive P) (hp : Succ P d (b+25) (2*k+4)) :
    U d (b+38+2*k+2*h) (climb P) := by
  induction h generalizing s with
  | zero =>
    have r := H P hs hP
    exact U.up (finite_height hd (by omega) (r.raise (Nat.le_add_right b 25)) hp) (by omega)
  | succ h ih =>
    have r := H P hs hP
    have hc := ih P.jump (by omega) hP.jump (jump_successor hd (by omega) r)
    exact U.up (climb_step hd (by omega) (r.raise (Nat.le_add_right b 25)) hp hc) (by omega)

theorem seeded_first (g : Seed) (hd : 1 ≤ d) (hb : 7 ≤ b) :
    Succ (seeded g (h+1) (k+1)) d b (2*k+4) := by
  intro n _ A _
  rw [seeded_eq,seeded_eq]
  have eq : (fun ρ => g.fast (appendTerm (A ρ) (nilCNF h (k+1)) 1)) =
      (fun ρ x => (g.fast (A ρ))^[x+1] x) := by
    funext ρ x
    exact g.succ (Profile.successor_step _ _)
  rw [eq]
  exact U.up (iterate_major hd (fun _ => g.mono _)) (by omega)

end
#print axioms climb_common
end GCut.Syntax.Rise.Uniform

namespace GCut.Syntax.Rise
open DescentPH Uniform
noncomputable section

theorem uniform_seeded_absolute :
    ∃ C, ∀ {d : ℕ}, 2 ≤ d → ∀ k (g : Seed), Z d 1 (C+5*d+2*k+Nat.clog 2 (k+1))
      [major (fun _ : Env 0 => g.endPoint d k),(major (fun _ : Env 0 => g.run)).dual] := by
  obtain ⟨C,hC⟩ := common_ready
  refine ⟨C+40,?_⟩
  intro d hd k g
  obtain ⟨h,rfl⟩ : ∃ h, d = h+2 := ⟨d-2,by omega⟩
  have H := climb_common (b := provision C (h+2) k) hd (seeded g (h+1) (k+1))
    (by omega) (hC hd) (fun _ _ => le_rfl) (seeded_first g (by omega) (by omega))
  unfold climb at H
  rw [seeded_eq,seeded_eq] at H
  have eq : (fun _ : Env 0 => g.fast (nilCNF (h+1) (k+1))) = (fun _ => g.run) := by
    funext ρ x
    exact g.nil _ _ _
  rw [eq] at H
  have := provision_le C (h+2) k
  exact U.up H (by omega)

end
#print axioms uniform_seeded_absolute
end GCut.Syntax.Rise
