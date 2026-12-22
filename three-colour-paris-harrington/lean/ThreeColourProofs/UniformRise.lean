import ThreeColourProofs.UniformRiseTower

/-!
The same height, the same rank and the same terms for all bases g. The interpreted atoms and the
profiles change with g. The construction does not measure the size of their descriptions.
-/
namespace GCut.Syntax.Rise
open DescentPH
noncomputable section
variable {d h : ℕ}

namespace Uniform

def start (h : ℕ) : Line (h+1) 1 := fun k g => seeded g (h+1) (k+1)

theorem start_control (h : ℕ) : Controlled (start h) := by
  intro _ _
  exact ⟨id,Primrec.id,fun _ _ _ _ _ _ hi _ => hi⟩

theorem start_steps (hd : 1 ≤ d) (h : ℕ) (f : ℕ → ℕ) : Steps (start h) d f := by
  refine ⟨7,?_⟩
  intro k g b hb n _ A _
  unfold start
  rw [seeded_eq,seeded_eq]
  have eq : (fun ρ => g.fast (appendTerm (A ρ) (nilCNF h (k+1)) 1)) =
      (fun ρ x => (g.fast (A ρ))^[x+1] x) := by
    funext ρ x
    exact g.succ (Profile.successor_step _ _)
  rw [eq]
  exact U.up (iterate_major hd (fun _ => g.mono _)) (by omega)

theorem seeded_cost (hd : 2 ≤ d) {f : ℕ → ℕ} (pay : Pays d f) :
    ∃ C, ∀ k (g : Seed), Z d 1 (C+f k+2*k)
      [major (fun _ : Env 0 => g.endPoint d k),(major (fun _ : Env 0 => g.run)).dual] := by
  obtain ⟨h,rfl⟩ : ∃ h, d = h+2 := ⟨d-2,by omega⟩
  obtain ⟨C,hC⟩ := tower hd pay (start h) (by omega) (start_control h)
    (start_steps (by omega) h f)
  refine ⟨C,?_⟩
  intro k g
  have hx := hC k g
  unfold climb start at hx
  rw [seeded_eq,seeded_eq] at hx
  have eq : (fun _ : Env 0 => g.fast (nilCNF (h+1) (k+1))) = (fun _ => g.run) := by
    funext ρ x
    exact g.nil _ _ _
  rw [eq] at hx
  exact hx

end Uniform

theorem uniform_seeded_seven (hd : 2 ≤ d) :
    ∃ C, ∀ k (g : Seed), Z d 1 (C+7*k)
      [major (fun _ : Env 0 => g.endPoint d k),(major (fun _ : Env 0 => g.run)).dual] := by
  obtain ⟨C,hC⟩ := Uniform.seeded_cost hd (Uniform.pays_five hd)
  refine ⟨C,?_⟩
  intro k g
  rw [show C+7*k = C+5*k+2*k by omega]
  exact hC k g

theorem uniform_seeded_unit (hd : 2 ≤ d) :
    ∃ C, ∀ k (g : Seed), Z d 1 (C*(k+1))
      [major (fun _ : Env 0 => g.endPoint d k),(major (fun _ : Env 0 => g.run)).dual] := by
  obtain ⟨C,hC⟩ := uniform_seeded_seven hd
  refine ⟨C+7,?_⟩
  intro k g
  refine Uniform.U.up (hC k g) ?_
  rw [Nat.mul_succ,Nat.add_mul]
  omega

theorem uniform_seeded_linear (hd : 2 ≤ d) :
    ∃ C t, ∀ k (g : Seed), Z d t (C*(k+1))
      [major (fun _ : Env 0 => g.endPoint d k),(major (fun _ : Env 0 => g.run)).dual] := by
  obtain ⟨C,hC⟩ := uniform_seeded_unit hd
  exact ⟨C,1,hC⟩

theorem uniform_seeded_tower (hd : 2 ≤ d) (k : ℕ) :
    ∃ l t, ∀ g : Seed, Z d t l
      [major (fun _ : Env 0 => g.endPoint d k),(major (fun _ : Env 0 => g.run)).dual] := by
  obtain ⟨C,hC⟩ := uniform_seeded_seven hd
  exact ⟨C+7*k,1,hC k⟩

end
#print axioms Uniform.seeded_cost
#print axioms uniform_seeded_seven
#print axioms uniform_seeded_unit
#print axioms uniform_seeded_linear
#print axioms uniform_seeded_tower
end GCut.Syntax.Rise
