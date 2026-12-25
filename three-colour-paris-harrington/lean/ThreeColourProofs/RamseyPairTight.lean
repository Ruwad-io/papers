import ThreeColourProofs.UniformRiseTight

/-! A true successor-base endpoint costs 2k + 5d + C.
Use a single fixed seed with a primitive recursive proof, and
compare the two hierarchies at identical ordinal indices. -/
namespace DescentPH.Seed
noncomputable section

theorem plain_fast_le (g : Seed) {h k : ℕ} (a : family h k) :
    DescentPH.fast a ≤ g.fast a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro x
    cases hs : step a x with
    | none =>
      rw [fast_zero hs,g.zero hs]
      exact (show x+1 ≤ 2*x+2 by omega).trans (g.big x)
    | some p =>
      obtain ⟨b,flag⟩ := p
      rw [fast_step hs,g.step_eq hs]
      exact (fast_strict b).monotone.iterate_le_of_le (ih b (step_lt hs)) _ _

theorem plain_le (g : Seed) {d k : ℕ} (hk : 1 ≤ k) :
    DescentPH.endPoint d k ≤ g.endPoint d k := by
  intro x
  cases d with
  | zero =>
    rw [DescentPH.endPoint,endPoint]
    exact (show x+1 ≤ 2*x+2 by omega).trans (g.big x)
  | succ h =>
    rw [← tower_endPoint h k x hk,endPoint]
    exact g.plain_fast_le _ _

end
#print axioms plain_le
end DescentPH.Seed

namespace GCut.Syntax.Rise
open DescentPH Uniform
noncomputable section

def linearSeed : Seed where
  run x := 2*x+2
  strict := fun i j h => show 2*i+2 < 2*j+2 by omega
  big _ := le_rfl

theorem linear_base :
    ∃ B, ∀ {d : ℕ}, 2 ≤ d → U d B [major (fun _ : Env 0 => linearSeed.run)] := by
  have hp : Primrec linearSeed.run := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 2)
  obtain ⟨B,hB⟩ := cheap_absolute hp
  refine ⟨B+Nat.clog 2 (0+1)+1,?_⟩
  intro d hd
  let F : Rate 0 := fun _ => linearSeed.run
  have hv := hB hd (k := 0) (atHead F)
    (fun ρ _ h => linearSeed.strict.monotone (h.2 0)) (by decide)
  apply U.all (.head _) _ hv
  simp [List.cons_subset,F]

theorem uniform_tower_tight :
    ∃ C, ∀ {d : ℕ}, 2 ≤ d → ∀ {k : ℕ}, 1 ≤ k → Z d 1 (C+5*d+2*k)
      [major (fun _ : Env 0 => endPoint d k)] := by
  obtain ⟨C,hC⟩ := uniform_seeded_tight
  obtain ⟨B,hB⟩ := linear_base
  refine ⟨C+B+7,?_⟩
  intro d hd k hk
  let F : Rate 0 := fun _ => linearSeed.run
  let G : Rate 0 := fun _ => linearSeed.endPoint d k
  let H : Rate 0 := fun _ => endPoint d k
  have hp : U d (max (C+5*d+2*k) B+1) [major G] := by
    refine U.cut hd (major_neg F) ?_ ?_ (hC hd k linearSeed) (hB hd)
    · simp [List.cons_subset,G,F]
    · simp [List.cons_subset,F]
  have hu : U d 5 [major H,(major G).dual] := by
    apply Uniform.introduce_major
    exact Uniform.apply_major (.var 0) (by simp [Term.depth]) (fun ρ =>
      linearSeed.plain_le (d := d) hk (ρ 0))
  refine U.up (U.cut hd (major_neg G) ?_ ?_ hu hp) (by omega)
  · simp [List.cons_subset,H]
  · simp [List.cons_subset]

end
#print axioms linear_base
#print axioms uniform_tower_tight
end GCut.Syntax.Rise
