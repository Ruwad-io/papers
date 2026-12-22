import ThreeColourProofs.UniformRiseFinite

/-!
The heights of the last level and of the bounded choices add up. The dependence on the height h
of the tower is a constant.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section

open Profile
variable {d n h k s b N : ℕ} {f : ℕ → ℕ}

def climb (P : Profile (h+1) (k+1) s) : Seqn 0 :=
  [P.stmt (fun _ => tower (h+1) k),(P.stmt (fun _ => nilCNF _ _)).dual]

theorem finite_height {P : Profile 1 (k+1) s}
    (hd : 2 ≤ d) (hs : s+1 ≤ d) (r : Ready P d b (2*k+4)) (hp : Succ P d b (2*k+4)) :
    U d (b+2*k+2) (climb P) := by
  let A : Env 0 → family 1 (k+1) := fun _ => nilCNF _ _
  have ha : Fits A (band (tower 0 k)) := by intro ρ x _; simp [A]
  exact finite_power hd hs r hp (tower 0 k)
    (show 0+2*bottom (tower 0 k)+3 ≤ 2*k+4 by change 0+2*k+3 ≤ _; omega)
    A ha (fun _ => high_nil _) (fun _ => 1) (fun _ => le_rfl)

theorem climb_step {P : Profile (h+2) (k+1) s} {c : ℕ}
    (hd : 2 ≤ d) (hs : s+2 ≤ d) (r : Ready P d b (2*k+4)) (hp : Succ P d b (2*k+4))
    (p : U d c (climb P.jump)) : U d (max (b+13) c+2) (climb P) := by
  let B : Env 0 → family (h+1) (k+1) := fun _ => nilCNF _ _
  let E : Env 0 → family (h+1) (k+1) := fun _ => tower (h+1) k
  let A : Env 0 → family (h+2) (k+1) := fun _ => nilCNF _ _
  have ha : Fits A spare := by intro ρ x _; simp [A]
  have pb : U d (b+12) [P.jump.stmt B] := jump_zero hd (by omega) r hp (by omega)
  have pe : U d (max (b+13) c+1) [P.jump.stmt E] := by
    refine U.up (game_cut hs (fun ρ => P.jump.formula (B ρ)) ?_ ?_ pb p) (by omega)
    · exact List.cons_subset_cons _ (List.nil_subset _)
    · simp [climb,Profile.stmt,List.cons_subset,B,E]
  have hu := jump_use P (E := E) hd (by omega) r (by omega) ha (fun _ => high_nil _)
  refine U.up (game_cut hs (fun ρ => P.jump.formula (E ρ)) ?_ ?_ pe hu) (by omega)
  · exact List.cons_subset_cons _ (List.nil_subset _)
  · simp [climb,Profile.stmt,List.cons_subset,A,E,tower]

def Charges (P : Line (h+1) s) (d : ℕ) (f : ℕ → ℕ) :=
  ∃ L, ∀ k (g : Seed) b, L+f k ≤ b → Ready (P k g) d b (2*k+4)

def Steps (P : Line (h+1) s) (d : ℕ) (f : ℕ → ℕ) :=
  ∃ L, ∀ k (g : Seed) b, L+f k ≤ b → Succ (P k g) d b (2*k+4)

def Pays (d : ℕ) (f : ℕ → ℕ) :=
  ∀ {h s} (P : Line (h+1) s), Controlled P → Charges P d f

theorem pays_five (hd : 2 ≤ d) : Pays d (fun k => 5*k) := by
  intro h s P hP
  obtain ⟨L,hL⟩ := ready_uniform hd hP
  refine ⟨L+8,?_⟩
  intro k g b hb
  change L+8+5*k ≤ b at hb
  exact hL k g _ b (by omega)

theorem steps_jump {P : Line (h+2) s} (hd : 2 ≤ d) (hs : s+1 ≤ d)
    (hr : Charges P d f) : Steps (Jump P) d f := by
  obtain ⟨L,hL⟩ := hr
  refine ⟨L+25,?_⟩
  intro k g b hb
  have hh : Succ (Jump P k g) d (b-25+25) (2*k+4) :=
    jump_successor hd hs (hL k g (b-25) (by omega))
  rw [Nat.sub_add_cancel (by omega : 25 ≤ b)] at hh
  exact @hh

theorem tower (hd : 2 ≤ d) (pay : Pays d f) (P : Line (h+1) s)
    (hs : s+1+h ≤ d) (hP : Controlled P) (hp : Steps P d f) :
    ∃ C, ∀ k (g : Seed), U d (C+f k+2*k) (climb (P k g)) := by
  induction h generalizing s with
  | zero =>
    obtain ⟨L,hL⟩ := pay P hP
    obtain ⟨M,hM⟩ := hp
    refine ⟨L+M+2,?_⟩
    intro k g
    have r := hL k g (L+M+f k) (by omega)
    exact U.up (finite_height hd (by omega) r (hM k g _ (by omega))) (by omega)
  | succ h ih =>
    have hr := pay P hP
    obtain ⟨C,hC⟩ := ih (Jump P) (by omega) (control_jump hP) (steps_jump hd (by omega) hr)
    obtain ⟨L,hL⟩ := hr
    obtain ⟨M,hM⟩ := hp
    refine ⟨C+L+M+15,?_⟩
    intro k g
    have r := hL k g (L+M+f k) (by omega)
    exact U.up (climb_step hd (by omega) r (hM k g _ (by omega)) (hC k g)) (by omega)

end
#print axioms finite_height
#print axioms climb_step
#print axioms tower
end GCut.Syntax.Rise.Uniform
