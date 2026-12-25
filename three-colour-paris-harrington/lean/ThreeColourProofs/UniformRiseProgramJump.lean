import ThreeColourProofs.UniformRiseProgram

/-!
The rules of the last jump use only the costs of two variables and of the active game. The code
is supplied by the caller.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section

open Profile
variable {d n k s b N : ℕ} {P : Profile 2 (k+1) s} {A : Env n → family 2 (k+1)}
    {E : Env n → family 1 (k+1)} {Γ : Seqn n}

def root (E : Env n → family 1 (k+1)) (ρ : Env (n+1)) :=
  decode (E (tail ρ)) (Nat.unpair (ρ 0)).1

theorem program_intro (hP : Contractive P) (hd : 2 ≤ d) (hs : s+1 ≤ d)
    (hl : LocalCost d b) (hb : 3*s+6 ≤ b)
    (p : U d b ((P.stmt (root E)).dual ::
      P.atIndex (fun ρ => appendTerm (root E ρ) (E (tail ρ)) 1) query ::
      Γ.map Formula.weaken)) : U d (b+9) ((program P hP).stmt E :: Γ) := by
  let X := fun ρ => P.formula (root E ρ)
  let Y := fun ρ => act (P.formula (appendTerm (root E ρ) (E (tail ρ)) 1)) (query ρ)
  apply stmt_intro
  apply U.meet_no X (fun ρ => pad (Y ρ)) hd hs (by omega)
    (LocalCost.pair (hl.raise (Nat.le_succ b)))
  have hh := (pad_same (d := d) Y).2
  refine U.up (game_cut (show s ≤ d by omega) Y ?_ ?_ hh p) (by omega)
  · simp [List.cons_subset]
  · change (game (s+1) X).dual :: (game s Y).dual :: Γ.map Formula.weaken ⊆ _
    simp [List.cons_subset]
    exact List.subset_cons_of_subset _ (List.subset_cons_of_subset _
      (List.subset_cons_of_subset _ (List.Subset.refl _)))

theorem program_use (hP : Contractive P) (hd : 2 ≤ d) (hs : s+1 ≤ d)
    (hb : 3*s+6 ≤ b) (u : Amount n) (hu : U d b [need (fun ρ => Nat.pair (u (tail ρ)) (ρ 0))])
    (ha : ∀ ρ, decode (E ρ) (u ρ) = A ρ) :
    U d (b+13) [P.stmt (fun ρ => appendTerm (A ρ) (E ρ) 1),(P.stmt A).dual,((program P hP).stmt E).dual] := by
  apply stmt_intro
  rw [List.map_cons,List.map_cons,List.map_nil,weaken_dual,weaken_dual,stmt_weaken,stmt_weaken]
  let X := fun ρ => P.formula (A (tail ρ))
  let Y := fun ρ => act (P.formula (appendTerm (A (tail ρ)) (E (tail ρ)) 1)) (ρ 0)
  let F := fun ρ => (program P hP).formula (E (tail ρ))
  let z : Amount (n+1) := fun ρ => Nat.pair (u (tail ρ)) (ρ 0)
  have hz : U d (b+8) [need z] := U.up hu (by omega)
  have eq : (fun ρ => act (F ρ) (z ρ)) = (fun ρ => meet (X ρ) (pad (Y ρ))) := by
    funext ρ
    simp only [F,z,program,programForm,act,Nat.unpair_pair,ha _]
    rfl
  have hm : U d (b+8) [game (s+1) (fun ρ => act (F ρ) (z ρ)),(game (s+1) X).dual,
      (game s Y).dual] := by
    rw [eq]
    apply U.meet_intro X (fun ρ => pad (Y ρ)) hd hs (by omega)
    · refine U.up (U.side ?_ (game_id X)) (by omega)
      simp [List.cons_subset]
    · refine U.up (U.side ?_ (pad_same Y).1) (by omega)
      simp [List.cons_subset]
  have hp := U.choose_small (G := F) hd hs (by omega) hz hm
  change U d (b+12) [(game s Y).dual,(game (s+1) X).dual,(game (s+2) F).dual]
  apply U.side _ hp
  simp [List.cons_subset]

theorem program_zero (hP : Contractive P) (hd : 2 ≤ d) (hs : s+1 ≤ d)
    (hl : LocalCost d b) (hb : 3*s+6 ≤ b) (hp : Succ P d b N) (hn : n+4 ≤ N) :
    U d (b+12) [(program P hP).stmt (fun _ : Env n => nilCNF 1 (k+1))] := by
  apply program_intro hP hd hs (hl.raise (show b ≤ b+3 by omega)) (by omega)
  rw [List.map_nil]
  apply atIndex_of_stmt hd hs (by omega)
  · refine U.up (need_of_term (.var 0) (by simp [Term.depth]) ?_) (by omega)
    intro ρ
    exact Nat.unpair_right_le _
  · exact hp hn _ (fun ρ x hρ => decode_nil _ _ _ ((Nat.unpair_left_le _).trans (hρ.2 0)))

end
#print axioms program_intro
#print axioms program_use
#print axioms program_zero
end GCut.Syntax.Rise.Uniform
