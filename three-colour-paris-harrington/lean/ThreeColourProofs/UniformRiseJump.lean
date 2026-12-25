import ThreeColourProofs.UniformRiseReady

/-!
The cost of the jump does not depend on the base or the ordinals, once the bounded choices of
the level are paid.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section
open Profile
variable {d n h k s b N : ℕ}

theorem stmt_intro {P : Profile h k s} {A : Env n → family h k} {Γ : Seqn n}
    (p : U d b (P.atIndex (fun ρ => A (tail ρ)) (fun ρ => ρ 0) :: Γ.map Formula.weaken)) :
    U d (b+1) (P.stmt A :: Γ) :=
  U.game_intro (G := fun ρ => P.formula (A ρ)) p

theorem stmt_apply (P : Profile h k s) (hd : 2 ≤ d) (A : Env n → family h k)
    {v : Amount n} (hb : 3*s+3 ≤ b) (hv : U d b [need v]) : U d (b+2) [(P.stmt A).dual,P.atIndex A v] :=
  game_apply hd _ hb hv

theorem atIndex_of_stmt {P : Profile h k s} {A B : Env n → family h k} {v : Amount n}
    (hd : 2 ≤ d) (hs : s+1 ≤ d) (hb : 3*s+3 ≤ b) (hv : U d b [need v])
    (p : U d b [P.stmt B,(P.stmt A).dual]) :
    U d (b+3) [(P.stmt A).dual,P.atIndex B v] := by
  refine U.up (game_cut hs (fun ρ => P.formula (B ρ)) ?_ ?_ p
    (stmt_apply P hd B hb hv)) (by omega) <;> simp [Profile.stmt,List.cons_subset]

variable {P : Profile (h+1) (k+1) s} {A : Env n → family (h+1) (k+1)}
    {E : Env n → family h (k+1)} {Γ : Seqn n}

theorem jump_intro (hd : 2 ≤ d) (hs : s+1 ≤ d)
    (r : Ready P d b N) (hn : n+2 ≤ N)
    (p : U d b ((P.stmt (origin E)).dual ::
      P.atIndex (fun ρ => appendTerm (origin E ρ) (E (tail ρ)) 1) query ::
      Γ.map Formula.weaken)) : U d (b+9) (P.jump.stmt E :: Γ) := by
  let X := fun ρ => P.formula (origin E ρ)
  let Y := fun ρ => act (P.formula (appendTerm (origin E ρ) (E (tail ρ)) 1)) (query ρ)
  apply stmt_intro
  have hb := r.size
  apply U.meet_no X (fun ρ => pad (Y ρ)) hd hs (by omega)
    ((r.raise (Nat.le_succ b)).pair hn)
  have hh := (pad_same (d := d) Y).2
  refine U.up (game_cut (show s ≤ d by omega) Y ?_ ?_ hh p) (by omega)
  · simp [List.cons_subset]
  · change (game (s+1) X).dual :: (game s Y).dual :: Γ.map Formula.weaken ⊆ _
    simp [List.cons_subset]
    exact List.subset_cons_of_subset _ (List.subset_cons_of_subset _
      (List.subset_cons_of_subset _ (List.Subset.refl _)))

theorem jump_use (P : Profile (h+1) (k+1) s) (hd : 2 ≤ d) (hs : s+1 ≤ d)
    (r : Ready P d b N) (hn : n+1 ≤ N) (ha : Fits A spare) (hh : ∀ ρ, high (A ρ) (E ρ)) :
    U d (b+13) [P.stmt (fun ρ => appendTerm (A ρ) (E ρ) 1),(P.stmt A).dual,(P.jump.stmt E).dual] := by
  apply stmt_intro
  rw [List.map_cons,List.map_cons,List.map_nil,weaken_dual,weaken_dual,stmt_weaken,stmt_weaken]
  let X := fun ρ => P.formula (A (tail ρ))
  let Y := fun ρ => act (P.formula (appendTerm (A (tail ρ)) (E (tail ρ)) 1)) (ρ 0)
  let F := fun ρ => P.jump.formula (E (tail ρ))
  let z : Amount (n+1) := fun ρ => Nat.pair (put (A (tail ρ))) (ρ 0)
  have hb := r.size
  have hz : U d (b+8) [need z] := U.up (r.code A hn ha) (by omega)
  have eq : (fun ρ => act (F ρ) (z ρ)) = (fun ρ => meet (X ρ) (pad (Y ρ))) := by
    funext ρ
    simp only [F,z,Profile.jump,jumpForm,act,Nat.unpair_pair,select_put (hh _)]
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

end
#print axioms jump_intro
#print axioms jump_use
end GCut.Syntax.Rise.Uniform
