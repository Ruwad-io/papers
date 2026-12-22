import ThreeColourProofs.UniformRiseChoose

/-!
Heights of the introduction and of the projections of the product of games.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section
variable {d n s b : ℕ} (P Q : Env n → Play (s+1))

def PairCost (d n b : ℕ) :=
  ∀ i : ℕ, i ≤ 1 → U d b [need (fun ρ : Env (n+1) => Nat.pair i (ρ 0))]

theorem meet_left (hd : 2 ≤ d) (hs : s ≤ d) (hb : 3*s+3 ≤ b) (hp : PairCost d n b) :
    U d (b+5) [game (s+1) P,(game (s+1) (fun ρ => meet (P ρ) (Q ρ))).dual] := by
  apply U.game_intro
  rw [List.map_cons,weaken_dual,game_weaken,List.map_nil]
  apply swap
  apply U.choose_small hd hs hb (hp 0 (by decide))
  simp only [act_meet,Nat.unpair_pair,ite_true]
  exact U.up (game_id _) (by omega)

theorem meet_right (hd : 2 ≤ d) (hs : s ≤ d) (hb : 3*s+3 ≤ b) (hp : PairCost d n b) :
    U d (b+5) [game (s+1) Q,(game (s+1) (fun ρ => meet (P ρ) (Q ρ))).dual] := by
  apply U.game_intro
  rw [List.map_cons,weaken_dual,game_weaken,List.map_nil]
  apply swap
  apply U.choose_small hd hs hb (hp 1 (by decide))
  simp only [act_meet,Nat.unpair_pair,one_ne_zero,ite_false]
  exact U.up (game_id _) (by omega)

theorem meet_join (hd : 2 ≤ d) (hs : s ≤ d) (hb : 3*s+3 ≤ b) :
    U d (b+6) [game (s+1) (fun ρ => meet (P ρ) (Q ρ)),
      (game (s+1) P).dual,(game (s+1) Q).dual] := by
  apply U.game_intro
  simp only [List.map_cons,List.map_nil,weaken_dual,game_weaken]
  let u : Amount (n+1) := fun ρ => (Nat.unpair (ρ 0)).2
  have hu : U d b [need u] := U.up
    (need_of_term (.var 0) (by simp [Term.depth]) (fun ρ => Nat.unpair_right_le _)) (by omega)
  apply U.cases_no (P := fun ρ => act (Q (tail ρ)) (u ρ))
    (Q := fun ρ => act (P (tail ρ)) (u ρ)) hs (by omega) (fun ρ => (Nat.unpair (ρ 0)).1 = 0)
  · intro ρ h
    rw [act_meet,ite_eq_right h]
  · intro ρ h
    rw [act_meet,ite_eq_left h]
  · apply U.side _ (game_apply hd (fun ρ => Q (tail ρ)) hb hu)
    simp [List.cons_subset]
  · apply U.side _ (game_apply hd (fun ρ => P (tail ρ)) hb hu)
    simp [List.cons_subset]

theorem U.meet_intro {Γ : Seqn n} (hd : 2 ≤ d) (hs : s+1 ≤ d) (hb : 3*s+3 ≤ b)
    (p : U d b (game (s+1) P :: Γ)) (q : U d b (game (s+1) Q :: Γ)) :
    U d (b+8) (game (s+1) (fun ρ => meet (P ρ) (Q ρ)) :: Γ) := by
  let A := game (s+1) (fun ρ => meet (P ρ) (Q ρ))
  have hl : U d (b+6) [A,(game (s+1) P).dual,(game (s+1) Q).dual] := meet_join P Q hd (by omega) hb
  have hh : U d (b+7) ((game (s+1) Q).dual :: A :: Γ) := by
    refine U.up (game_cut hs P ?_ ?_ p hl) (by omega)
    · apply List.cons_subset_cons
      exact List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (List.Subset.refl _))
    · simp [List.cons_subset]
  refine U.up (game_cut hs Q ?_ (List.Subset.refl _) q hh) (by omega)
  apply List.cons_subset_cons
  exact List.subset_cons_of_subset _ (List.Subset.refl _)

theorem U.meet_no {Γ : Seqn n} (hd : 2 ≤ d) (hs : s+1 ≤ d) (hb : 3*s+3 ≤ b)
    (hp : PairCost d n b) (p : U d b ((game (s+1) P).dual :: (game (s+1) Q).dual :: Γ)) :
    U d (b+7) ((game (s+1) (fun ρ => meet (P ρ) (Q ρ))).dual :: Γ) := by
  let A := (game (s+1) (fun ρ => meet (P ρ) (Q ρ))).dual
  have hh : U d (b+6) ((game (s+1) Q).dual :: A :: Γ) := by
    refine U.up (game_cut hs P ?_ ?_ (meet_left P Q hd (by omega) hb hp) p) (by omega)
    · simp [List.cons_subset,A]
    · apply List.cons_subset_cons
      apply List.cons_subset_cons
      exact List.subset_cons_of_subset _ (List.Subset.refl _)
  refine U.up (game_cut hs Q ?_ (List.Subset.refl _) (meet_right P Q hd (by omega) hb hp) hh)
    (by omega)
  simp [List.cons_subset]

end
#print axioms meet_left
#print axioms meet_join
#print axioms U.meet_intro
#print axioms U.meet_no
end GCut.Syntax.Rise.Uniform
