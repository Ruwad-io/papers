import ThreeColourProofs.CutRisePad

/-!
The universal parameter of a product codes the index of the component and its challenge. The two
projections and the introduction preserve the rank.
-/
namespace GCut.Syntax.Rise
variable {d n s : ℕ}

def meet (A B : Play (s+1)) : Play (s+1) :=
  fun i : ℕ => if (Nat.unpair i).1 = 0 then act A (Nat.unpair i).2 else act B (Nat.unpair i).2

theorem act_meet (A B : Play (s+1)) (i : ℕ) :
    act (meet A B) i = if (Nat.unpair i).1 = 0 then act A (Nat.unpair i).2 else
      act B (Nat.unpair i).2 := rfl

variable (P Q : Env n → Play (s+1))

theorem meet_left (hd : 2 ≤ d) (hs : s ≤ d) :
    Pr d [game (s+1) P,(game (s+1) (fun ρ => meet (P ρ) (Q ρ))).dual] := by
  apply Pr.game_intro
  rw [List.map_cons,weaken_dual,game_weaken,List.map_nil]
  apply swap
  apply Pr.choose_small hd hs ((Small.const 0).pair (Small.proj 0))
  simp only [act_meet,Nat.unpair_pair,ite_true]
  exact game_id _

theorem meet_right (hd : 2 ≤ d) (hs : s ≤ d) :
    Pr d [game (s+1) Q,(game (s+1) (fun ρ => meet (P ρ) (Q ρ))).dual] := by
  apply Pr.game_intro
  rw [List.map_cons,weaken_dual,game_weaken,List.map_nil]
  apply swap
  apply Pr.choose_small hd hs ((Small.const 1).pair (Small.proj 0))
  simp only [act_meet,Nat.unpair_pair,one_ne_zero,ite_false]
  exact game_id _

theorem meet_join (hd : 2 ≤ d) (hs : s ≤ d) :
    Pr d [game (s+1) (fun ρ => meet (P ρ) (Q ρ)),
      (game (s+1) P).dual,(game (s+1) Q).dual] := by
  apply Pr.game_intro
  simp only [List.map_cons,List.map_nil,weaken_dual,game_weaken]
  let u : Amount (n+1) := fun ρ => (Nat.unpair (ρ 0)).2
  have hu : Small u := (Small.proj 0).right
  apply Pr.cases_no (P := fun ρ => act (Q (tail ρ)) (u ρ))
    (Q := fun ρ => act (P (tail ρ)) (u ρ)) hs (fun ρ => (Nat.unpair (ρ 0)).1 = 0)
  · intro ρ h
    rw [act_meet,ite_eq_right h]
  · intro ρ h
    rw [act_meet,ite_eq_left h]
  · apply Pr.side _ (game_apply hd (fun ρ => Q (tail ρ)) hu)
    simp [List.cons_subset]
  · apply Pr.side _ (game_apply hd (fun ρ => P (tail ρ)) hu)
    simp [List.cons_subset]

theorem Pr.meet_intro {Γ : Seqn n} (hd : 2 ≤ d) (hs : s+1 ≤ d)
    (p : Pr d (game (s+1) P :: Γ)) (q : Pr d (game (s+1) Q :: Γ)) :
    Pr d (game (s+1) (fun ρ => meet (P ρ) (Q ρ)) :: Γ) := by
  let A := game (s+1) (fun ρ => meet (P ρ) (Q ρ))
  have hl : Pr d [A,(game (s+1) P).dual,(game (s+1) Q).dual] := meet_join P Q hd (by omega)
  have hh : Pr d ((game (s+1) Q).dual :: A :: Γ) := by
    apply game_cut hs P _ _ p hl
    · apply List.cons_subset_cons
      exact List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (List.Subset.refl _))
    · simp [List.cons_subset]
  apply game_cut hs Q _ (List.Subset.refl _) q hh
  apply List.cons_subset_cons
  exact List.subset_cons_of_subset _ (List.Subset.refl _)

theorem Pr.meet_no {Γ : Seqn n} (hd : 2 ≤ d) (hs : s+1 ≤ d)
    (p : Pr d ((game (s+1) P).dual :: (game (s+1) Q).dual :: Γ)) :
    Pr d ((game (s+1) (fun ρ => meet (P ρ) (Q ρ))).dual :: Γ) := by
  let A := (game (s+1) (fun ρ => meet (P ρ) (Q ρ))).dual
  have hh : Pr d ((game (s+1) Q).dual :: A :: Γ) := by
    apply game_cut hs P _ _ (meet_left P Q hd (by omega)) p
    · simp [List.cons_subset,A]
    · apply List.cons_subset_cons
      apply List.cons_subset_cons
      exact List.subset_cons_of_subset _ (List.Subset.refl _)
  apply game_cut hs Q _ (List.Subset.refl _) (meet_right P Q hd (by omega)) hh
  simp [List.cons_subset,A]

#print axioms meet_left
#print axioms meet_join
#print axioms Pr.meet_intro
#print axioms Pr.meet_no
end GCut.Syntax.Rise
