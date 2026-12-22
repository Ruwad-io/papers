import ThreeColourProofs.UniformRiseSmall

/-!
Costs of exact search and of the identity on games.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section
variable {d n s l b c : ℕ} {P Q : Env n → Play s} {R : Env n → Prop}

private theorem begin_search (F : Amount n) :
    U d 1 [.atom (fun ρ => ¬ F ρ ≤ 0),found F] := by
  let R : Env (n+1) → Prop := fun ρ => F (tail ρ) = ρ 0
  apply U.ex (B := .atom R) .zero (by simp [Term.depth]) (.tail _ (.head _))
    (Δ := [(.atom R : Formula (n+1)).inst .zero,.atom (fun ρ => ¬ F ρ ≤ 0)])
  · simp [List.cons_subset]
  rw [inst_reindex,Formula.reindex]
  apply Z.ax
  intro ρ
  by_cases h : F ρ ≤ 0
  · exact ⟨_,.head _,by simp [R,Term.eval]; omega⟩
  · exact ⟨_,.tail _ (.head _),h⟩

private theorem next_search (F : Amount n) :
    U d 1 [.atom (fun ρ => ¬ ¬ F (tail ρ) ≤ ρ 0),
      .atom (fun ρ => ¬ F (tail ρ) ≤ ρ 0 + 1),found (fun ρ => F (tail ρ))] := by
  let R : Env (n+2) → Prop := fun ρ => F (tail (tail ρ)) = ρ 0
  let A : Env (n+1) → Prop := fun ρ => ¬ ¬ F (tail ρ) ≤ ρ 0
  let B : Env (n+1) → Prop := fun ρ => ¬ F (tail ρ) ≤ ρ 0+1
  apply U.ex (B := .atom R) (.succ (.var 0)) (by simp [Term.depth]) (.tail _ (.tail _ (.head _)))
    (Δ := [(.atom R : Formula (n+2)).inst (.succ (.var 0)),.atom A,.atom B])
  · simp [List.cons_subset,A,B]
  rw [inst_reindex,Formula.reindex]
  apply Z.ax
  intro ρ
  rcases lt_trichotomy (F (tail ρ)) (ρ 0+1) with h|h|h
  · exact ⟨A,.tail _ (.head _),not_not.mpr (by omega)⟩
  · exact ⟨_,.head _,by simpa [R,Term.eval] using h⟩
  · exact ⟨B,.tail _ (.tail _ (.head _)),h.not_ge⟩

theorem need_found (F : Amount n) : U d 3 [(need F).dual,found F] := by
  let R : Env (n+1) → Prop := fun ρ => ¬ F (tail ρ) ≤ ρ 0
  apply U.all (B := .atom R) (.head _) (Ξ := [.atom R,(found F).weaken])
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  rw [found_weaken]
  let X : Amount (n+1) := fun ρ => F (tail ρ)
  let A : Env (n+2) → Prop := fun ρ => ¬ X (tail ρ) ≤ ρ 0
  apply U.ind (.var 0) (by simp [Term.depth]) (Nat.zero_le d) (.atom A) _ _ _ (begin_search X) (next_search X)
  · rw [inst_reindex]
    simp [Formula.reindex,A,Function.comp_def,Term.eval,X,R]
  · rw [inst_reindex]
    simp only [Formula.reindex,A,Function.comp_def,Term.eval,tail_push,push_zero]
    apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  · rw [inc_reindex]
    simp [Formula.reindex,Formula.dual,A,Function.comp_def,List.cons_subset,found_weaken,X]

theorem exact_value {F : Amount n} (hd : 1 ≤ d) (h : U d b [need F]) :
    U d (max b 3+1) [found F] := by
  apply U.cut hd (need_pos F) _ (List.Subset.refl _) h (need_found F)
  simp [List.cons_subset]

theorem U.game_intro {G : Env n → Play (s+1)} {Γ : Seqn n}
    (p : U d l ((game s (fun ρ => act (G (tail ρ)) (ρ 0))).dual :: Γ.map Formula.weaken)) :
    U d (l+1) (game (s+1) G :: Γ) := by
  rw [game]
  apply U.all (.head _) _ p
  apply List.cons_subset_cons
  exact List.subset_cons_of_subset _ (List.Subset.refl _)

theorem U.game_choose {G : Env n → Play (s+1)} {Γ : Seqn n} (u : Term n) (hu : u.depth ≤ 1)
    (p : U d l (game s (fun ρ => act (G ρ) (u.eval ρ)) :: Γ)) :
    U d (l+1) ((game (s+1) G).dual :: Γ) := by
  rw [game_no]
  apply U.ex u hu (.head _) _ p
  rw [game_inst]
  simp only [push_zero,tail_push]
  apply List.cons_subset_cons
  exact List.subset_cons_of_subset _ (List.Subset.refl _)

theorem game_guard (h : ∀ ρ, ¬ R ρ → P ρ = Q ρ) :
    U d (3*s) [game s P,(game s Q).dual,.atom R] := by
  induction s generalizing n with
  | zero =>
    change U d 0 [.atom P,.atom (fun ρ => ¬ (Q ρ : Prop)),.atom R]
    apply Z.ax
    intro ρ
    by_cases hr : R ρ
    · exact ⟨_,.tail _ (.tail _ (.head _)),hr⟩
    rcases Classical.em (P ρ) with hp|hp
    · exact ⟨_,.head _,hp⟩
    · exact ⟨_,.tail _ (.head _),by rwa [← h ρ hr]⟩
  | succ s ih =>
    apply U.game_intro
    rw [List.map_cons,weaken_dual,game_weaken,List.map_cons,List.map_nil,weaken_reindex,
      Formula.reindex]
    have hi : U d (3*s) [game s (fun ρ => act (Q (tail ρ)) (ρ 0)),
        (game s (fun ρ => act (P (tail ρ)) (ρ 0))).dual,.atom (R ∘ tail)] := by
      apply ih
      intro ρ hr
      rw [h _ hr]
    have hh := U.game_choose (G := fun ρ => Q (tail ρ)) (.var 0) (by simp [Term.depth]) hi
    apply U.side _ hh
    simp [List.cons_subset]

theorem game_id (P : Env n → Play s) : U d (3*s) [game s P,(game s P).dual] := by
  induction s generalizing n with
  | zero =>
    change U d 0 [.atom P,.atom (fun ρ => ¬ (P ρ : Prop))]
    apply Z.ax
    intro ρ
    rcases Classical.em (P ρ) with h|h
    · exact ⟨_,.head _,h⟩
    · exact ⟨_,.tail _ (.head _),h⟩
  | succ s ih =>
    apply U.game_intro
    rw [List.map_cons,weaken_dual,game_weaken,List.map_nil]
    exact swap (U.game_choose (.var 0) (by simp [Term.depth]) (ih _))

theorem game_cut (hs : s ≤ d) {Γ Δ Λ : Seqn n} (P : Env n → Play s)
    (il : Δ ⊆ game s P :: Γ) (ir : Λ ⊆ (game s P).dual :: Γ)
    (pl : U d b Δ) (pr : U d c Λ) : U d (max c b+1) Γ := by
  apply U.cut hs (game_pos s P) ir _ pr pl
  rwa [Formula.dual_dual]

end
#print axioms exact_value
#print axioms game_guard
#print axioms game_id
end GCut.Syntax.Rise.Uniform
