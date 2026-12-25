import ThreeColourProofs.UniformRiseGame

/-!
Once b pays for the identity game, the choices and the tests add at most three units to b.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section
variable {d n s b : ℕ}

section
variable {P Q : Env n → Play s}
    {G : Env n → Play (s+1)} {R : Env n → Prop} {Γ : Seqn n} {v : Amount n}

theorem game_apply (hd : 2 ≤ d) (G : Env n → Play (s+1)) (hb : 3*s+3 ≤ b)
    (h : U d b [need v]) :
    U d (b+2) [(game (s+1) G).dual,(game s (fun ρ => act (G ρ) (v ρ))).dual] := by
  let R : Env (n+1) → Prop := fun ρ => ¬ v (tail ρ) = ρ 0
  let X := game s (fun ρ => act (G ρ) (v ρ))
  have hr : U d (3*s+3) [(found v).dual,(game (s+1) G).dual,X.dual] := by
    apply U.all (B := .atom R) (.head _)
      (Ξ := [.atom R,(game (s+1) G).dual.weaken,X.dual.weaken])
    · apply List.cons_subset_cons
      exact List.subset_cons_of_subset _ (List.Subset.refl _)
    unfold X
    rw [weaken_dual,game_weaken,weaken_dual,game_weaken]
    have hg : U d (3*s) [game s (fun ρ => act (G (tail ρ)) (ρ 0)),
        (game s (fun ρ => act (G (tail ρ)) (v (tail ρ)))).dual,.atom R] := by
      apply game_guard
      intro ρ hρ
      rw [show v (tail ρ) = ρ 0 from not_not.mp hρ]
    have hh := U.game_choose (G := fun ρ => G (tail ρ)) (.var 0) (by simp [Term.depth]) hg
    apply U.side _ hh
    simp [List.cons_subset]
  have hp : Positive 1 (found v) := .ex (.atom _)
  refine U.up (U.cut (by omega : 1 ≤ d) hp ?_ (List.Subset.refl _)
    (exact_value (by omega) h) hr) (by omega)
  simp [List.cons_subset]

theorem U.choose_small (hd : 2 ≤ d) (hs : s ≤ d) (hb : 3*s+3 ≤ b)
    (h : U d b [need v])
    (p : U d b (game s (fun ρ => act (G ρ) (v ρ)) :: Γ)) :
    U d (b+3) ((game (s+1) G).dual :: Γ) := by
  refine U.up (game_cut hs (fun ρ => act (G ρ) (v ρ)) ?_ ?_ p
    (game_apply hd G hb h)) (by omega)
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  · simp [List.cons_subset]

theorem U.guard (hs : s ≤ d) (hb : 3*s ≤ b) (h : ∀ ρ, ¬ R ρ → Q ρ = P ρ)
    (p : U d b (game s P :: Γ)) :
    U d (b+1) (game s Q :: .atom R :: Γ) := by
  refine U.up (game_cut hs P ?_ ?_ p (game_guard h)) (by omega)
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (List.Subset.refl _))
  · simp [List.cons_subset]

theorem U.cases_on {T : Env n → Play s} (hs : s ≤ d) (hb : 3*s ≤ b) (R : Env n → Prop)
    (hl : ∀ ρ, ¬ R ρ → T ρ = P ρ) (hr : ∀ ρ, R ρ → T ρ = Q ρ)
    (pl : U d b (game s P :: Γ)) (pr : U d b (game s Q :: Γ)) :
    U d (b+2) (game s T :: Γ) := by
  have hh : ∀ ρ, ¬ ¬ R ρ → T ρ = Q ρ := fun ρ h => hr ρ (not_not.mp h)
  rw [show b+2 = max (b+1) (b+1)+1 by omega]
  apply U.cut (Nat.zero_le d) (.atom R) _ _ (U.guard hs hb hl pl) (U.guard hs hb hh pr)
  · simp [List.cons_subset]
  · simp [List.cons_subset,Formula.dual]

end

theorem pad_same (P : Env n → Play s) :
    U d (3*s+2) [game (s+1) (fun ρ => pad (P ρ)),(game s P).dual] ∧
    U d (3*s+2) [game s P,(game (s+1) (fun ρ => pad (P ρ))).dual] := by
  induction s generalizing n with
  | zero =>
    constructor
    · apply U.game_intro
      apply Z.ax
      intro ρ
      rcases Classical.em (P (tail ρ)) with h|h
      · exact ⟨_,.head _,not_not.mpr h⟩
      · exact ⟨_,.tail _ (.head _),h⟩
    · apply swap
      apply U.game_choose .zero (by simp [Term.depth])
      apply Z.ax
      intro ρ
      rcases Classical.em (P ρ) with h|h
      · exact ⟨_,.tail _ (.head _),h⟩
      · exact ⟨_,.head _,h⟩
  | succ s ih =>
    have hh := ih (fun ρ => act (P (tail ρ)) (ρ 0))
    constructor
    · apply U.game_intro
      rw [List.map_cons,weaken_dual,game_weaken,List.map_nil]
      apply swap
      apply U.game_choose (.var 0) (by simp [Term.depth])
      exact hh.2
    · apply U.game_intro
      rw [List.map_cons,weaken_dual,game_weaken,List.map_nil]
      apply swap
      apply U.game_choose (.var 0) (by simp [Term.depth])
      exact hh.1

theorem U.guard_no {P Q : Env n → Play s} {R : Env n → Prop} {Γ : Seqn n}
    (hs : s ≤ d) (hb : 3*s ≤ b) (h : ∀ ρ, ¬ R ρ → P ρ = Q ρ)
    (p : U d b ((game s P).dual :: Γ)) :
    U d (b+1) ((game s Q).dual :: .atom R :: Γ) := by
  refine U.up (game_cut hs P ?_ ?_ (game_guard h) p) (by omega)
  · simp [List.cons_subset]
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem U.cases_no {P Q T : Env n → Play s} {Γ : Seqn n}
    (hs : s ≤ d) (hb : 3*s ≤ b) (R : Env n → Prop)
    (hl : ∀ ρ, ¬ R ρ → P ρ = T ρ) (hr : ∀ ρ, R ρ → Q ρ = T ρ)
    (pl : U d b ((game s P).dual :: Γ)) (pr : U d b ((game s Q).dual :: Γ)) :
    U d (b+2) ((game s T).dual :: Γ) := by
  have hh : ∀ ρ, ¬ ¬ R ρ → Q ρ = T ρ := fun ρ h => hr ρ (not_not.mp h)
  rw [show b+2 = max (b+1) (b+1)+1 by omega]
  apply U.cut (Nat.zero_le d) (.atom R) _ _ (U.guard_no hs hb hl pl) (U.guard_no hs hb hh pr)
  · simp [List.cons_subset]
  · simp [List.cons_subset,Formula.dual]

end
#print axioms game_apply
#print axioms U.cases_on
#print axioms pad_same
#print axioms U.cases_no
end GCut.Syntax.Rise.Uniform
