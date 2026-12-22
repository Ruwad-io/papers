import ThreeColourProofs.CutRiseChoose

/-! Dummy quantifier at the innermost matrix. -/
namespace GCut.Syntax.Rise
variable {d n s : ℕ}

def pad : {s : ℕ} → Play s → Play (s+1)
  | 0, A => (fun _ : ℕ => ¬ (A : Prop))
  | _+1, A => fun i : ℕ => pad (act A i)

@[simp] theorem act_pad (A : Play (s+1)) (i : ℕ) :
    act (pad A) i = pad (act A i) := rfl

theorem pad_same (P : Env n → Play s) :
    Pr d [game (s+1) (fun ρ => pad (P ρ)),(game s P).dual] ∧
    Pr d [game s P,(game (s+1) (fun ρ => pad (P ρ))).dual] := by
  induction s generalizing n with
  | zero =>
    constructor
    · apply Pr.game_intro
      apply Pr.ax
      intro ρ
      rcases Classical.em (P (tail ρ)) with h|h
      · exact ⟨_,.head _,not_not.mpr h⟩
      · exact ⟨_,.tail _ (.head _),h⟩
    · apply swap
      apply Pr.game_choose .zero
      apply Pr.ax
      intro ρ
      rcases Classical.em (P ρ) with h|h
      · exact ⟨_,.tail _ (.head _),h⟩
      · exact ⟨_,.head _,h⟩
  | succ s ih =>
    have hh := ih (fun ρ => act (P (tail ρ)) (ρ 0))
    constructor
    · apply Pr.game_intro
      rw [List.map_cons,weaken_dual,game_weaken,List.map_nil]
      apply swap
      apply Pr.game_choose (.var 0)
      simpa only [Term.eval,act_pad] using hh.2
    · apply Pr.game_intro
      rw [List.map_cons,weaken_dual,game_weaken,List.map_nil]
      apply swap
      apply Pr.game_choose (.var 0)
      simpa only [Term.eval,act_pad] using hh.1

theorem Pr.guard_no {P Q : Env n → Play s} {R : Env n → Prop} {Γ : Seqn n}
    (hs : s ≤ d) (h : ∀ ρ, ¬ R ρ → P ρ = Q ρ)
    (p : Pr d ((game s P).dual :: Γ)) :
    Pr d ((game s Q).dual :: .atom R :: Γ) := by
  apply game_cut hs P _ _ (game_guard h) p
  · simp [List.cons_subset]
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem Pr.cases_no {P Q U : Env n → Play s} {Γ : Seqn n}
    (hs : s ≤ d) (R : Env n → Prop)
    (hl : ∀ ρ, ¬ R ρ → P ρ = U ρ) (hr : ∀ ρ, R ρ → Q ρ = U ρ)
    (pl : Pr d ((game s P).dual :: Γ)) (pr : Pr d ((game s Q).dual :: Γ)) :
    Pr d ((game s U).dual :: Γ) := by
  have hh : ∀ ρ, ¬ ¬ R ρ → Q ρ = U ρ := fun ρ h => hr ρ (not_not.mp h)
  apply Pr.cut (Nat.zero_le d) (.atom R) _ _ (pl.guard_no hs hl) (pr.guard_no hs hh)
  · simp [List.cons_subset]
  · simp [List.cons_subset,Formula.dual]

#print axioms pad_same
#print axioms Pr.cases_no
end GCut.Syntax.Rise
