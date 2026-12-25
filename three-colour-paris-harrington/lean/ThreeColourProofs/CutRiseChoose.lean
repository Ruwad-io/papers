import ThreeColourProofs.CutRiseGame

/-!
A bounded answer is chosen by a cut of rank one on its exact value. The matrix at the first
parameter is then transported along this equality. No computability of the terminal predicate is
assumed.
-/
namespace GCut.Syntax.Rise
variable {d n s : ℕ} {P Q : Env n → Play s}
    {G : Env n → Play (s+1)} {R : Env n → Prop} {Γ : Seqn n} {v : Amount n}

theorem game_apply (hd : 2 ≤ d) (G : Env n → Play (s+1)) (h : Small v) :
    Pr d [(game (s+1) G).dual,(game s (fun ρ => act (G ρ) (v ρ))).dual] := by
  let R : Env (n+1) → Prop := fun ρ => ¬ v (tail ρ) = ρ 0
  let X := game s (fun ρ => act (G ρ) (v ρ))
  have hr : Pr d [(found v).dual,(game (s+1) G).dual,X.dual] := by
    apply Pr.all (B := .atom R) (.head _)
      (Ξ := [.atom R,(game (s+1) G).dual.weaken,X.dual.weaken])
    · apply List.cons_subset_cons
      exact List.subset_cons_of_subset _ (List.Subset.refl _)
    unfold X
    rw [weaken_dual,game_weaken,weaken_dual,game_weaken]
    have hg : Pr d [game s (fun ρ => act (G (tail ρ)) (ρ 0)),
        (game s (fun ρ => act (G (tail ρ)) (v (tail ρ)))).dual,.atom R] := by
      apply game_guard
      intro ρ hρ
      rw [show v (tail ρ) = ρ 0 from not_not.mp hρ]
    have hh := Pr.game_choose (G := fun ρ => G (tail ρ)) (.var 0) hg
    apply Pr.side _ hh
    simp [List.cons_subset]
  have hp : Positive 1 (found v) := .ex (.atom _)
  apply Pr.cut (by omega : 1 ≤ d) hp _ (List.Subset.refl _) (h.found hd) hr
  simp [List.cons_subset]

theorem Pr.choose_small (hd : 2 ≤ d) (hs : s ≤ d) (h : Small v)
    (p : Pr d (game s (fun ρ => act (G ρ) (v ρ)) :: Γ)) :
    Pr d ((game (s+1) G).dual :: Γ) := by
  apply game_cut hs (fun ρ => act (G ρ) (v ρ)) _ _ p (game_apply hd G h)
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  · simp [List.cons_subset]

theorem Pr.guard (hs : s ≤ d) (h : ∀ ρ, ¬ R ρ → Q ρ = P ρ)
    (p : Pr d (game s P :: Γ)) :
    Pr d (game s Q :: .atom R :: Γ) := by
  apply game_cut hs P _ _ p (game_guard h)
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (List.Subset.refl _))
  · simp [List.cons_subset]

theorem Pr.cases_on {U : Env n → Play s} (hs : s ≤ d) (R : Env n → Prop)
    (hl : ∀ ρ, ¬ R ρ → U ρ = P ρ) (hr : ∀ ρ, R ρ → U ρ = Q ρ)
    (pl : Pr d (game s P :: Γ)) (pr : Pr d (game s Q :: Γ)) :
    Pr d (game s U :: Γ) := by
  have hh : ∀ ρ, ¬ ¬ R ρ → U ρ = Q ρ := fun ρ h => hr ρ (not_not.mp h)
  apply Pr.cut (Nat.zero_le d) (.atom R) _ _ (pl.guard hs hl) (pr.guard hs hh)
  · simp [List.cons_subset]
  · simp [List.cons_subset,Formula.dual]

#print axioms game_apply
#print axioms Pr.choose_small
#print axioms Pr.cases_on
end GCut.Syntax.Rise
