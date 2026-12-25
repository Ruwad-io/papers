import ThreeColourProofs.CutRiseMajor

/-! Composition and arbitrary finite iteration of majorants. -/
namespace GCut.Syntax.Rise
variable {d n : ℕ}

theorem need_guard {F G : Amount n} {R : Env n → Prop}
    (h : ∀ ρ, ¬ R ρ → G ρ ≤ F ρ) :
    Pr d [(need F).dual,need G,.atom R] := by
  let A : Env (n+1) → Prop := fun ρ => ¬ F (tail ρ) ≤ ρ 0
  apply Pr.all (B := .atom A) (.head _)
    (Ξ := [.atom A,(need G).weaken,(Formula.atom R).weaken])
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  rw [need_weaken,weaken_reindex,Formula.reindex]
  let S : Env (n+2) → Prop := fun ρ => G (tail (tail ρ)) ≤ ρ 0
  let B := (.atom S : Formula (n+2)).inst (.var 0)
  apply Pr.ex (B := .atom S) (.var 0) (.tail _ (.head _))
    (Δ := [B,.atom A,.atom (R ∘ tail)])
  · simp [List.cons_subset,B]
  unfold B
  rw [inst_reindex,Formula.reindex]
  apply Pr.ax
  intro ρ
  by_cases a : R (tail ρ)
  · exact ⟨_,.tail _ (.tail _ (.head _)),a⟩
  by_cases b : F (tail ρ) ≤ ρ 0
  · exact ⟨_,.head _,by simpa [S,Term.eval] using (h _ a).trans b⟩
  · exact ⟨_,.tail _ (.head _),b⟩

theorem use_result {F : Rate n} {X Y : Amount n}
    (h : ∀ ρ i, X ρ ≤ i → Y ρ ≤ F ρ i) :
    Pr d [(need X).dual,need Y,(major F).dual] := by
  let R : Env (n+1) → Prop := fun ρ => ¬ X (tail ρ) ≤ ρ 0
  apply Pr.all (B := .atom R) (.head _) (Ξ := [.atom R,(need Y).weaken,(major F).dual.weaken])
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  rw [need_weaken,weaken_dual,major_weaken]
  let T := (need (atHead (fun ρ : Env (n+1) => F (tail ρ)))).dual
  apply Pr.ex (B := T) (.var 0) (.tail _ (.tail _ (.head _)))
    (Δ := [T.inst (.var 0),need (fun ρ => Y (tail ρ)),.atom R])
  · simp [List.cons_subset]
  unfold T
  rw [inst_dual,atHead_inst]
  exact need_guard (fun ρ hn => h _ _ (not_not.mp hn))

theorem compose {F G : Rate n} (hd : 1 ≤ d) (mono : ∀ ρ, Monotone (G ρ)) :
    Pr d [major (fun ρ i => G ρ (F ρ i)),(major F).dual,(major G).dual] := by
  let R := atHead (fun ρ i => G ρ (F ρ i))
  apply Pr.all (B := need R) (.head _)
    (Ξ := [need R,(major F).dual.weaken,(major G).dual.weaken])
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  rw [weaken_dual,major_weaken,weaken_dual,major_weaken]
  have hl : Pr d [(major (fun ρ => F (tail ρ))).dual,need (atHead F)] :=
    apply_major (.var 0) (fun _ => le_rfl)
  have hr : Pr d [(need (atHead F)).dual,need R,(major (fun ρ => G (tail ρ))).dual] :=
    use_result (fun ρ _ h => mono (tail ρ) h)
  apply Pr.cut hd (need_pos (atHead F)) _ _ hl hr <;> simp [List.cons_subset]

theorem iterate_major (hd : 1 ≤ d) {F : Rate n} (mono : ∀ ρ, Monotone (F ρ)) :
    Pr d [major (fun ρ x => (F ρ)^[x+1] x),(major F).dual] := by
  apply introduce_major
  let I : Amount (n+2) := fun ρ => (F (tail (tail ρ)))^[ρ 0] (tail ρ 0)
  apply Pr.ind (.succ (.var 0)) hd (need_pos I)
    (Δ := [(need I).inst .zero])
    (Ξ := [(need I).dual,(need I).inc,(major (fun ρ => F (tail ρ))).dual.weaken])
  · simp [I,Term.eval]
    exact .inr rfl
  · simp [List.cons_subset]
  · apply List.cons_subset_cons
    apply List.cons_subset_cons
    simp
  · rw [need_inst]
    exact need_of_term (.var 0) (fun ρ => by simp [I,Term.eval])
  · rw [need_inc,weaken_dual,major_weaken]
    apply use_result
    intro ρ i hi
    simp only [I,push_zero,tail_push,Function.iterate_succ_apply']
    exact mono _ hi

#print axioms compose
#print axioms iterate_major
end GCut.Syntax.Rise
