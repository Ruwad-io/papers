import ThreeColourProofs.UniformRiseBase

/-!
The passage to x+1 iterations costs height seven for every monotone base.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section
variable {d n l : ℕ}

theorem need_of_term (u : Term n) (hu : u.depth ≤ 1) {F : Amount n} (h : ∀ ρ, F ρ ≤ u.eval ρ) :
    U d 1 [need F] := by
  let R : Env (n+1) → Prop := fun ρ => F (tail ρ) ≤ ρ 0
  apply U.ex (B := .atom R) u hu (.head _) (Δ := [(.atom R : Formula (n+1)).inst u])
  · simp [List.cons_subset]
  rw [inst_reindex,Formula.reindex]
  apply Z.ax
  intro ρ
  exact ⟨_,.head _,by simpa [R] using h ρ⟩

theorem need_smaller {F G : Amount n} (h : ∀ ρ, G ρ ≤ F ρ) :
    U d 2 [(need F).dual,need G] := by
  let R : Env (n+1) → Prop := fun ρ => ¬ F (tail ρ) ≤ ρ 0
  apply U.all (B := .atom R) (.head _) (Ξ := [.atom R,(need G).weaken])
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  rw [need_weaken]
  let S : Env (n+2) → Prop := fun ρ => G (tail (tail ρ)) ≤ ρ 0
  let A := (.atom S : Formula (n+2)).inst (.var 0)
  apply U.ex (B := .atom S) (.var 0) (by simp [Term.depth]) (.tail _ (.head _)) (Δ := [A,.atom R])
  · simp [List.cons_subset,A]
  unfold A
  rw [inst_reindex,Formula.reindex]
  apply Z.ax
  intro ρ
  by_cases hh : F (tail ρ) ≤ ρ 0
  · exact ⟨_,.head _,by simpa [S,Term.eval] using (h _).trans hh⟩
  · exact ⟨_,.tail _ (.head _),hh⟩

theorem apply_major (u : Term n) (hu : u.depth ≤ 1) {F : Rate n} {G : Amount n}
    (h : ∀ ρ, G ρ ≤ F ρ (u.eval ρ)) : U d 3 [(major F).dual,need G] := by
  let B := (need (atHead F)).dual
  apply U.ex (B := B) u hu (.head _) (Δ := [B.inst u, need G])
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  unfold B
  rw [inst_dual,atHead_inst]
  exact need_smaller h

theorem introduce_major {F G : Rate n}
    (p : U d l [(major (fun ρ => F (tail ρ))).dual,need (atHead G)]) :
    U d (l+2) [major G,(major F).dual] := by
  apply U.all (B := need (atHead G)) (.head _) _ (swap p)
  apply List.cons_subset_cons
  simp

theorem need_guard {F G : Amount n} {R : Env n → Prop}
    (h : ∀ ρ, ¬ R ρ → G ρ ≤ F ρ) :
    U d 2 [(need F).dual,need G,.atom R] := by
  let A : Env (n+1) → Prop := fun ρ => ¬ F (tail ρ) ≤ ρ 0
  apply U.all (B := .atom A) (.head _)
    (Ξ := [.atom A,(need G).weaken,(Formula.atom R).weaken])
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  rw [need_weaken,weaken_reindex,Formula.reindex]
  let S : Env (n+2) → Prop := fun ρ => G (tail (tail ρ)) ≤ ρ 0
  let B := (.atom S : Formula (n+2)).inst (.var 0)
  apply U.ex (B := .atom S) (.var 0) (by simp [Term.depth]) (.tail _ (.head _))
    (Δ := [B,.atom A,.atom (R ∘ tail)])
  · simp [List.cons_subset,B]
  unfold B
  rw [inst_reindex,Formula.reindex]
  apply Z.ax
  intro ρ
  by_cases a : R (tail ρ)
  · exact ⟨_,.tail _ (.tail _ (.head _)),a⟩
  by_cases b : F (tail ρ) ≤ ρ 0
  · exact ⟨_,.head _,by simpa [S,Term.eval] using (h _ a).trans b⟩
  · exact ⟨_,.tail _ (.head _),b⟩

theorem use_result {F : Rate n} {X Y : Amount n}
    (h : ∀ ρ i, X ρ ≤ i → Y ρ ≤ F ρ i) :
    U d 4 [(need X).dual,need Y,(major F).dual] := by
  let R : Env (n+1) → Prop := fun ρ => ¬ X (tail ρ) ≤ ρ 0
  apply U.all (B := .atom R) (.head _) (Ξ := [.atom R,(need Y).weaken,(major F).dual.weaken])
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  rw [need_weaken,weaken_dual,major_weaken]
  let T := (need (atHead (fun ρ : Env (n+1) => F (tail ρ)))).dual
  apply U.ex (B := T) (.var 0) (by simp [Term.depth]) (.tail _ (.tail _ (.head _)))
    (Δ := [T.inst (.var 0),need (fun ρ => Y (tail ρ)),.atom R])
  · simp [List.cons_subset]
  unfold T
  rw [inst_dual,atHead_inst]
  exact need_guard (fun ρ hn => h _ _ (not_not.mp hn))

theorem iterate_major (hd : 1 ≤ d) {F : Rate n} (mono : ∀ ρ, Monotone (F ρ)) :
    U d 7 [major (fun ρ x => (F ρ)^[x+1] x),(major F).dual] := by
  apply introduce_major
  let I : Amount (n+2) := fun ρ => (F (tail (tail ρ)))^[ρ 0] (tail ρ 0)
  apply U.ind (b := 1) (c := 4) (.succ (.var 0)) (by simp [Term.depth]) hd (need_pos I)
    (Δ := [(need I).inst .zero])
    (Ξ := [(need I).dual,(need I).inc,(major (fun ρ => F (tail ρ))).dual.weaken])
  · simp [I,Term.eval]
    exact .inr rfl
  · simp [List.cons_subset]
  · apply List.cons_subset_cons
    apply List.cons_subset_cons
    simp
  · rw [need_inst]
    exact need_of_term (.var 0) (by simp [Term.depth]) (fun ρ => by simp [I,Term.eval])
  · rw [need_inc,weaken_dual,major_weaken]
    apply use_result
    intro ρ i hi
    simp only [I,push_zero,tail_push,Function.iterate_succ_apply']
    exact mono _ hi

end
#print axioms iterate_major
#print axioms use_result
end GCut.Syntax.Rise.Uniform
