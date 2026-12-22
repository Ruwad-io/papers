import ThreeColourProofs.CutRiseBase

/-! A bound F(ρ) is a Σ₁ assertion. A majorant F(ρ,x) is Π₂. -/
namespace GCut.Syntax.Rise
variable {d n k : ℕ}

abbrev Amount (n : ℕ) := Env n → ℕ
abbrev Rate (n : ℕ) := Env n → ℕ → ℕ

def need (F : Amount n) : Formula n := .ex (.atom (fun ρ => F (tail ρ) ≤ ρ 0))

def atHead (F : Rate n) : Amount (n+1) := fun ρ => F (tail ρ) (ρ 0)

def major (F : Rate n) : Formula n := .all (need (atHead F))

theorem need_pos (F : Amount n) : Positive 1 (need F) := .ex (.atom _)

theorem major_neg (F : Rate n) : Positive 2 (major F).dual := .ex (.ex (.atom _))

@[simp] theorem need_reindex (F : Amount n) (σ : Env k → Env n) :
    (need F).reindex σ = need (fun ρ => F (σ ρ)) := by
  simp [need,Formula.reindex,Function.comp_def]

@[simp] theorem major_reindex (F : Rate n) (σ : Env k → Env n) :
    (major F).reindex σ = major (fun ρ => F (σ ρ)) := by
  unfold major
  rw [Formula.reindex,need_reindex]
  simp [atHead]
  rfl

@[simp] theorem need_weaken (F : Amount n) :
    (need F).weaken = need (fun ρ => F (tail ρ)) := need_reindex F tail

@[simp] theorem major_weaken (F : Rate n) :
    (major F).weaken = major (fun ρ => F (tail ρ)) := major_reindex F tail

@[simp] theorem need_inst (F : Amount (n+1)) (v : Term n) :
    (need F).inst v = need (fun ρ => F (push (v.eval ρ) ρ)) := by
  rw [inst_reindex,need_reindex]

@[simp] theorem major_inst (F : Rate (n+1)) (v : Term n) :
    (major F).inst v = major (fun ρ => F (push (v.eval ρ) ρ)) := by
  rw [inst_reindex,major_reindex]

@[simp] theorem need_inc (F : Amount (n+1)) :
    (need F).inc = need (fun ρ => F (push (ρ 0+1) (tail ρ))) := by
  rw [inc_reindex,need_reindex]

@[simp] theorem major_inc (F : Rate (n+1)) :
    (major F).inc = major (fun ρ => F (push (ρ 0+1) (tail ρ))) := by
  rw [inc_reindex,major_reindex]

@[simp] theorem atHead_inst (F : Rate n) (v : Term n) :
    (need (atHead F)).inst v = need (fun ρ => F ρ (v.eval ρ)) := by
  simp [atHead]

theorem need_of_term (u : Term n) {F : Amount n} (h : ∀ ρ, F ρ ≤ u.eval ρ) :
    Pr d [need F] := by
  let R : Env (n+1) → Prop := fun ρ => F (tail ρ) ≤ ρ 0
  apply Pr.ex (B := .atom R) u (.head _) (Δ := [(.atom R : Formula (n+1)).inst u])
  · simp [List.cons_subset]
  rw [inst_reindex,Formula.reindex]
  apply Pr.ax
  intro ρ
  exact ⟨_,.head _,by simpa [R] using h ρ⟩

theorem need_smaller {F G : Amount n} (h : ∀ ρ, G ρ ≤ F ρ) :
    Pr d [(need F).dual,need G] := by
  let R : Env (n+1) → Prop := fun ρ => ¬ F (tail ρ) ≤ ρ 0
  apply Pr.all (B := .atom R) (.head _) (Ξ := [.atom R,(need G).weaken])
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  rw [need_weaken]
  let S : Env (n+2) → Prop := fun ρ => G (tail (tail ρ)) ≤ ρ 0
  let A := (.atom S : Formula (n+2)).inst (.var 0)
  apply Pr.ex (B := .atom S) (.var 0) (.tail _ (.head _)) (Δ := [A,.atom R])
  · simp [List.cons_subset,A]
  unfold A
  rw [inst_reindex,Formula.reindex]
  apply Pr.ax
  intro ρ
  by_cases hh : F (tail ρ) ≤ ρ 0
  · exact ⟨_,.head _,by simpa [S,Term.eval] using (h _).trans hh⟩
  · exact ⟨_,.tail _ (.head _),hh⟩

theorem apply_major (u : Term n) {F : Rate n} {G : Amount n}
    (h : ∀ ρ, G ρ ≤ F ρ (u.eval ρ)) : Pr d [(major F).dual,need G] := by
  let B := (need (atHead F)).dual
  apply Pr.ex (B := B) u (.head _) (Δ := [B.inst u, need G])
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  unfold B
  rw [inst_dual,atHead_inst]
  exact need_smaller h

theorem introduce_major {F G : Rate n}
    (p : Pr d [(major (fun ρ => F (tail ρ))).dual,need (atHead G)]) :
    Pr d [major G,(major F).dual] := by
  apply Pr.all (B := need (atHead G)) (.head _) _ (swap p)
  apply List.cons_subset_cons
  simp

theorem major_smaller {F G : Rate n} (h : ∀ ρ i, G ρ i ≤ F ρ i) :
    Pr d [major G,(major F).dual] :=
  introduce_major (apply_major (.var 0) (fun ρ => h (tail ρ) (ρ 0)))

theorem major_trans {F G H : Rate n} (hd : 2 ≤ d)
    (p : Pr d [major G,(major F).dual]) (q : Pr d [major H,(major G).dual]) :
    Pr d [major H,(major F).dual] := by
  apply Pr.cut hd (major_neg G) _ _ q p
  · simp [List.cons_subset]
  · simp [List.cons_subset]

#print axioms need_smaller
#print axioms apply_major
#print axioms major_trans
end GCut.Syntax.Rise
