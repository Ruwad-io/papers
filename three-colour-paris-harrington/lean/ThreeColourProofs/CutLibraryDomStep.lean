import ThreeColourProofs.CutLibraryId

/-!
The induction predicate says that a candidate answers the question, or that no answer occurs yet
in the interval already examined. The step tries the previous candidate and then the newly added
value.
-/
namespace GCut.Syntax.BoundedSearch

variable {r : ℕ} {P Q : ℕ → ℕ → Prop}

def test (Q : ℕ → ℕ → Prop) (x i y : ℕ) : Prop :=
  Q x y ∨ ¬ ∃ j ≤ i, Q x j

theorem start (Q : ℕ → ℕ → Prop) (x : ℕ) : test Q x 0 0 := by
  by_cases h : Q x 0
  · exact .inl h
  · exact .inr (by simpa using h)

theorem advance (Q : ℕ → ℕ → Prop) (x i y : ℕ) :
    ¬ test Q x i y ∨ test Q x (i+1) y ∨ test Q x (i+1) (i+1) := by
  by_cases h : test Q x i y
  · rcases h with hy|hn
    · exact .inr (.inl (.inl hy))
    by_cases hz : Q x (i+1)
    · exact .inr (.inr (.inl hz))
    refine .inr (.inl (.inr ?_))
    rintro ⟨j,hj,hq⟩
    rcases hj.eq_or_lt with rfl|hl
    · exact hz hq
    · exact hn ⟨j,by omega,hq⟩
  · exact .inl h

/-- Environment of the induction, in the order i, b, x. -/
def candidate (Q : ℕ → ℕ → Prop) : Formula 3 :=
  .ex (.atom (fun ρ => test Q (ρ 3) (ρ 1) (ρ 0)))

def reached (Q : ℕ → ℕ → Prop) : Formula 2 :=
  .ex (.atom (fun ρ => test Q (ρ 2) (ρ 1) (ρ 0)))

def target (Q : ℕ → ℕ → Prop) : Formula 2 :=
  .ex (.atom (fun ρ => Q (ρ 2) (ρ 0)))

def unpaid (P : ℕ → ℕ → Prop) : Formula 2 :=
  .atom (fun ρ => ¬ P (ρ 1) (ρ 0))

theorem base (r : ℕ) (Q : ℕ → ℕ → Prop) :
    Z r 1 1 [(candidate Q).inst .zero] := by
  let R : Env 3 → Prop := fun ρ => test Q (ρ 2) 0 (ρ 0)
  apply Z.ex (A := .atom R) (u := .zero) (b := 0)
    (Δ := [.atom (fun ρ => test Q (ρ 1) 0 0)]) (.head _) (by decide) (by decide)
  · apply List.cons_subset_cons
    simp
  exact Z.ax (fun ρ => ⟨_,.head _,start Q (ρ 1)⟩)

theorem step (r : ℕ) (Q : ℕ → ℕ → Prop) :
    Z r 1 3 [(candidate Q).dual,(candidate Q).inc] := by
  let old : Env 4 → Prop := fun ρ => ¬ test Q (ρ 3) (ρ 1) (ρ 0)
  let tryAgain : Env 4 → Prop := fun ρ => test Q (ρ 3) (ρ 1+1) (ρ 0)
  let fresh : Env 4 → Prop := fun ρ => test Q (ρ 3) (ρ 1+1) (ρ 1+1)
  let R : Env 5 → Prop := fun ρ => test Q (ρ 4) (ρ 2+1) (ρ 0)
  let A : Formula 4 := .ex (.atom R)
  apply Z.all (A := .atom old) (b := 2) (Δ := [.atom old,A]) (.head _) (by decide)
  · apply List.cons_subset_cons
    intro B hB
    rw [List.mem_singleton.mp hB]
    exact .tail _ (.head _)
  apply Z.ex (A := .atom R) (u := .var 0) (b := 1) (Δ := [.atom tryAgain,.atom old,A])
    (.tail _ (.head _)) (by decide) (by decide) (List.Subset.refl _)
  apply Z.ex (A := .atom R) (u := .succ (.var 1)) (b := 0)
    (Δ := [.atom fresh,.atom tryAgain,.atom old]) (.tail _ (.tail _ (.head _)))
    (by decide) (by decide)
  · apply List.cons_subset_cons
    simp [List.cons_subset]
  apply Z.ax
  intro ρ
  rcases advance Q (ρ 3) (ρ 1) (ρ 0) with h | h | h
  · exact ⟨old,.tail _ (.tail _ (.head _)),h⟩
  · exact ⟨tryAgain,.tail _ (.head _),h⟩
  · exact ⟨fresh,.head _,h⟩

theorem find (hr : 1 ≤ r) (Q : ℕ → ℕ → Prop) : Z r 1 4 [reached Q] := by
  apply Z.ind (A := candidate Q) (u := .var 0) hr (.ex (.atom _))
    (by decide) (.head _) (by decide : 1 < 4) (by decide : 3 < 4) _ _ (base r Q) (step r Q)
  · simp [List.cons_subset]
  · simp [List.cons_subset]

theorem finish (r : ℕ) (h : ∀ x b, P x b → ∃ y ≤ b, Q x y) :
    Z r 1 2 [(reached Q).dual,unpaid P,target Q] := by
  let neg : Env 3 → Prop := fun ρ => ¬ test Q (ρ 2) (ρ 1) (ρ 0)
  let nP : Env 3 → Prop := fun ρ => ¬ P (ρ 2) (ρ 1)
  let ok : Env 3 → Prop := fun ρ => Q (ρ 2) (ρ 0)
  let R : Env 4 → Prop := fun ρ => Q (ρ 3) (ρ 0)
  apply Z.all (A := .atom neg) (b := 1)
    (Δ := [.atom neg,.atom nP,.ex (.atom R)]) (.head _) (by decide)
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  apply Z.ex (A := .atom R) (u := .var 0) (b := 0)
    (Δ := [.atom ok,.atom neg,.atom nP]) (.tail _ (.tail _ (.head _))) (by decide) (by decide)
  · apply List.cons_subset_cons
    simp [List.cons_subset]
  apply Z.ax
  intro ρ
  by_cases hP : P (ρ 2) (ρ 1)
  · by_cases hQ : Q (ρ 2) (ρ 0)
    · exact ⟨ok,.head _,hQ⟩
    · refine ⟨neg,.tail _ (.head _),?_⟩
      exact fun ha => (ha.resolve_left hQ) (h _ _ hP)
  · exact ⟨nP,.tail _ (.tail _ (.head _)),hP⟩

theorem infer (hr : 1 ≤ r) (h : ∀ x b, P x b → ∃ y ≤ b, Q x y) :
    Z r 1 5 [unpaid P,target Q] := by
  apply Z.cut (A := reached Q) hr (.ex (.atom _))
    (by decide : 4 < 5) (by decide : 2 < 5) _ (List.Subset.refl _) (find hr Q) (finish r h)
  simp [List.cons_subset]

#print axioms find
#print axioms infer

end GCut.Syntax.BoundedSearch
