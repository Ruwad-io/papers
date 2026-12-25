import ThreeColourProofs.CutLibraryBase

/-!
Two constructions of derivations. Recalling an available law uses variables only. A law with
answers in {0,…,b} is proved by b+1 successive introductions of the same existential formula.
-/
namespace GCut.Syntax

variable {b n r t : ℕ} {Q : ℕ → ℕ → Prop} {L : List (ℕ → ℕ → Prop)}

private def want (Q : ℕ → ℕ → Prop) : Formula 1 :=
  .ex (.atom (fun ρ => Q (ρ 1) (ρ 0)))

private def negated (Q : ℕ → ℕ → Prop) : Formula 2 :=
  .all (.atom (fun ρ => ¬ Q (ρ 1) (ρ 0)))

theorem Z.identity_law (r : ℕ) (h : Q ∈ L) :
    Z r 0 4 (law Q :: L.map (fun R => (law R).dual)) := by
  apply Z.all (A := want Q) (b := 3) (Δ := [want Q,.ex (negated Q)]) (.head _) (by decide)
  · apply List.cons_subset_cons
    intro B hB
    rw [List.mem_singleton.mp hB]
    exact .tail _ (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨Q,h,rfl⟩,rfl⟩)
  let A : Formula 1 := .all (.atom (fun ρ => ¬ Q (ρ 1) (ρ 0)))
  apply Z.ex (A := negated Q) (u := .var 0) (b := 2) (Δ := [A,want Q])
    (.tail _ (.head _)) le_rfl (by decide)
  · apply List.cons_subset_cons
    simp [List.cons_subset]
  let R : Env 2 → Prop := fun ρ => ¬ Q (ρ 1) (ρ 0)
  let B : Formula 2 := .ex (.atom (fun ρ => Q (ρ 2) (ρ 0)))
  apply Z.all (A := .atom R) (b := 1) (Δ := [.atom R,B]) (.head _) (by decide)
  · apply List.cons_subset_cons
    intro D hD
    rw [List.mem_singleton.mp hD]
    exact .tail _ (.head _)
  apply Z.ex (A := .atom (fun ρ => Q (ρ 2) (ρ 0))) (u := .var 0) (b := 0)
    (Δ := [.atom (fun ρ => Q (ρ 1) (ρ 0)),.atom R]) (.tail _ (.head _)) le_rfl (by decide)
  · apply List.cons_subset_cons
    simp [List.cons_subset]
  apply Z.ax
  intro ρ
  by_cases hQ : Q (ρ 1) (ρ 0)
  · exact ⟨_,.head _,hQ⟩
  · exact ⟨_,.tail _ (.head _),hQ⟩

private theorem choices {Γ : Seqn 1} (he : want Q ∈ Γ) (hb : b ≤ t+1)
    (h : ∀ ρ : Env 1, (∃ S, Formula.atom S ∈ Γ ∧ S ρ) ∨ ∃ i < b, Q (ρ 0) i) :
    Z r t b Γ := by
  induction b generalizing Γ with
  | zero =>
    apply Z.ax
    intro ρ
    exact (h ρ).resolve_right (by simp)
  | succ b ih =>
    let S : Env 1 → Prop := fun ρ => Q (ρ 0) ((Term.numeral 1 b).eval ρ)
    apply Z.ex (A := .atom (fun ρ => Q (ρ 1) (ρ 0))) (u := .numeral 1 b) (b := b)
      (Δ := .atom S :: Γ) he (by simp; omega) (by omega) (List.Subset.refl _)
    apply ih (List.mem_cons_of_mem _ he) (by omega)
    intro ρ
    rcases h ρ with ⟨R,hR,hr⟩ | ⟨i,hi,hq⟩
    · exact .inl ⟨R,.tail _ hR,hr⟩
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hl
    · exact .inl ⟨S,.head _,by simpa [S] using hq⟩
    · exact .inr ⟨i,hl,hq⟩

theorem Z.bounded_law (r : ℕ) (h : ∀ x, ∃ y ≤ b, Q x y) : Z r b (b+2) [law Q] := by
  apply Z.all (A := want Q) (b := b+1) (Δ := [want Q]) (.head _) (by omega)
  · simp [List.cons_subset]
  apply choices (Q := Q) (.head _) le_rfl
  intro ρ
  obtain ⟨y,hy,hQ⟩ := h (ρ 0)
  exact .inr ⟨y,Nat.lt_succ_of_le hy,hQ⟩

#print axioms Z.identity_law
#print axioms Z.bounded_law

end GCut.Syntax
