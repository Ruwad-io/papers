import ThreeColourProofs.CutLibrary

/-!
The budget of terms is monotone. A cut of rank two specializes a law that is already proved and
keeps all existential alternatives. The lemma holds for an arbitrary law.
-/
namespace GCut.Syntax

variable {n d t u l x : ℕ} {Γ : Seqn n} {P : ℕ → Prop} {Q : ℕ → ℕ → Prop}
    {L : List (ℕ → Prop)}

theorem Z.term_mono (p : Z d t l Γ) (h : t ≤ u) : Z d u l Γ := by
  induction p with
  | ax ha => exact .ax ha
  | rep hb hs _ ih => exact .rep hb hs ih
  | ex he ht hb hs _ ih => exact .ex he (ht.trans h) hb hs ih
  | all he hb hs _ ih => exact .all he hb hs ih
  | cut hs hp hb hc hl hr _ _ il ir => exact .cut hs hp hb hc hl hr il ir
  | ind hs hp ht he hb hc hl hr _ _ il ir =>
    exact .ind hs hp (ht.trans h) he hb hc hl hr il ir

theorem Z.give_witness (d : ℕ) (h : P x) : Z d x 1 [sentence P] := by
  let R : Env 1 → Prop := fun ρ => P (ρ 0)
  let A := (.atom R : Formula 1).inst (.numeral 0 x)
  apply Z.ex (A := .atom R) (u := .numeral 0 x) (b := 0) (Δ := [A]) (.head _)
    (by simp) (by decide)
  · simp [List.cons_subset,A]
  apply Z.ax
  intro ρ
  exact ⟨fun σ => P ((Term.numeral 0 x).eval σ),.head _,by simpa using h⟩

theorem dual_law_rank (Q : ℕ → ℕ → Prop) : Positive 2 (law Q).dual :=
  .ex (.ex (.atom _))

theorem Z.specialize (p : Z d t l (law Q :: L.map sentence)) (hd : 2 ≤ d) (x : ℕ) :
    Z d (max t x) (max l 3+1) (goals (Q x) L) := by
  apply Z.cut hd (dual_law_rank Q) (b := 3) (c := l) (by omega) (by omega)
    _ _ ((Z.use_law d x (List.mem_singleton_self Q)).term_mono (le_max_right t x))
    (p.term_mono (le_max_left t x))
  · simp [grant,goals,List.cons_subset]
  · rw [Formula.dual_dual]
    exact List.cons_subset_cons _ (List.subset_cons_of_subset _ (List.Subset.refl _))

#print axioms Z.term_mono
#print axioms Z.give_witness
#print axioms Z.specialize

end GCut.Syntax
