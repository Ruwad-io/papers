import ThreeColourProofs.RamseyPairClasses

/-! The two counters used for the unary upper bound also work
for cells controlled by a monotone function of their minimum. -/
namespace GPalette.Pair
open DescentPH GCut Finset Upper
noncomputable section
open scoped Classical

variable {q k l m n d s p x : ℕ} {S T U : Nodes} {f : Paint 2} {c : Fin 2}

theorem cells.trace (h : cells q S) : Trace right (fun x => q*ramsey 2 x 2) (start q) S := by
  obtain ⟨c,hc⟩ := h
  let seen (x : ℕ) := (S.filter (· ≤ x)).image c
  let rest (x : ℕ) := S.filter (fun i => x < i ∧ c i ∈ seen x)
  let a (x : ℕ) : Fin (q+1) := ⟨q-(seen x).card,by omega⟩
  have bound (x : ℕ) : (seen x).card ≤ q := by
    refine (card_le_card ?_).trans_eq (card_range q)
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (hc _ (mem_filter.mp hj).1).1
  have has (x : ℕ) (hx : x ∈ S) : c x ∈ seen x :=
    mem_image_of_mem _ (mem_filter.mpr ⟨hx,le_rfl⟩)
  refine ⟨fun x => toLex (a x,(rest x).card),fun x hx => ⟨?_,?_,?_⟩⟩
  · have hpos := card_pos.mpr (show (seen x).Nonempty from ⟨_,has x hx⟩)
    have := bound x
    exact Prod.Lex.toLex_lt_toLex.mpr (.inl (show q-(seen x).card < q by omega))
  · change (rest x).card ≤ q*ramsey 2 x 2
    by_contra! h
    obtain ⟨j,hj,hlt⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := rest x) (t := seen x) (f := c) (fun _ hi => (mem_filter.mp hi).2.2)
      ((Nat.mul_le_mul_right _ (bound x)).trans_lt h)
    obtain ⟨i,hi,hij⟩ := mem_image.mp hj
    have hu : (rest x).filter (fun k => c k = j) ⊆ S.filter (fun k => c k = j) := by
      intro k hk
      obtain ⟨hk,hj⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨(mem_filter.mp hk).1,hj⟩
    apply hlt.not_ge
    apply (card_le_card hu).trans
    rw [← hij]
    exact (hc i (mem_filter.mp hi).1).2.trans (ramsey_mono (mem_filter.mp hi).2)
  · intro y _ hy
    have sub : seen y ⊆ seen x := by
      apply image_subset_image
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,((mem_filter.mp hi).2.trans hy.le)⟩
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases he : seen y = seen x
    · have hss : rest x ⊂ rest y := by
        refine ⟨?_,fun h => ?_⟩
        · intro i hi
          obtain ⟨hi,hxi,hc⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨hi,hy.trans hxi,he.symm ▸ hc⟩
        · have hh : x ∈ rest y := mem_filter.mpr ⟨hx,hy,he.symm ▸ has x hx⟩
          exact lt_irrefl _ (mem_filter.mp (h hh)).2.1
      exact .inr ⟨show a x = a y by simp [a,he],card_lt_card hss⟩
    · have hi := card_lt_card (show seen y ⊂ seen x from ⟨sub,fun h => he (Subset.antisymm sub h)⟩)
      have := bound x
      exact .inl (show q-(seen x).card < q-(seen y).card by omega)

end
#print axioms cells.trace
end GPalette.Pair
