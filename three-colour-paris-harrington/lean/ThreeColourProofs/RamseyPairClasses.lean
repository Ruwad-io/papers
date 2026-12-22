import ThreeColourProofs.RamseyPairSuffix

/-!
Partition the prefix according to the colour of the link to 0.
Each part forbids a monochromatic (k+1)-clique of its own colour.
-/
namespace GPalette.Pair
open DescentPH GCut Finset Upper
noncomputable section
open scoped Classical

variable {q k l m n d s p x : ℕ} {S T U : Nodes} {f : Paint 2} {c : Fin 2}

theorem ramsey_mono : Monotone (fun x => ramsey 2 x 2) := by
  intro x y h
  simp only [ramsey]
  have hi : 2*(x-1)+1 ≤ 2*(y-1)+1 := by omega
  exact Nat.mul_le_mul (Nat.succ_le_succ hi)
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hi _))

theorem ramsey_ge (x : ℕ) : x ≤ ramsey 2 x 2 := by
  simp only [ramsey]
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2)))

theorem Avoid.classes (hb : Avoid s k 2 f S) (hlo : ∀ x ∈ S, s+2+k ≤ x) :
    cells (k+k+1) S := by
  obtain ⟨T,U,he,hcard,hn,ho⟩ := suffix S s
  have ht : T ⊆ S := subset_union_left.trans he.subset
  have hu : U ⊆ S := subset_union_right.trans he.subset
  have tail : cells 1 U := cells.one (fun x hx =>
    (show U.card ≤ x by have := hlo _ (hu hx); omega).trans (ramsey_ge x))
  rw [← he]
  apply cells.join _ tail
  by_cases hT : T.Nonempty
  · have light : ∀ Y ⊆ insert 0 T, 2+k ≤ Y.card → Large Y → ¬Homogeneous 2 f Y := by
      intro Y hY hy hL
      apply hb Y (hY.trans (insert_subset_insert _ ht)) hy hL U hu (hn hT)
      intro i hi j hj
      rcases mem_insert.mp (hY hi) with rfl|hi
      · have := hlo j (hu hj)
        omega
      exact ho _ hi _ hj
    let A (j : Fin 2) := T.filter (fun x => f {0,x} = j)
    have hA (j : Fin 2) : cells k (A j) := by
      have ha : A j ⊆ T := filter_subset _ _
      apply cells_of_no_clique (m := 2+k) (f := f) (c := j)
        (fun _ hx => by have := hlo _ (ht (ha hx)); omega) (by omega)
      · exact fun Y hY => light Y (hY.trans (ha.trans (subset_insert ..)))
      intro Y hY hy h
      have hnz : 0 ∉ Y := fun hz => by have := hlo 0 (ht (ha (hY hz))); omega
      apply light _ (insert_subset_insert 0 (hY.trans ha))
      · rw [card_insert_of_notMem hnz]; omega
      · exact ⟨0,mem_insert_self ..,Nat.zero_le _⟩
      exact ⟨j,join_vertex h (fun _ hx _ => (mem_filter.mp (hY hx)).2)⟩
    have hc : A 0 ∪ A 1 = T := by
      ext x
      simp only [A,mem_union,mem_filter]
      have h : f {0,x} = 0 ∨ f {0,x} = 1 := by omega
      tauto
    rw [← hc]
    exact (hA 0).join (hA 1)
  rw [not_nonempty_iff_eq_empty.mp hT]
  exact cells.empty _

end
#print axioms Avoid.classes
end GPalette.Pair
