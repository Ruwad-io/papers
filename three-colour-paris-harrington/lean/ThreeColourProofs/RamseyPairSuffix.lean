import ThreeColourProofs.RamseyPairCover

/-!
For a stable branch, reserve exactly one point on its right
at each reduction of the arity. Keep 0 in the branch throughout.
-/
namespace GPalette.Pair
open DescentPH GCut Finset Upper
noncomputable section
open scoped Classical

variable {q k l m n d s p x : ℕ} {S T U : Nodes} {f : Paint 2} {c : Fin 2}

def Avoid (s k d : ℕ) (f : Paint 2) (S : Nodes) : Prop :=
  ∀ Y ⊆ insert 0 S, d+k ≤ Y.card → Large Y →
    ∀ U ⊆ S, U.card = s → Before Y U → ¬Homogeneous d f Y

theorem Avoid.reduce (hb : Avoid s k (d+1) f S) (hT : T ⊆ S)
    (hs : Stable d f (insert 0 T)) : ∃ g : Paint 2, Avoid (s+1) k d g T := by
  let A := insert 0 T
  have hn : A.Nonempty := ⟨0,mem_insert_self ..⟩
  let z := A.max' hn
  refine ⟨fun V => f (insert z V),fun Y hY hy hL U hU hcard ho hh => ?_⟩
  have he : U.Nonempty := card_pos.mp (by omega)
  let x := U.min' he
  have hx : x ∈ U := U.min'_mem he
  have hxy : ∀ i ∈ Y, i < x := fun i hi => ho _ hi _ hx
  have hx' : x ∉ Y := fun hi => lt_irrefl _ (hxy _ hi)
  have hext : insert x Y ⊆ A := insert_subset (mem_insert_of_mem (hU hx)) hY
  refine hb _ (hext.trans (insert_subset_insert 0 hT)) ?_ ?_ (U.erase x) ?_ ?_ ?_ ?_
  · rw [card_insert_of_notMem hx']; omega
  · obtain ⟨i,hi,h⟩ := hL
    exact ⟨i,mem_insert_of_mem hi,h.trans (card_le_card (subset_insert ..))⟩
  · exact (erase_subset x U).trans (hU.trans hT)
  · rw [card_erase_of_mem hx,hcard,Nat.succ_sub_one]
  · intro i hi j hj
    rcases mem_insert.mp hi with rfl|hi
    · exact U.min'_lt_of_mem_erase_min' he hj
    exact ho _ hi _ (mem_of_mem_erase hj)
  obtain ⟨c,hc⟩ := hh
  refine ⟨c,fun V hV hv => ?_⟩
  have hne : V.Nonempty := card_pos.mp (by omega)
  let y := V.max' hne
  have hyy : y ∈ V := V.max'_mem hne
  have hE := (erase_subset y V).trans hV
  have hcard' : (V.erase y).card = d := by rw [card_erase_of_mem hyy,hv]; omega
  have hlt : ∀ i ∈ V.erase y, i < y :=
    fun _ hi => V.lt_max'_of_mem_erase_max' hne hi
  have e := hs _ (hE.trans hext) hcard' y (hext (hV hyy)) hlt z (max'_mem A hn)
    (fun i hi => (hlt i hi).trans_le (le_max' _ _ (hext (hV hyy))))
  have hEY : V.erase y ⊆ Y := by
    intro i hi
    rcases mem_insert.mp (hE hi) with rfl|hi'
    · have hxy' := hlt _ hi
      rcases mem_insert.mp (hV hyy) with he'|hyy'
      · exact absurd he' hxy'.ne'
      exact absurd (hxy _ hyy').le hxy'.not_ge
    exact hi'
  rw [insert_erase hyy] at e
  exact e.trans (hc _ hEY hcard')

theorem suffix (S : Nodes) (s : ℕ) :
    ∃ T U, T ∪ U = S ∧ U.card ≤ s ∧ (T.Nonempty → U.card = s) ∧ Before T U := by
  induction s generalizing S with
  | zero => exact ⟨S,∅,by simp [Before]⟩
  | succ s ih =>
    by_cases h : S.Nonempty
    · let z := S.max' h
      have hz : z ∈ S := S.max'_mem h
      obtain ⟨T,U,he,hc,hn,ho⟩ := ih (S.erase z)
      have hs : T ∪ U ⊆ S.erase z := he.subset
      have hnz : z ∉ U := fun hi => (mem_erase.mp (hs (mem_union_right T hi))).1 rfl
      refine ⟨T,insert z U,?_,?_,?_,?_⟩
      · rw [union_insert,he,insert_erase hz]
      · rw [card_insert_of_notMem hnz]; omega
      · intro hh
        rw [card_insert_of_notMem hnz,hn hh]
      · intro i hi j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact S.lt_max'_of_mem_erase_max' h (hs (mem_union_left _ hi))
        exact ho _ hi _ hj
    rw [not_nonempty_iff_eq_empty.mp h]
    exact ⟨∅,∅,by simp [Before]⟩

end
#print axioms Avoid.reduce
#print axioms suffix
end GPalette.Pair
