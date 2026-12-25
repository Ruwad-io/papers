import ThreeColourProofs.PaletteShapes

/-!
The positions in the list of counts are the block indices. Each decrement of a positive entry
comes from the actual removal of a point of the set, without any arbitrary choice of an order on
the blocks.
-/
namespace GPalette
open Finset
variable {k n x : ℕ} {S A : Nodes} {p : ℕ → Fin k} {L V : List ℕ}

def amount (p : ℕ → Fin k) (S : Nodes) (i : Fin k) : ℕ :=
  (S.filter (fun x => p x = i)).card

def counts (p : ℕ → Fin k) (S : Nodes) : List ℕ := (List.finRange k).map (amount p S)

theorem counts_sum (p : ℕ → Fin k) (S : Nodes) : (counts p S).sum = S.card := by
  rw [counts,← List.sum_toFinset _ (List.nodup_finRange k)]
  unfold amount
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
  exact fun _ _ => List.mem_toFinset.mpr (List.mem_finRange _)

theorem counts_length (p : ℕ → Fin k) (S : Nodes) : (counts p S).length = k := by
  rw [counts,List.length_map,List.length_finRange]

theorem counts_full : S.card ∈ counts p S ↔ ∃ j, ∀ x ∈ S, p x = j := by
  rw [counts,List.mem_map]
  simp only [List.mem_finRange,true_and,amount,card_filter_eq_iff]

theorem counts_erase_other {J : List (Fin k)} (hj : p x ∉ J) :
    J.map (amount p (S.erase x)) = J.map (amount p S) := by
  apply List.map_congr_left
  intro i hi
  have hn : x ∉ S.filter (fun y => p y = i) := by
    intro hx
    exact hj ((mem_filter.mp hx).2.symm ▸ hi)
  rw [amount,filter_erase,erase_eq_of_notMem hn,amount]

theorem counts_drop (h : Drop (counts p S) V) :
    ∃ x ∈ S, counts p (S.erase x) = V := by
  obtain ⟨U,a,T,he,rfl⟩ := h.split
  obtain ⟨I,J,hij,hi,hj⟩ := List.map_eq_append_iff.mp he
  obtain ⟨i,K,rfl,hc,hk⟩ := List.map_eq_cons_iff.mp hj
  have hd := List.nodup_finRange k
  rw [hij,List.nodup_append,List.nodup_cons] at hd
  have hni : i ∉ I := fun hn => hd.2.2 i hn i (List.mem_cons_self ..) rfl
  have hnk : i ∉ K := hd.2.1.1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S.filter (fun x => p x = i)).card from
    (show 0 < a+1 by omega).trans_eq hc.symm)
  obtain ⟨hxS,hxi⟩ := mem_filter.mp hx
  have he' : amount p (S.erase x) i = a := by
    unfold amount at hc ⊢
    rw [filter_erase,card_erase_of_mem hx,hc]
    omega
  rw [← hxi] at hni hnk
  refine ⟨x,hxS,?_⟩
  rw [counts,hij,List.map_append,List.map_cons,counts_erase_other hni,
    counts_erase_other hnk,hi,he',hk]

#print axioms counts_sum
#print axioms counts_drop
#print axioms counts_full

end GPalette
