import ThreeColourProofs.RamseyMixRec

/-!
Binary outer colouring by the parity of the number of classes. For d ≥ 2, from 2d points on, a
homogeneous set is transversal or contained in one class. The proof is by an exchange.
-/
namespace GPalette.Mix
open Finset
noncomputable section
variable {d x y z : ℕ} {S : Nodes} {p : ℕ → ℕ} {c : Fin 2}

def supportBit (p : ℕ → ℕ) (A : Nodes) : Fin 2 :=
  ⟨(A.image p).card % 2, by omega⟩

theorem support_exchange (hd : 2 ≤ d) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hne : x ≠ z) (he : p x = p z) (hdiff : p x ≠ p y)
    (hroom : d ≤ (S.filter fun a => p a ≠ p y).card)
    (h : Mono d (supportBit p) S c) : False := by
  let T := S.filter fun a => p a ≠ p y
  have hxT : x ∈ T := mem_filter.mpr ⟨hx,hdiff⟩
  have hzT : z ∈ T := mem_filter.mpr ⟨hz,he ▸ hdiff⟩
  have hc : d-1 ≤ (T.erase z).card := by
    rw [card_erase_of_mem hzT]
    exact Nat.sub_le_sub_right hroom _
  obtain ⟨U,hxU,hU,hu⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨hne,hxT⟩))
    (by rw [card_singleton]; omega) hc
  have ht : U ⊆ T := hU.trans (erase_subset ..)
  have hs : U ⊆ S := ht.trans (filter_subset ..)
  have hnz : z ∉ U := fun hz => notMem_erase z T (hU hz)
  have hpy : p y ∉ U.image p := by
    intro hym
    obtain ⟨a,ha,ha'⟩ := mem_image.mp hym
    exact (mem_filter.mp (ht ha)).2 ha'
  have hny : y ∉ U := fun h => hpy (mem_image_of_mem p h)
  have hpz : p z ∈ U.image p := mem_image.mpr ⟨_,singleton_subset_iff.mp hxU,he⟩
  have hc₁ := congrArg Fin.val (h _ (insert_subset hz hs)
    (by rw [card_insert_of_notMem hnz]; omega))
  have hc₂ := congrArg Fin.val (h _ (insert_subset hy hs)
    (by rw [card_insert_of_notMem hny]; omega))
  simp only [supportBit,image_insert,insert_eq_of_mem hpz,card_insert_of_notMem hpy] at hc₁ hc₂
  omega

theorem support_pure (hd : 2 ≤ d) (hc : 2*d ≤ S.card)
    (h : Mono d (supportBit p) S c) (hrep : (S.image p).card < S.card) :
    ∃ i, ∀ x ∈ S, p x = i := by
  obtain ⟨x,hx,z,hz,hne,he⟩ := exists_ne_map_eq_of_card_image_lt hrep
  refine ⟨p x,?_⟩
  intro y hy
  by_contra hdiff
  by_cases hroom : d ≤ (S.filter fun a => p a ≠ p y).card
  · exact support_exchange hd hx hy hz hne he (Ne.symm hdiff) hroom h
  have hs := card_filter_add_card_filter_not (s := S) (fun a => p a = p y)
  have hbig : d ≤ (S.filter fun a => p a = p y).card := by
    change ¬d ≤ (S.filter fun a => ¬ p a = p y).card at hroom
    omega
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (lt_of_lt_of_le (by omega : 1 < d) hbig)
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  have hs' : (S.filter fun a => p a = p y) ⊆ (S.filter fun a => p a ≠ p x) := by
    intro a ha
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha,ha' ▸ hdiff⟩
  exact support_exchange hd hu hx hv huv (hu'.trans hv'.symm)
    (hu' ▸ hdiff) (hbig.trans (card_le_card hs')) h

end
end GPalette.Mix
#print axioms GPalette.Mix.support_pure
