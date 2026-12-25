import ThreeColourProofs.RamseyMixGroups

/-!
Transversal faces receive an arbitrary bit on the labels. From four on, the arity does not
change. Under projection, a mixed homogeneous set of at least 2d points loses at most one.
-/
namespace GPalette.Mix
open Finset
noncomputable section
variable {d : ℕ} {S A : Nodes} {p : ℕ → ℕ} {g : Paint 2} {c : Fin 2}

def supportOuter (p : ℕ → ℕ) (g : Paint 2) (A : Nodes) : Fin 2 :=
  if (A.image p).card = A.card then g (A.image p) else supportBit p A

theorem support_repeat (hd : 4 ≤ d) (hc : 2*d ≤ S.card)
    (h : Mono d (supportOuter p g) S c) (hlarge : d ≤ (S.image p).card) :
    S.card ≤ (S.image p).card+1 := by
  by_contra! hrep
  obtain ⟨x,hx,z,hz,hne,he⟩ :=
    exists_ne_map_eq_of_card_image_lt (show (S.image p).card < S.card by omega)
  have hc' := card_erase_of_mem hz
  have hc'' := card_le_card (image_mono p (erase_subset z S))
  obtain ⟨u,hu,v,hv,huv,hev⟩ :=
    exists_ne_map_eq_of_card_image_lt (show ((S.erase z).image p).card < (S.erase z).card by omega)
  have hseed : ({x,u,v} : Nodes) ⊆ S.erase z :=
    insert_subset (mem_erase.mpr ⟨hne,hx⟩) (insert_subset hu (singleton_subset_iff.mpr hv))
  have hs : ({x,u,v} : Nodes).card ≤ d-1 := by
    have := card_insert_le x ({u,v} : Nodes)
    have h' := card_insert_le u ({v} : Nodes)
    rw [card_singleton] at h'
    omega
  obtain ⟨U,hU,huU,hcard⟩ := exists_subsuperset_card_eq hseed hs (by omega)
  have hxU : x ∈ U := hU (by simp)
  have hu' : u ∈ U := hU (by simp)
  have hv' : v ∈ U := hU (by simp)
  have hUs : U ⊆ S := huU.trans (erase_subset ..)
  have hz' : z ∉ U := fun hz => notMem_erase z S (huU hz)
  have hm := card_image_le (s := U) (f := p)
  obtain ⟨l,hl,hl'⟩ := exists_mem_notMem_of_card_lt_card
    (show (U.image p).card < (S.image p).card by omega)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hl
  have hny : y ∉ U := fun h => hl' (mem_image_of_mem p h)
  have hpz : p z ∈ U.image p := mem_image.mpr ⟨_,hxU,he⟩
  have hrepU : ∀ a, ((insert a U).image p).card ≠ (insert a U).card := by
    intro a ha
    exact huv (card_image_iff.mp ha (mem_insert_of_mem hu') (mem_insert_of_mem hv') hev)
  have hc₁ := congrArg Fin.val (h _ (insert_subset hz hUs)
    (by rw [card_insert_of_notMem hz']; omega))
  have hc₂ := congrArg Fin.val (h _ (insert_subset hy hUs)
    (by rw [card_insert_of_notMem hny]; omega))
  rw [supportOuter,ite_eq_right (hrepU z)] at hc₁
  rw [supportOuter,ite_eq_right (hrepU y)] at hc₂
  simp only [supportBit,image_insert,insert_eq_of_mem hpz,card_insert_of_notMem hl'] at hc₁ hc₂
  omega

theorem support_labels (h : Mono d (supportOuter p g) S c) :
    Mono d g (S.image p) c := by
  intro B hB hb
  have hl : ∀ i ∈ B, ∃ x ∈ S, p x = i := fun _ hi => mem_image.mp (hB hi)
  choose! f hf hf' using hl
  have he : (B.image f).image p = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      rwa [hf' _ hi]
    · intro hx
      exact mem_image.mpr ⟨f x,mem_image_of_mem f hx,hf' _ hx⟩
  have hc := card_image_le (s := B.image f) (f := p)
  rw [he] at hc
  have he' := hc.antisymm card_image_le
  have hs : B.image f ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hf _ hi
  have hx := h _ hs (he'.symm.trans hb)
  rwa [supportOuter,he,ite_eq_left he'] at hx

theorem support_project (hd : 4 ≤ d) (hc : 2*d ≤ S.card)
    (h : Mono d (supportOuter p g) S c) :
    (∃ i, ∀ x ∈ S, p x = i) ∨ (S.card ≤ (S.image p).card+1 ∧ Mono d g (S.image p) c) := by
  by_cases hlarge : d ≤ (S.image p).card
  · exact .inr ⟨support_repeat hd hc h hlarge,support_labels h⟩
  refine .inl (support_pure (by omega : 2 ≤ d) hc (p := p) (c := c) ?_ (by omega))
  intro B hB hb
  have hh := card_le_card (image_mono p hB)
  have hx := h _ hB hb
  rwa [supportOuter,ite_eq_right (by omega)] at hx

end
end GPalette.Mix
#print axioms GPalette.Mix.support_project
