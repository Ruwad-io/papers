import ThreeColourProofs.RamseyMixSplit

/-!
If a set contains one point of the prefix and d points of the tail, two d-subsets contradict
each other by construction. With d points of the prefix and one point of the tail, parity
suffices. The projection of a homogeneous set to the tail loses only its last point.
-/
namespace GPalette.Mix
open Finset
noncomputable section
variable {d b x y : ℕ} {S A : Nodes} {g : Paint 2} {c : Fin 2}

def trim (A : Nodes) : Nodes :=
  if h : A.Nonempty then A.erase (A.max' h) else ∅

def liftBit (b : ℕ) (g : Paint 2) (A : Nodes) : Fin 2 :=
  if (low b A).card = 0 then ⟨1-(g (trim A)).val,by have := (g (trim A)).isLt; omega⟩
  else if (low b A).card = 1 then g (high b A) else splitBit b A

theorem on_high (h : ∀ x ∈ A, b ≤ x) :
    (liftBit b g A).val = 1-(g (trim A)).val := by
  have he : low b A = ∅ := by
    ext x
    simp [low]
    exact h x
  rw [liftBit,he,card_empty,ite_eq_left rfl]

theorem on_one (hx : x < b) (h : ∀ y ∈ A, b ≤ y) :
    liftBit b g (insert x A) = g A := by
  have he : low b (insert x A) = {x} := by
    ext y
    simp [low]
    constructor
    · rintro ⟨rfl | hy,hy'⟩
      · rfl
      · have := h y hy; omega
    · rintro rfl
      exact ⟨.inl rfl,hx⟩
  have hh : high b (insert x A) = A := by
    ext y
    simp [high]
    constructor
    · rintro ⟨rfl | hy,hy'⟩
      · omega
      · exact hy
    · intro hy
      exact ⟨.inr hy,h _ hy⟩
  simp [liftBit,he,hh]

theorem on_many (h : 2 ≤ (low b A).card) :
    (liftBit b g A).val = (low b A).card%2 := by
  rw [liftBit,ite_eq_right (by omega),ite_eq_right (by omega)]
  rfl

theorem no_many_late (hd : 1 ≤ d) (h : Mono d (liftBit b g) S c)
    (hx : 0 < (low b S).card) (ht : d ≤ (high b S).card) : False := by
  obtain ⟨x,hx⟩ := card_pos.mp hx
  obtain ⟨hxS,hxb⟩ := mem_filter.mp hx
  obtain ⟨U,hu,hU⟩ := exists_subset_card_eq ht
  have hlu : ∀ y ∈ U, b ≤ y := fun _ hy => le_of_not_gt (mem_filter.mp (hu hy)).2
  have hus : U ⊆ S := hu.trans (filter_subset ..)
  have hn : U.Nonempty := card_pos.mp (by omega)
  have htrim : trim U ⊆ U := by rw [trim,dite_eq_left hn]; exact erase_subset ..
  have hxc : (insert x (trim U)).card = d := by
    have hh : x ∉ trim U := fun h => not_lt_of_ge (hlu _ (htrim h)) hxb
    rw [card_insert_of_notMem hh,trim,dite_eq_left hn,card_erase_of_mem (U.max'_mem hn)]
    omega
  have h1 := on_high (g := g) hlu
  rw [h _ hus hU] at h1
  have h2 := on_one (g := g) (A := trim U) hxb (fun _ hy => hlu _ (htrim hy))
  rw [h _ (insert_subset hxS (htrim.trans hus)) hxc] at h2
  rw [h2] at h1
  omega

theorem no_many_early (hd : 3 ≤ d) (h : Mono d (liftBit b g) S c)
    (hx : d ≤ (low b S).card) (ht : 0 < (high b S).card) : False := by
  obtain ⟨y,hy⟩ := card_pos.mp ht
  obtain ⟨hyS,hyb⟩ := mem_filter.mp hy
  obtain ⟨U,hu,hU⟩ := exists_subset_card_eq hx
  have hlu : ∀ x ∈ U, x < b := fun _ hz => (mem_filter.mp (hu hz)).2
  have hus : U ⊆ S := hu.trans (filter_subset ..)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  have hl : low b U = U := filter_true_of_mem hlu
  have hv : low b (insert y (U.erase x)) = U.erase x := by
    rw [low,filter_insert,ite_eq_right hyb]
    exact filter_true_of_mem (fun z hz => hlu z (mem_erase.mp hz).2)
  have hV := card_erase_of_mem hx
  have hny : y ∉ U.erase x := fun hz => hyb (hlu y (mem_erase.mp hz).2)
  have h1 := on_many (g := g) (b := b) (A := U) (by rw [hl]; omega)
  have h2 := on_many (g := g) (b := b) (A := insert y (U.erase x)) (by rw [hv]; omega)
  rw [h _ hus hU,hl] at h1
  rw [h _ (insert_subset hyS ((erase_subset ..).trans hus))
    (by rw [card_insert_of_notMem hny]; omega),hv] at h2
  omega

theorem tail_mono (hd : 1 ≤ d) (h : Mono d (liftBit b g) S c) (hs : S.Nonempty)
    (ht : ∀ x ∈ S, b ≤ x) : Homogeneous (d-1) g (S.erase (S.max' hs)) := by
  let y := S.max' hs
  have hy : y ∈ S := S.max'_mem hs
  refine ⟨⟨1-c.val,by omega⟩,?_⟩
  intro U hu hU
  have hny : y ∉ U := fun hz => notMem_erase y _ (hu hz)
  have hs' : insert y U ⊆ S := insert_subset hy (hu.trans (erase_subset ..))
  have hn := insert_nonempty y U
  have hm : (insert y U).max' hn = y := by
    apply (max'_eq_iff ..).mpr
    exact ⟨mem_insert_self ..,fun z hz => S.le_max' z (hs' hz)⟩
  have he := on_high (g := g) (A := insert y U) (b := b) (fun _ hz => ht _ (hs' hz))
  rw [trim,dite_eq_left hn,hm,erase_insert hny] at he
  rw [h _ hs' (by rw [card_insert_of_notMem hny]; omega)] at he
  apply Fin.ext
  dsimp
  omega

end
end GPalette.Mix
#print axioms GPalette.Mix.tail_mono
