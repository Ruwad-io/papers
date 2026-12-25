import ThreeColourProofs.PaletteCounts

/-!
The gluing preserves the two colours on pure subsets and excludes all mixed homogeneous sets of
size larger than n. The blocks may be given by an arbitrary function with k values.
-/
namespace GPalette
open Finset
variable {k n : ℕ} {S A : Nodes} {p : ℕ → Fin k} {f : Fin k → Paint 2} {c : Fin 3}

def localBit (p : ℕ → Fin k) (f : Fin k → Paint 2) (S : Nodes) : Fin 2 :=
  if h : S.Nonempty then f (p (S.min' h)) S else 0

def glue (p : ℕ → Fin k) (f : Fin k → Paint 2) (S : Nodes) : Fin 3 :=
  faceColor S.card (counts p S) (localBit p f S)

theorem glue_pure {i : Fin k} (h : ∀ x ∈ A, p x = i) (ha : A.Nonempty) :
    (glue p f A).val = (f i A).val := by
  rw [glue,faceColor,ite_eq_left (counts_full.mpr ⟨i,h⟩),
    localBit,dite_eq_left ha,h _ (A.min'_mem ha)]

theorem glued_faces (hn : 6 ≤ n) (hk : k+2 ≤ n) (hs : S.card = n+1)
    (h : Mono n (glue p f) S c) : ∃ i, ∀ x ∈ S, p x = i := by
  apply counts_full.mp
  rw [hs]
  apply faces_pure (c := c) hn ((counts_sum p S).trans hs)
    ((congrArg (· + 2) (counts_length p S)).le.trans hk)
  intro V hV
  obtain ⟨x,hx,rfl⟩ := counts_drop hV
  have hc : (S.erase x).card = n := by rw [card_erase_of_mem hx,hs]; omega
  have he := h (S.erase x) (erase_subset _ _) hc
  rw [glue,hc] at he
  exact ⟨_,he⟩

theorem glued_subset (hn : 6 ≤ n) (hk : k+2 ≤ n) (hs : n+1 ≤ S.card)
    (h : Mono n (glue p f) S c) : ∃ i, ∀ x ∈ S, p x = i := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  refine ⟨p x,?_⟩
  intro y hy
  by_cases he : y = x
  · rw [he]
  have hsub : ({y,x} : Nodes) ⊆ S := insert_subset hy (singleton_subset_iff.mpr hx)
  obtain ⟨U,hu,hU,hc⟩ := exists_subsuperset_card_eq hsub (by rw [card_pair he]; omega) hs
  have hh : Mono n (glue p f) U c := fun A ha => h A (ha.trans hU)
  obtain ⟨i,hi⟩ := glued_faces hn hk hc hh
  exact (hi y (hu (by simp))).trans (hi x (hu (by simp))).symm

theorem glue_homogeneous (hn : 6 ≤ n) (hk : k+2 ≤ n) (hs : n+1 ≤ S.card)
    (h : Homogeneous n (glue p f) S) :
    ∃ i, (∀ x ∈ S, p x = i) ∧ Homogeneous n (f i) S := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨i,hi⟩ := glued_subset hn hk hs hc
  obtain ⟨B,hb,hB⟩ := exists_subset_card_eq (show n ≤ S.card by omega)
  have he : ∀ A ⊆ S, A.card = n → (f i A).val = c.val := by
    intro A ha hA
    rw [← glue_pure (p := p) (f := f) (A := A) (i := i)
      (fun x hx => hi x (ha hx)) (card_pos.mp (by omega)),hc A ha hA]
  exact ⟨i,hi,f i B,fun A ha hA => Fin.ext ((he A ha hA).trans (he B hb hB).symm)⟩

#print axioms glue_pure
#print axioms glued_faces
#print axioms glue_homogeneous

end GPalette
