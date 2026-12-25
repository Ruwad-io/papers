import ThreeColourProofs.PaletteBoolean

/-!
Test on the first q points, then transfer to all d-subsets of a prefix. The truncated set keeps
the minimum of the initial set.
-/
namespace GPalette
open Finset
variable {d n k q R : ℕ} {S A B T P D : Nodes} {f : Paint k}

def headTest (q d : ℕ) (f : Paint k) (U : Nodes) : Fin 2 :=
  if ∃ A ∈ U.powersetCard q, (∀ x ∈ A, ∀ y ∈ U \ A, x < y) ∧ test d f A = 1
  then 1 else 0

theorem head_test (h : Before A T) (hc : A.card = q) :
    headTest q d f (A ∪ T) = test d f A := by
  have he : (∃ B ∈ (A ∪ T).powersetCard q,
      (∀ x ∈ B, ∀ y ∈ (A ∪ T) \ B, x < y) ∧ test d f B = 1) ↔ test d f A = 1 := by
    constructor
    · rintro ⟨B,hb,ho,ht⟩
      obtain ⟨hb,hB⟩ := mem_powersetCard.mp hb
      have ha : A ⊆ B := by
        intro x hx
        by_contra hn
        have hn' : ¬B ⊆ A := fun h' => hn ((eq_of_subset_of_card_le h' (by omega)).symm ▸ hx)
        obtain ⟨y,hy,hya⟩ := not_subset.mp hn'
        have hyt : y ∈ T := (mem_union.mp (hb hy)).resolve_left hya
        exact lt_asymm (h x hx y hyt)
          (ho y hy x (mem_sdiff.mpr ⟨mem_union_left _ hx,hn⟩))
      rwa [eq_of_subset_of_card_le ha (by omega)]
    · intro ht
      refine ⟨A,mem_powersetCard.mpr ⟨subset_union_left,hc⟩,?_,ht⟩
      intro x hx y hy
      obtain ⟨hy,hya⟩ := mem_sdiff.mp hy
      exact h x hx y ((mem_union.mp hy).resolve_left hya)
  unfold headTest
  simp only [he]
  split <;> omega

theorem head_transfer (hd : d < q) (hq : q ≤ n)
    (hr : RamseyOn d q R f D) (hs : S ⊆ D)
    (hc : R + (n-q) ≤ S.card) (h : Homogeneous n (headTest q d f) S) :
    ∃ P ⊆ S, P.card + (n-q) = S.card ∧
      (∀ x ∈ P, ∀ y ∈ S \ P, x < y) ∧ Homogeneous d f P := by
  obtain ⟨P,T,he,ht,hp,ho⟩ := peel (S := S) (m := n-q) (by omega)
  have hps : P ⊆ S := by rw [he]; exact subset_union_left
  refine ⟨P,hps,hp,?_,boolean_transfer hd hr (hps.trans hs) (by omega) ?_⟩
  · intro x hx y hy
    obtain ⟨hy,hyp⟩ := mem_sdiff.mp hy
    rw [he] at hy
    exact ho x hx y ((mem_union.mp hy).resolve_left hyp)
  · obtain ⟨i,hi⟩ := h
    refine ⟨i,?_⟩
    intro A ha hcA
    have hao : Before A T := fun _ hx => ho _ (ha hx)
    have had : Disjoint A T := disjoint_left.mpr fun x hx hy => lt_irrefl _ (hao x hx x hy)
    have hau : A ∪ T ⊆ S := by rw [he]; exact union_subset_union ha (Subset.refl _)
    rw [← head_test hao hcA]
    apply hi _ hau
    rw [card_union_of_disjoint had,hcA,ht]
    omega

theorem head_bound {p x a : ℕ} (hn : 4 ≤ n)
    (hr : RamseyOn 3 4 R f D) (hs : S ⊆ D) (hp : p ≤ S.card)
    (hc : R+(n-4) ≤ p) (h : Homogeneous n (headTest 4 3 f) S)
    (hm : p ∈ S) (hl : ∀ i ∈ S, p ≤ i)
    (hb : ∀ U ⊆ D, p ∈ U → (∀ i ∈ U, p ≤ i) → Homogeneous 3 f U →
      U.card + a ≤ p + x + 5)
    (hx : x+n+2 ≤ a) (hrp : 0 < R) : False := by
  obtain ⟨P,hPS,hPc,hPt,hh⟩ := head_transfer (by omega) hn hr hs (by omega) h
  have hmp : p ∈ P := by
    by_contra hmp
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < P.card by omega)
    exact not_lt_of_ge (hl z (hPS hz)) (hPt z hz p (mem_sdiff.mpr ⟨hm,hmp⟩))
  have := hb P (hPS.trans hs) hmp (fun _ hz => hl _ (hPS hz)) hh
  omega

#print axioms head_test
#print axioms head_transfer
#print axioms head_bound

end GPalette
