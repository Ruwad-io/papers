import ThreeColourProofs.RamseyMixGlue
import ThreeColourProofs.PaletteIntervals

/-!
The weight of a block index is a lower bound for the points of this block. A large transversal
projects to a set of the same size, large enough for one of its weights. The application to
ordinary indices takes the identity weight. The weighted version allows stronger thresholds.
-/
namespace GPalette.Mix
open Finset Classical
noncomputable section
variable {k n m N : ℕ} {S A : Nodes} {p : ℕ → Fin k} {f : Fin k → Paint 2}
  {c : Fin 3} {g : Paint 2} {w : ℕ → ℕ}

theorem projected (hi : Set.InjOn (tag p) S) (ha : A ⊆ S.image (tag p)) :
    ∃ B ⊆ S, B.image (tag p) = A ∧ B.card = A.card := by
  let B := S.filter fun x => tag p x ∈ A
  have hb : B ⊆ S := filter_subset ..
  have he : B.image (tag p) = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (ha hx)
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩
  refine ⟨B,hb,he,?_⟩
  exact (card_image_iff.mpr (hi.mono (coe_subset.mpr hb))).symm.trans (congrArg card he)

theorem homogeneous (hn : 6 ≤ n) (hs : n+1 ≤ S.card)
    (h : Homogeneous n (paint p f g) S) :
    (∃ i, (∀ x ∈ S, p x = i) ∧ Homogeneous n (f i) S) ∨
    ((S.image (tag p)).card = S.card ∧ Homogeneous n g (S.image (tag p))) := by
  obtain ⟨c,hc⟩ := h
  rcases classify hn hs hc with ⟨i,hi⟩ | hi
  · obtain ⟨B,hb,hB⟩ := exists_subset_card_eq (show n ≤ S.card by omega)
    have he : ∀ A ⊆ S, A.card = n → (f i A).val = c.val := by
      intro A ha hA
      rw [← paint_pure (p := p) (f := f) (g := g) (A := A) (i := i)
        (fun x hx => hi x (ha hx)) (by omega),hc A ha hA]
    exact .inl ⟨i,hi,f i B,fun A ha hA => Fin.ext ((he A ha hA).trans (he B hb hB).symm)⟩
  have he := card_image_iff.mpr hi
  obtain ⟨B,hb,hB⟩ := exists_subset_card_eq (show n ≤ (S.image (tag p)).card by omega)
  have hc' : ∀ A ⊆ S.image (tag p), A.card = n → (g A).val = c.val := by
    intro A ha hA
    obtain ⟨U,hu,rfl,hu'⟩ := projected hi ha
    rw [← paint_flat (f := f) (g := g) (hi.mono (coe_subset.mpr hu)),hc U hu (hu'.trans hA)]
  exact .inr ⟨he,g B,fun A ha hA => Fin.ext ((hc' A ha hA).trans (hc' B hb hB).symm)⟩

def Outer (w : ℕ → ℕ) (k m n : ℕ) (g : Paint 2) : Prop :=
  ∀ T ⊆ range k, m ≤ T.card → (∃ i ∈ T, w i ≤ T.card) → ¬Homogeneous n g T

theorem outer_of_failure (h : ¬PH 2 m n k) : ∃ g, Outer id k m n g := by
  unfold PH at h
  push Not at h
  exact h

theorem transfer (hn : 6 ≤ n) (hm : n+1 ≤ m) (hk : 0 < k)
    (D : Fin k → Nodes) (hc : ∀ x < N, ∃ i, x ∈ D i)
    (hb : ∀ i, ∃ f, Bad m n (D i) f) (hw : ∀ i, ∀ x ∈ D i, w i.val ≤ x)
    (hg : Outer w k m n g) : ¬PH 3 m n N := by
  choose f hf using hb
  let p : ℕ → Fin k := fun x => if h : x < N then (hc x h).choose else ⟨0,hk⟩
  have hp : ∀ x < N, x ∈ D (p x) := by
    intro x hx
    dsimp [p]
    rw [dite_eq_left hx]
    exact (hc x hx).choose_spec
  intro h
  obtain ⟨S,hs,hcS,hl,hh⟩ := h (paint p f g)
  rcases homogeneous hn (hm.trans hcS) hh with ⟨i,hi,hfi⟩ | ⟨he,ha⟩
  · apply hf i S _ hcS hl hfi
    intro x hx
    rw [← hi x hx]
    exact hp _ (mem_range.mp (hs hx))
  apply hg _ _ (hcS.trans_eq he.symm) _ ha
  · intro j hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (p x).isLt
  obtain ⟨x,hx,hxc⟩ := hl
  exact ⟨tag p x,mem_image.mpr ⟨x,hx,rfl⟩,
    ((hw _ _ (hp _ (mem_range.mp (hs hx)))).trans hxc).trans_eq he.symm⟩

end
end GPalette.Mix
#print axioms GPalette.Mix.homogeneous
#print axioms GPalette.Mix.transfer
