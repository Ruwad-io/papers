import ThreeColourProofs.RamseyPairSharpWindows

/-! Colour the initial segment zero. In the tail use the binary
ordinal colouring on sorted windows of the chosen subset. -/
namespace GPalette.Pair.Sharp
open DescentPH GCut Finset
noncomputable section
open scoped Classical

variable {h k i j x y l p : ℕ}

def colour (p : ℕ) (a : ℕ → family h k) : Paint 2 := fun S =>
  if ∀ i ∈ S, p ≤ i then shade (a ∘ point S) 0 else 0

variable {S : Nodes} {a : ℕ → family h k} {N : ℕ} {c : Fin 2}

theorem shade_mono (hl : ∀ i ∈ S, p ≤ i) (hc : Mono (h+2) (colour p a) S c) :
    ∀ i, i+h+1 < S.card → shade (a ∘ point S) i = c := by
  intro i hi
  obtain ⟨U,hu,hU,hpoint⟩ := points_window (i := i) (h := h+1)
    (show i+(h+1) < S.card by omega)
  have he := hc U hu hU
  rw [colour,ite_eq_left (fun j hj => hl _ (hu hj))] at he
  refine (shade_ext ?_).trans he
  intro t ht
  simp only [Function.comp_apply,Nat.zero_add,hpoint t ht]

theorem sorted_desc (hd : ∀ i j, p ≤ i → i < j → j < N → a j < a i)
    (hs : S ⊆ range N) (hl : ∀ i ∈ S, p ≤ i) :
    ∀ i, i+1 < S.card → (a ∘ point S) (i+1) < (a ∘ point S) i :=
  fun i hi => hd _ _ (hl _ (point_mem (by omega))) (point_lt (by omega) hi)
    (mem_range.mp (hs (point_mem hi)))

theorem colour_zero (hk : 1 ≤ k)
    (hd : ∀ i j, p ≤ i → i < j → j < N → a j < a i)
    (hs : S ⊆ range N) (hc : Mono (h+2) (colour p a) S 0) : S.card ≤ p+k+2*h := by
  let T := S \ range p
  have ht : T ⊆ S := sdiff_subset
  have hl : ∀ i ∈ T, p ≤ i :=
    fun _ hi => le_of_not_gt (fun h => (mem_sdiff.mp hi).2 (mem_range.mpr h))
  have hm : Mono (h+2) (colour p a) T 0 :=
    fun U hU => hc U (hU.trans ht)
  have hh := zero_window hk _ (sorted_desc hd (ht.trans hs) hl) (shade_mono hl hm)
  have hu : S.card - (range p).card ≤ T.card := le_card_sdiff _ _
  rw [card_range] at hu
  omega

theorem colour_one (hb : ∀ y, p ≤ y → y < N → weight (a y)+p ≤ 2*x+h+4+y)
    (hd : ∀ i j, p ≤ i → i < j → j < N → a j < a i)
    (hs : S ⊆ range N) (hm : h+2 ≤ S.card) (hL : Large S)
    (hc : Mono (h+2) (colour p a) S 1) : p ≤ 2*x+2*h+4 := by
  have hl (i : ℕ) (hi : i ∈ S) : p ≤ i := by
    obtain ⟨U,hu,hU,hcU⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hi)
      (by simp : ({i} : Nodes).card ≤ h+2) hm
    have hh := hc U hU hcU
    by_contra hn
    have h : ¬∀ z ∈ U, p ≤ z := fun ht => hn (ht _ (singleton_subset_iff.mp hu))
    rw [colour,ite_eq_right h] at hh
    contradiction
  obtain ⟨i,hi,h⟩ := hL
  have he : S.Nonempty := ⟨i,hi⟩
  have hw := one_window _ hm (sorted_desc hd hs hl) (shade_mono hl hc)
  simp only [Function.comp_apply,point_min he] at hw
  have hv := hb _ (hl _ (min'_mem _ he)) (mem_range.mp (hs (min'_mem _ he)))
  have hh := min'_le S i hi
  omega

end
#print axioms colour_zero
#print axioms colour_one
end GPalette.Pair.Sharp

