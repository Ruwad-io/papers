import ThreeColourProofs.PHGates

/-! A finite missing transition defeats an entire library. -/
namespace GCut.Syntax
variable {r l t : ℕ} {P : Rule} {L : List Rule}

theorem Z.specialize_relative (p : Z r t l (relative P L)) (hr : 2 ≤ r) (x : ℕ) :
    Z r (max t x) (max l 3+1) (grant (P x) L) := by
  apply Z.cut hr (dual_law_rank P) (b := 3) (c := l) (by omega) (by omega)
    _ _ ((Z.use_law r x (List.mem_singleton_self P)).term_mono (le_max_right t x))
    (p.term_mono (le_max_left t x))
  · simp [grant,List.cons_subset]
  · rw [Formula.dual_dual]
    exact List.cons_subset_cons _ (List.subset_cons_of_subset _ (List.Subset.refl _))

end GCut.Syntax

namespace GPalette.Stream
open GCut.Syntax DescentPH
noncomputable section

variable {A B : Signal} {L : List Signal} {r j l t : ℕ}

theorem transition_above (hr : 8 ≤ r) (j : ℕ) :
    rangeLimit r (priceAt r j) < z r (j+1) := by
  have H := grant_shortfall (n := r+2) (by omega) (z_start r j)
    le_rfl (z_step r j).1
  rwa [Nat.add_sub_cancel] at H

theorem inactive_replies (hr : 8 ≤ r) (hj : j ∉ B) :
    Replies r (priceAt r j) (gate r B) := by
  intro i hi
  have hx : z r j ≤ priceAt r j := v_ge ..
  have hz := z_start r j
  have h := inactive hj (hi.trans_lt (transition_above hr j))
  exact ⟨_,(show max i (z r j) ≤ 8*max (priceAt r j) i by omega).trans
    (endPoint_grow (r := r) (k := priceAt r j) (by omega) (by omega) _).le,h⟩

theorem missed_transition (hr : 8 ≤ r) (hj : j ∈ A) (miss : j ∉ pooled L)
    (p : Z r t l (grant (gate r A (z r j)) (L.map (gate r)))) :
    priceAt r j < max l t := by
  by_contra! hsmall
  have hx : z r j ≤ priceAt r j := v_ge ..
  have hz := z_start r j
  have hL : ∀ Q ∈ L.map (gate r), Replies r (priceAt r j) Q := by
    intro Q hQ
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hQ
    exact inactive_replies hr (fun hb => miss ⟨B,hB,hb⟩)
  obtain ⟨i,hi,h⟩ := p.free_grants (by omega) (by omega) (by omega) (by omega) hL
  exact (transition_above hr j).not_ge ((active hj h).trans hi)

theorem tail_inclusion (hr : 8 ≤ r) (p : Z r t l (relative (gate r A) (L.map (gate r))))
    (j : ℕ) (hj : max l t ≤ j) (ha : j ∈ A) : j ∈ pooled L := by
  by_contra miss
  have h := missed_transition hr ha miss (p.specialize_relative (by omega) (z r j))
  have hz := z_growth hr j
  have hx : z r j ≤ priceAt r j := v_ge ..
  omega

theorem almost_necessary (hr : 8 ≤ r)
    (p : Z r t l (relative (gate r A) (L.map (gate r)))) :
    Almost A (pooled L) :=
  ⟨max l t,tail_inclusion hr p⟩

end
end GPalette.Stream
#print axioms GPalette.Stream.missed_transition
#print axioms GPalette.Stream.tail_inclusion
