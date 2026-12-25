import ThreeColourProofs.PHCover

/-! Exact relative derivability of subfamilies of a single Ramsey law. -/
namespace GPalette.Stream
open GCut.Syntax DescentPH
noncomputable section

variable {A B C : Signal} {L : List Signal} {r j x y l t J : ℕ}

theorem enough (h : x < z r (j+1)) (h' : z r (j+1) ≤ y) :
    gate r A x y := by
  refine ⟨le_of_lt (h.trans_le h'),?_⟩
  intro i _ hi
  have H : i < j+1 := lt_of_not_ge (fun hh => h.not_ge ((z_mono r hh).trans hi))
  exact (z_mono r H).trans h'

theorem almost_sufficient (r : ℕ) (h : ∀ i ≥ J, i ∈ A → i ∈ pooled L) :
    Z r (z r J) (3*L.length+3) (relative (gate r A) (L.map (gate r))) := by
  rw [← List.length_map (f := gate r) (as := L)]
  apply Z.cover
  intro x
  by_cases hh : gate r A x x
  · exact .inl hh
  simp only [gate,le_refl,true_and] at hh
  push Not at hh
  obtain ⟨i,hi,hu,hl⟩ := hh
  by_cases he : i < J
  · exact .inr (.inl (enough hl (z_mono r he)))
  obtain ⟨B,hB,hb⟩ := h i (le_of_not_gt he) hi
  exact .inr (.inr ⟨_,List.mem_map.mpr ⟨B,hB,rfl⟩,
    fun _ hy => enough hl (hy.2 i hb hu)⟩)

def Supplies (r : ℕ) (L : List Signal) (A : Signal) :=
  ∃ l t, Z r t l (relative (gate r A) (L.map (gate r)))

theorem relative_iff (hr : 8 ≤ r) :
    Supplies r L A ↔ Almost A (pooled L) := by
  constructor
  · rintro ⟨_,_,p⟩
    exact almost_necessary hr p
  · rintro ⟨J,h⟩
    exact ⟨_,_,almost_sufficient r h⟩

theorem missed_price (hr : 8 ≤ r) (hj : j ∈ A) (miss : j ∉ pooled L)
    (p : Z r t l (relative (gate r A) (L.map (gate r)))) :
    priceAt r j < max (l+1) t := by
  have h := missed_transition hr hj miss (p.specialize_relative (by omega) (z r j))
  have hz := z_start r j
  have hx : z r j ≤ priceAt r j := v_ge ..
  omega

@[simp] theorem pooled_single (B : Signal) : pooled [B] = B := by
  ext j
  simp [pooled]

@[simp] theorem pooled_nil : pooled [] = ∅ := by
  ext j
  simp [pooled]

@[simp] theorem pooled_cons (B : Signal) (L : List Signal) :
    pooled (B :: L) = B ∪ pooled L := by
  ext j
  simp [pooled, or_and_right, exists_or]

theorem single_iff (hr : 8 ≤ r) : Supplies r [B] A ↔ Almost A B := by
  rw [relative_iff hr,pooled_single]

theorem empty_iff (hr : 8 ≤ r) :
    Supplies r [] A ↔ ∃ J, ∀ j ≥ J, j ∉ A := by
  rw [relative_iff hr,pooled_nil]
  simp [Almost]

theorem join_iff (hr : 8 ≤ r) :
    Supplies r L (A ∪ B) ↔ Supplies r L A ∧ Supplies r L B := by
  rw [relative_iff hr,relative_iff hr,relative_iff hr]
  constructor
  · rintro ⟨J,h⟩
    exact ⟨⟨J,fun j hj ha => h j hj (.inl ha)⟩,⟨J,fun j hj hb => h j hj (.inr hb)⟩⟩
  · rintro ⟨⟨J,h⟩,⟨K,g⟩⟩
    refine ⟨max J K,?_⟩
    rintro j hj (ha|hb)
    · exact h j (by omega) ha
    · exact g j (by omega) hb

theorem meet_iff (hr : 8 ≤ r) :
    Supplies r [A ∩ B] C ↔ Supplies r [A] C ∧ Supplies r [B] C := by
  rw [single_iff hr,single_iff hr,single_iff hr]
  constructor
  · rintro ⟨J,h⟩
    exact ⟨⟨J,fun j hj hc => (h j hj hc).1⟩,⟨J,fun j hj hc => (h j hj hc).2⟩⟩
  · rintro ⟨⟨J,h⟩,⟨K,g⟩⟩
    exact ⟨max J K,fun j hj hc => ⟨h j (by omega) hc,g j (by omega) hc⟩⟩

def evens : Signal := {j | j % 2 = 0}

theorem two_halves (hr : 8 ≤ r) :
    ¬ Supplies r [evens] evensᶜ ∧ ¬ Supplies r [evensᶜ] evens ∧
    Supplies r [evens,evensᶜ] Set.univ ∧ Supplies r [] (evens ∩ evensᶜ) := by
  rw [single_iff hr,single_iff hr,relative_iff hr,empty_iff hr]
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨J,h⟩
    have H := h (2*J+1) (by omega) (show (2*J+1) % 2 ≠ 0 by omega)
    change (2*J+1) % 2 = 0 at H
    omega
  · rintro ⟨J,h⟩
    have H := h (2*J) (by omega) (show (2*J) % 2 = 0 by omega)
    change (2*J) % 2 ≠ 0 at H
    omega
  · rw [pooled_cons,pooled_single,Set.union_compl_self]
    exact ⟨0,fun _ _ h => h⟩
  · exact ⟨0,fun _ _ h => h.2 h.1⟩

end
end GPalette.Stream
#print axioms GPalette.Stream.relative_iff
#print axioms GPalette.Stream.missed_price
#print axioms GPalette.Stream.single_iff
#print axioms GPalette.Stream.empty_iff
#print axioms GPalette.Stream.join_iff
#print axioms GPalette.Stream.meet_iff
#print axioms GPalette.Stream.two_halves
