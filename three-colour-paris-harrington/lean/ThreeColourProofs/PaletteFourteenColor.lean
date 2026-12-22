import ThreeColourProofs.PaletteFourteenSplit

/-!
The first exponent of difference of two decreasing ordinals satisfies the law of the maximum.
For h=2 and k=1 the colour of each triple is exactly the comparison of its two gaps.
-/
namespace GPalette.Fourteen
open Finset DescentPH
noncomputable section

theorem delta_max {h k : ℕ} {a b c : family (h+1) k} (h1 : b < a) (h2 : c < b) :
    delta a c = max (delta a b) (delta b c) := by
  obtain ⟨hb,hba⟩ := delta_spec h1
  obtain ⟨hc,hcb⟩ := delta_spec h2
  obtain ⟨he,hca⟩ := delta_spec (h2.trans h1)
  let d := max (delta a b) (delta b c)
  have hd : coeff c d < coeff a d := by
    rcases lt_trichotomy (delta a b) (delta b c) with h | h | h
    · rw [show d = delta b c from max_eq_right h.le,← hb _ h]
      exact hcb
    · rw [show d = delta a b from max_eq_left h.ge]
      rw [← h] at hcb
      exact hcb.trans hba
    · rw [show d = delta a b from max_eq_left h.le,hc _ h]
      exact hba
  rcases lt_trichotomy (delta a c) d with h | h | h
  · exact False.elim (hd.ne (he _ h))
  · exact h
  · have h1' := (le_max_left _ _).trans_lt h
    have h2' := (le_max_right _ _).trans_lt h
    exact False.elim (hca.ne ((hc _ h2').trans (hb _ h1')))

def gap (z : ℕ → family 2 1) (a b : ℕ) := delta (z a) (z b)

def shade (x y : family 1 1) : Fin 4 := if x < y then 1 else if x = y then 2 else 0

def triples (z : ℕ → family 2 1) : Paint 4 :=
  ordinalPaint (h := 2) (k := 1) (by omega) (by omega) z

theorem color_pair (u : ℕ → family 2 1) :
    color u 0 = (shade (diffs u 0) (diffs u 1)).val := by
  have hf : falling (diffs u) 0 ↔ diffs u 1 < diffs u 0 := by simp [falling]
  have hb := color_lt (h := 1) (k := 1) (by omega) (by omega) (diffs u) 0
  rw [color,shade]
  rcases lt_trichotomy (diffs u 0) (diffs u 1) with h | h | h
  · simp [h]
  · simp [h]
  · simp [h.not_gt,h.ne',hf.mpr h]
    omega

theorem triple_points {a b c : ℕ} (h1 : a < b) (h2 : b < c) :
    point {a,b,c} 0 = a ∧ point {a,b,c} 1 = b ∧ point {a,b,c} 2 = c := by
  let T : Nodes := {a,b,c}
  have hc : T.card = 3 := by
    unfold T
    rw [card_insert_of_notMem (by simp [h1.ne,(h1.trans h2).ne]),card_pair h2.ne]
  let g : Fin 3 → ℕ := fun i => if i.val = 0 then a else if i.val = 1 then b else c
  have hm : StrictMono g := by
    intro x y hxy
    have := Fin.lt_def.mp hxy
    dsimp [g]
    split <;> split <;> (try split) <;> (try split) <;> omega
  have hg : g = ⇑(T.orderEmbOfFin hc) := by
    apply orderEmbOfFin_unique hc _ hm
    intro i
    dsimp [g,T]
    split <;> (try split) <;> simp
  have hh (i : ℕ) (hi : i < 3) : point T i = g ⟨i,hi⟩ := by
    rw [point,dite_eq_left (by omega),hg,orderEmbOfFin_eq_orderEmbOfFin_iff]
  exact ⟨hh 0 (by omega),hh 1 (by omega),hh 2 (by omega)⟩

theorem triples_eq (z : ℕ → family 2 1) {a b c : ℕ} (h1 : a < b) (h2 : b < c) :
    triples z {a,b,c} = shade (gap z a b) (gap z b c) := by
  apply Fin.ext
  change color (z ∘ point {a,b,c}) 0 = _
  obtain ⟨h0,h1',h2'⟩ := triple_points h1 h2
  rw [color_pair]
  simp only [diffs,Function.comp_apply,h0,h1',h2',gap]

end

#print axioms delta_max
#print axioms color_pair
#print axioms triples_eq

end GPalette.Fourteen
