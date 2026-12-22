import ThreeColourProofs.PHCeiling

/-! Child bounds may be huge at universal branches. The ordinal comparison is
made after increasing the input, so it remains valid at these branches. -/
namespace GCut
open DescentPH
noncomputable section

variable {h k m t j : ℕ} {a b g : family (h+1) k}

def fuel (g a : family (h+1) k) := fast (plus (natural g a) 1)
def credit (g a : family (h+1) k) (m : ℕ) := fast (plus (natural g a) 2) (8*m)

theorem credit_ge (g a : family (h+1) k) (m : ℕ) : m ≤ credit g a m :=
  (show m ≤ 8*m by omega).trans (fast_grow _ _).le

theorem fuel_to_credit (g a : family (h+1) k) {j : ℕ} (hj : j ≤ 8*m+1) :
    (fuel g a)^[j] (8*m) ≤ credit g a m := by
  unfold credit
  rw [plus_step _ 1]
  exact fast_count _ _ hj

theorem fuel_g (a : family (h+1) k) (hg : norm g ≤ m) :
    fast g (8*m) ≤ fuel g a (8*m) := by
  have P := (natural_ge_left g a).trans (drop_last _ (nilCNF h k)).le
  exact (reach_small P (by omega : norm g ≤ 8*m)).bound

theorem fuel_two (g a : family (h+1) k) {x : ℕ} (hx : 1 ≤ x) :
    2*x ≤ fuel g a x := by
  have P := plus_mono (nil_le (natural g a)) 1
  have Q := norm_plus (nilCNF (h+1) k) 1
  rw [norm_nil] at Q
  have L := (reach_small P (Q.trans hx)).bound
  unfold plus at L
  rw [finite_fast,ff_one] at L
  exact (show 2*x ≤ x+(x+1) by omega).trans L

theorem cover_child (hm : 4 ≤ m) (hg : norm g ≤ m) (hb : b < a)
    (nb : norm b ≤ 2*m+t) (ht : t ≤ (fuel g a)^[j] (8*m)) :
    credit g b (2*m+t) ≤ (fuel g a)^[j+5] (8*m) := by
  let f := fuel g a
  let v := f^[j] (8*m)
  have hv : 8*m ≤ v := fast_count _ _ (show 0 ≤ j from Nat.zero_le _)
  have ht' : t ≤ v := ht
  have X : 8*(2*m+t) ≤ f (f (f (f v))) := by
    have d : ∀ x, 1 ≤ x → 2*x ≤ f x := fun _ h => fuel_two _ _ h
    have d₁ := d v (by omega)
    have d₂ := d (f v) (by omega)
    have d₃ := d (f (f v)) (by omega)
    have d₄ := d (f (f (f v))) (by omega)
    omega
  have ord := plus_succ_le (natural_right hb g) 1
  have hn := (norm_plus (natural g b) 2).trans (Nat.add_le_add_right (natural_norm _ _) 2)
  calc
    _ ≤ f (8*(2*m+t)) := (reach_small ord (hn.trans (by omega))).bound
    _ ≤ f (f (f (f (f v)))) := (fast_strict _).monotone X
    _ = _ := by rw [Nat.add_comm j 5,Function.iterate_add_apply]; rfl

theorem regular_child (hm : 4 ≤ m) (hg : norm g ≤ m) (hb : b < a)
    (nb : norm b ≤ 2*m) :
    credit g b (2*m) ≤ (fuel g a)^[5] (8*m) :=
  cover_child (t := 0) (j := 0) hm hg hb nb (Nat.zero_le _)

theorem credit_child (hm : 4 ≤ m) (hg : norm g ≤ m) (hb : b < a)
    (nb : norm b ≤ 2*m) : credit g b (2*m) ≤ credit g a m :=
  (regular_child hm hg hb nb).trans (fuel_to_credit _ _ (by omega))

theorem credit_all (hm : 4 ≤ m) (hg : norm g ≤ m) (hb : b < a)
    (nb : norm b ≤ 2*m+t) (ht : t ≤ fast g (8*m)) :
    credit g b (2*m+t) ≤ credit g a m :=
  (cover_child (j := 1) hm hg hb nb (ht.trans (fuel_g a hg))).trans
    (fuel_to_credit _ _ (by omega))

theorem credit_cut {c : family (h+1) k} (hm : 4 ≤ m) (hg : norm g ≤ m)
    (hb : b < a) (hc : c < a) (nb : norm b ≤ 2*m) (nc : norm c ≤ 2*m)
    (ht : t ≤ credit g b (2*m)) :
    credit g c (2*m+t) ≤ credit g a m :=
  (cover_child hm hg hc (nc.trans (by omega)) (ht.trans (regular_child hm hg hb nb))).trans
    (fuel_to_credit _ _ (by omega))

end
end GCut
#print axioms GCut.cover_child
#print axioms GCut.credit_cut
