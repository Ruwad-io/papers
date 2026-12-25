import ThreeColourProofs.RelGrow

/-!
The relative credit of a branch of height a at budget m is g.fast (a+2) m. The base g doubles
its argument and adds at least two. Two iterations of the level a+1 pay for the ordinary branch.
Three more iterations pay for the inverted branch after a cut.
-/
namespace GCut.Rel
open DescentPH
noncomputable section

variable {h k m t j : ℕ} {a b c : family (h+1) k} {g : Seed}

def fuel (g : Seed) (a : family (h+1) k) := g.fast (plus a 1)
def credit (g : Seed) (a : family (h+1) k) := g.fast (plus a 2)

theorem credit_ge (g : Seed) (a : family (h+1) k) (m : ℕ) :
    m ≤ credit g a m := (g.grow _ _).le

theorem credit_eq (g : Seed) (a : family (h+1) k) (m : ℕ) :
    credit g a m = (fuel g a)^[m+1] m := by
  unfold credit fuel
  rw [plus,append_succ]
  have st := step_app (high_zero (plus a 1)) m
  rw [nil_step,advance] at st
  exact g.succ st

theorem fuel_to_credit (g : Seed) (a : family (h+1) k) (hj : j ≤ m+1) :
    (fuel g a)^[j] m ≤ credit g a m := by
  rw [credit_eq]
  exact g.count _ _ hj

theorem fuel_two (g : Seed) (a : family (h+1) k) (m : ℕ) :
    2*m+2 ≤ fuel g a m := (g.big m).trans (g.lower _ _)

theorem credit_under (g : Seed) (hb : b < a) {w v : ℕ} (nb : norm b ≤ w)
    (hv : w+2 ≤ v) : credit g b w ≤ fuel g a v := by
  have hn := norm_plus b 2
  exact ((g.mono (plus b 2)) (show w ≤ v by omega)).trans
    (g.bound (reach_small (plus_succ_le hb 1) (by omega)))

theorem regular_child (g : Seed) (hb : b < a) (nb : norm b ≤ 2*m) :
    credit g b (2*m) ≤ (fuel g a)^[2] m :=
  credit_under g hb nb (fuel_two ..)

theorem cover_child (hb : b < a) (nb : norm b ≤ 2*m+t) (ht : t ≤ (fuel g a)^[j] m) :
    credit g b (2*m+t) ≤ (fuel g a)^[j+3] m := by
  let f := fuel g a
  let v := f^[j] m
  have hv : m ≤ v := g.count _ _ (Nat.zero_le j)
  have ht' : t ≤ v := ht
  have hl := fuel_two g a v
  have hh := fuel_two g a (f v)
  have hc : 2*m+t+2 ≤ f (f v) := by
    change 2*v+2 ≤ f v at hl
    change 2*f v+2 ≤ f (f v) at hh
    omega
  rw [Nat.add_comm j 3,Function.iterate_add_apply]
  exact credit_under g hb nb hc

theorem credit_child (g : Seed) (hm : 4 ≤ m) (hb : b < a) (nb : norm b ≤ 2*m) :
    credit g b (2*m) ≤ credit g a m :=
  (regular_child g hb nb).trans (fuel_to_credit _ _ (by omega))

theorem credit_all (hm : 4 ≤ m) (hb : b < a) (nb : norm b ≤ 2*m+t) (ht : t ≤ g.run m) :
    credit g b (2*m+t) ≤ credit g a m :=
  (cover_child (g := g) (j := 1) hb nb (ht.trans (g.lower _ _))).trans
    (fuel_to_credit _ _ (by omega))

theorem credit_cut (hm : 4 ≤ m) (hb : b < a) (hc : c < a)
    (nb : norm b ≤ 2*m) (nc : norm c ≤ 2*m) (ht : t ≤ credit g b (2*m)) :
    credit g c (2*m+t) ≤ credit g a m :=
  (cover_child hc (nc.trans (by omega)) (ht.trans (regular_child g hb nb))).trans
    (fuel_to_credit _ _ (by omega))

end
end GCut.Rel
#print axioms GCut.Rel.credit_eq
#print axioms GCut.Rel.credit_cut
