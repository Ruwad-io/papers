import ThreeColourProofs.PHLift
import ThreeColourProofs.PHFiniteBound

/-! The ordinal budget suffices for two sequential uses of the premises of a cut. -/
namespace GCut
open DescentPH
noncomputable section

variable {h k m t : ℕ} {a b c : family (h+1) k}

def plus (a : family (h+1) k) (t : ℕ) := appendTerm a (nilCNF h k) t

theorem norm_plus (a : family (h+1) k) (t : ℕ) : norm (plus a t) ≤ norm a + t := by
  induction t with
  | zero => simp [plus]
  | succ t ih =>
    have H := natural_norm (plus a t) (power (nilCNF h k))
    have L : norm (nilCNF h k) ≤ 1 := by
      cases h with
      | zero => exact Nat.zero_le _
      | succ _ => simp
    have hn := pow_norm L le_rfl
    have eq : plus a (t+1) = natural (plus a t) (power (nilCNF h k)) := by
      unfold plus power
      rw [append_succ]
      apply coeff_inj
      simp
    rw [eq]
    omega

theorem plus_mono (hab : a ≤ b) (t : ℕ) : plus a t ≤ plus b t := by
  rcases hab.eq_or_lt with rfl|hl
  · exact le_rfl
  · obtain ⟨i,hi,hu⟩ := greater_iff.mp hl
    exact (greater_iff.mpr ⟨i,fun j hj => by simp [plus,hi j hj],
      by simpa [plus] using hu⟩ : plus a t < plus b t).le

theorem high_zero (a : family (h+1) k) : high a (nilCNF h k) :=
  fun i hi => False.elim ((nil_le i).not_gt hi)

theorem plus_succ_le (hab : a < b) (t : ℕ) : plus a (t+1) ≤ plus b t := by
  have H : plus a 1 ≤ b := by
    apply le_of_not_gt
    intro ht
    have hb := between (high_zero a) hab ht
    exact hab.ne (coeff_inj (Finsupp.ext fun i => (hb i (nil_le _)).symm))
  have eq : plus a (t+1) = plus (plus a 1) t := by
    apply coeff_inj
    simp only [plus,coeff_app,Finsupp.single_add]
    ac_rfl
  rw [eq]
  exact plus_mono H _

theorem plus_step (a : family (h+1) k) (t x : ℕ) :
    fast (plus a (t+1)) x = (fast (plus a t))^[x+1] x := by
  rw [plus,append_succ]
  have st := step_app (high_zero (plus a t)) x
  rw [nil_step,advance] at st
  exact fast_succ st

theorem plus_linear (a : family (h+1) k) (x : ℕ) (hx : 2 ≤ x) :
    2*x ≤ fast (plus a 2) x := by
  have hn := norm_plus (nilCNF (h+1) k) 2
  rw [norm_nil] at hn
  have P := (reach_small (plus_mono (nil_le a) 2) (hn.trans hx)).bound
  unfold plus at *
  rw [finite_fast] at P
  have L := ff_two_lin x
  omega

def budget (a : family (h+1) k) (m : ℕ) := fast (plus a 2) (4*m)

theorem combine (hm : 4 ≤ m) (hb : b < a) (hc : c < a)
    (nb : norm b ≤ 2*m) (nc : norm c ≤ 2*m)
    (ht : t ≤ budget b (2*m)) :
    budget c (2*m+t) ≤ budget a m := by
  let e := max b c
  have he : norm e ≤ 2*m := by
    rcases max_choice b c with eq|eq
    · exact show norm (max b c) ≤ _ by rw [eq]; exact nb
    · exact show norm (max b c) ≤ _ by rw [eq]; exact nc
  let f := fast (plus e 2)
  let u := 4*m
  have D {v : ℕ} (h : 2 ≤ v) : 2*v ≤ f v := plus_linear e v h
  have hu : 2 ≤ u := by unfold u; omega
  have h₁ := D hu
  have h₂ := D (v := f u) (by omega)
  have h₃ := D (v := f (f u)) (by omega)
  have h₄ := D (v := f (f (f u))) (by omega)
  have h₅ := D (v := f (f (f (f u)))) (by omega)
  have ht' : t ≤ f (f u) := calc
    t ≤ fast (plus b 2) (4*(2*m)) := ht
    _ ≤ f (4*(2*m)) := (reach_small (plus_mono (le_max_left b c) 2)
      ((norm_plus b 2).trans (by omega))).bound
    _ ≤ f (f u) := (fast_strict _).monotone (by unfold u at *; omega)
  calc
    _ ≤ f (4*(2*m+t)) := (reach_small (plus_mono (le_max_right b c) 2)
      ((norm_plus c 2).trans (by omega))).bound
    _ ≤ f^[6] u := by
      change f _ ≤ f (f (f (f (f (f u)))))
      apply (fast_strict _).monotone
      unfold u at *
      omega
    _ ≤ f^[4*m+1] u := fast_count _ _ (by omega)
    _ = fast (plus e 3) u := (plus_step e 2 u).symm
    _ ≤ budget a m := (reach_small (plus_succ_le (max_lt hb hc) 2)
      ((norm_plus e 3).trans (by omega : norm e + 3 ≤ 4*m))).bound

theorem descend (hm : 4 ≤ m) (hb : b < a) (nb : norm b ≤ 2*m) :
    budget b (2*m) ≤ budget a m :=
  combine (t := 0) hm hb hb nb nb (Nat.zero_le _)

end
end GCut
#print axioms GCut.combine
