import ThreeColourProofs.RamseyMixCost

/-!
Between two series of groupings at constant arity, one prefix and one unit of arity are given
up. The weight available at the new starting point pays for a new series.
-/
namespace GPalette.Mix
open Finset DescentPH
noncomputable section
variable {n m t x r L d j a k z : ℕ} {f F : ℕ → ℕ}

def Reaches (n d j a z : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ L ≥ a, H (n-2) (H (n-2) z) ≤ f L ∧ ∃ g, Avoid (doubleAt f) j d a L g

theorem advance (hf : Scale n m f (level n r)) (hd : 4 ≤ d)
    (ht : j+t ≤ f a) (ht' : 2*d+j+t ≤ 2*f a) :
    ∃ h b, Scale n m h (level n (r+t)) ∧ h b = f a ∧
      ∀ z, Reaches n d (j+t) b z h → Reaches n d j a z f := by
  induction t generalizing f a j r with
  | zero => exact ⟨f,a,hf,rfl,fun _ h => h⟩
  | succ t ih =>
    have h' := hf.up a
    change Scale n m (iterateAt f a) (level n (r+1)) at h'
    have he : iterateAt f a 0 = f a := rfl
    obtain ⟨h,b,hs,hh,hret⟩ := ih h' (a := 0) (j := j+1)
      (by rw [he]; omega) (by rw [he]; omega)
    rw [show r+1+t = r+(t+1) by omega] at hs
    rw [show j+1+t = j+(t+1) by omega] at hret
    refine ⟨h,b,hs,hh.trans he,?_⟩
    intro z hz
    obtain ⟨L,_,hL,g,hg⟩ := hret z hz
    exact ⟨row f a L,by have := row_growth hf.grows a L; omega,hL,
      regroup hd hf.mono hf.grows (by omega) (by omega) hg⟩

theorem level_covers (hn : 10 ≤ n) (t x : ℕ) : H (n-2) x ≤ level n t x := by
  cases t with
  | zero => exact le_rfl
  | succ t =>
    induction t generalizing x with
    | zero =>
      rw [level,speed,Function.iterate_succ_apply',level]
      exact (H_strict (by omega : 2 ≤ n-2)).monotone (H_iterate_ge ..)
    | succ t ih =>
      rw [level,speed,Function.iterate_succ_apply']
      apply le_trans _ (ih _)
      exact (H_strict (by omega : 2 ≤ n-2)).monotone (iter_ge (level_ge n _) ..)

theorem Scale.lower (hn : 10 ≤ n) (hf : Scale n m f (level n t)) :
    Scale n m f (level n 0) := by
  have hh := (H_strict (by omega : 2 ≤ n-2)).monotone
  refine ⟨hf.mono,hf.grows,hf.covers,?_,?_,H_ge _⟩
  · intro x hx
    rw [level]
    have := level_covers hn t x
    have := hf.step _ hx
    omega
  intro x hx
  exact (hh (hh (level_covers hn t x))).trans (hf.gap _ hx)

theorem cycles (hn : 10 ≤ n) (hm : n+1 ≤ m)
    (hf : Scale n m f (level n 0)) (hx : m ≤ x) (hsize : 4*x ≤ f a)
    (hj : j ≤ x) (hd : 4+k ≤ d) (hd' : d ≤ m) :
    Reaches n d j a ((limitLevel n)^[k+1] x) f := by
  induction k generalizing f a d j x with
  | zero =>
    rw [Function.iterate_one]
    simpa only [Reaches,limitLevel,Nat.zero_add] using
      steps_avoid (a := a) (j := j) hf hd hd' hx (by omega) (t := x+1) (by omega)
  | succ k ih =>
    have hr : 2 ≤ n-2 := by omega
    obtain ⟨g,b,hg,hb,hret⟩ := advance hf (by omega : 4 ≤ d) (a := a)
      (j := j) (t := x+1) (by omega) (by omega)
    rw [Nat.zero_add] at hg
    let y := limitLevel n x
    let b' := b+(2*x+5)
    have hxy : 4*x ≤ y := (four_times hr (by omega : 4 ≤ x)).trans (level_covers hn _ _)
    have hbig : 4*y ≤ g b' :=
      (four_times hr (by omega : 4 ≤ y)).trans ((H_ge ..).trans
        ((hg.gap x hx).trans (hg.mono (Nat.le_add_left _ _))))
    rw [Function.iterate_succ_apply]
    apply hret
    obtain ⟨L,hL,hgap,G,hG⟩ := ih (hg.lower hn) (a := b') (d := d-1)
      (j := j+(x+1)+1) (by omega) hbig (by omega) (by omega) (by omega)
    have hw : Monotone (doubleAt g) := fun _ _ he => Nat.mul_le_mul_left 2 (hg.mono he)
    have hh := avoid_lift (a := b) (b := b') (j := j+(x+1))
      (by omega : 3 ≤ d) hw (.inr (by unfold doubleAt b'; omega)) hG
    exact ⟨L,by unfold b' at hL; omega,hgap,_,hh⟩

end
end GPalette.Mix
#print axioms GPalette.Mix.advance
#print axioms GPalette.Mix.cycles
