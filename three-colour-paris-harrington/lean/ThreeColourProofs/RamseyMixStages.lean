import ThreeColourProofs.RamseyMixScale

/-!
The number of steps t is not fixed in advance by the arity d. One can choose x and t freely
within the margins 2x+5 < f(a), j+t ≤ f(a). The cost j is the one accumulated before the current
step.
-/
namespace GPalette.Mix
open Finset DescentPH
noncomputable section
variable {n m t x r L d j a : ℕ} {f : ℕ → ℕ}

theorem steps_avoid (hf : Scale n m f (level n r))
    (hd : 4 ≤ d) (hd' : d ≤ m) (hx : m ≤ x)
    (hsize : 2*x+5 < f a) (ht : j+t ≤ f a) :
    ∃ L ≥ a, H (n-2) (H (n-2) (level n (r+t) x)) ≤ f L ∧
      ∃ g, Avoid (doubleAt f) j d a L g := by
  induction t generalizing f a j r with
  | zero =>
    refine ⟨a+(2*x+5),by omega,?_,fun _ => 0,?_⟩
    · rw [Nat.add_zero]
      exact (hf.gap x hx).trans (hf.mono (by omega))
    rintro S hs _ ⟨i,hi,hi'⟩ _
    unfold doubleAt at hi'
    have hh := hf.mono (mem_Ico.mp (hs hi)).1
    have hc := card_le_card hs
    rw [Nat.card_Ico] at hc
    omega
  | succ t ih =>
    have h' := hf.up a
    change Scale n m (iterateAt f a) (level n (r+1)) at h'
    have he : iterateAt f a 0 = f a := rfl
    obtain ⟨L,_,hL,g,hg⟩ := ih h' (a := 0) (j := j+1)
      (by rw [he]; omega) (by rw [he]; omega)
    rw [show r+1+t = r+(t+1) by omega] at hL
    exact ⟨row f a L,by have := row_growth hf.grows a L; omega,hL,
      regroup hd hf.mono hf.grows (by omega) (by omega) hg⟩

theorem shift_start (ha : 2 ≤ a) (h : ∃ g, Avoid (doubleAt (start n m)) j d a L g) :
    ∃ g, Avoid (weight n m) j d a L g := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g,?_⟩
  rintro S hs hc ⟨i,hi,hi'⟩
  apply hg _ hs hc
  refine ⟨i,hi,?_⟩
  have he := (mem_Ico.mp (hs hi)).1
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (ha.trans he)
  rw [Nat.add_comm] at hi' ⊢
  rwa [doubleAt,start,Nat.add_sub_cancel]

theorem steps_outer (hn : 10 ≤ n) (hm : n+1 ≤ m) (hx : m ≤ x)
    (hsize : 2*x+5 < (H (n-2))^[m+2] m) (ht : 2+t ≤ (H (n-2))^[m+2] m) :
    ∃ L ≥ m+4, H (n-2) (H (n-2) (level n t x)) ≤ start n m L ∧
      ∃ g, Outer (weight n m) L m n g := by
  have he : start n m (m+4) = (H (n-2))^[m+2] m := rfl
  obtain ⟨L,hL,hgap,hg⟩ := steps_avoid (start_scale hn hm)
    (by omega : 4 ≤ n-2) (by omega) hx (a := m+4) (j := 2) (t := t)
    (by rwa [he]) (by rwa [he])
  rw [Nat.zero_add] at hgap
  obtain ⟨g,hg⟩ := shift_start (by omega) hg
  have h₁ := avoid_lift (a := 1) (b := m+4) (j := 1) (by omega : 3 ≤ n-1)
    (weight_mono n m) (.inr (by rw [weight]; omega)) hg
  have h₀ := avoid_lift (a := 0) (b := 1) (j := 0) (by omega : 3 ≤ n)
    (weight_mono n m) (.inl (by omega)) h₁
  refine ⟨L,hL,hgap,_,fun S hs hc he => h₀ S ?_ (hm.trans hc) he⟩
  exact fun _ hx => mem_Ico.mpr ⟨Nat.zero_le _,mem_range.mp (hs hx)⟩

theorem steps_iterates {c N : ℕ} (hn : 10 ≤ n) (hm : n+1 ≤ m) (hx : m ≤ x)
    (hsize : 2*x+5 < (H (n-2))^[m+2] m) (ht : 2+t ≤ (H (n-2))^[m+2] m)
    (hc : 3 ≤ c) (h : PH c m n N) : H (n-2) (H (n-2) (level n t x)) < N := by
  obtain ⟨L,hL,hgap,g,hg⟩ := steps_outer hn hm hx hsize ht
  rw [← Nat.sub_add_cancel (by omega : 2 ≤ L)] at hg
  exact hgap.trans_lt (weighted_iterates hn hm hg hc h)

def limitLevel (n x : ℕ) := level n (x+1) x

theorem limit_iterates {c N : ℕ} (hn : 10 ≤ n) (hm : n+1 ≤ m)
    (hc : 3 ≤ c) (h : PH c m n N) :
    H (n-2) (H (n-2) (limitLevel n (nextLevel n m))) < N := by
  have hh : m ≤ nextLevel n m := H_iterate_ge ..
  have he : (H (n-2))^[m+2] m = H (n-2) (nextLevel n m) := Function.iterate_succ_apply' ..
  have hb := four_times (by omega : 2 ≤ n-2) (by omega : 4 ≤ nextLevel n m)
  exact steps_iterates hn hm hh (by rw [he]; omega) (by rw [he]; omega) hc h

end
end GPalette.Mix
#print axioms GPalette.Mix.steps_avoid
#print axioms GPalette.Mix.steps_iterates
#print axioms GPalette.Mix.limit_iterates
