import ThreeColourProofs.RamseyMixCascade

/-!
The rescaling 2x+3 suffices at each step. The reference functions are F, then x ↦ F^[x+1](x).
Everything is proved by finite iteration.
-/
namespace GPalette.Mix
open DescentPH
noncomputable section
variable {n m t x y i a : ℕ} {f F : ℕ → ℕ}

def speed (F : ℕ → ℕ) (x : ℕ) := F^[x+1] x

def level (n : ℕ) : ℕ → ℕ → ℕ
  | 0 => H (n-2)
  | t+1 => speed (level n t)

/-- Common margin for all depths of grouping. -/
structure Scale (n m : ℕ) (f F : ℕ → ℕ) : Prop where
  mono : Monotone f
  grows : ∀ i, i+3 ≤ f i
  covers : ∀ x ≥ m, H (n-2) x ≤ f x
  step : ∀ x ≥ m, 2*F x + 3 ≤ f (2*x+3)
  gap : ∀ x ≥ m, H (n-2) (H (n-2) (F x)) ≤ f (2*x+5)
  ref : ∀ x, x ≤ F x

theorem iter_ge (h : ∀ x, x ≤ F x) (x i : ℕ) : x ≤ F^[i] x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (h _)

theorem iter_growth (h : ∀ i, i+3 ≤ f i) (a i : ℕ) :
    a+3*(i+1) ≤ iterateAt f a i := by
  rw [← row_succ]
  exact row_growth h a _

theorem Scale.iter_step (hf : Scale n m f F) (a : ℕ) (hx : m ≤ x) (i : ℕ) :
    2*F^[i] x+3 ≤ iterateAt f a (x+2+i) := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply,Nat.add_zero (x+2)]
    have := iter_growth hf.grows a (x+2)
    omega
  | succ i ih =>
    rw [Function.iterate_succ_apply',← Nat.add_assoc,iterate_step_at]
    exact (hf.step _ (hx.trans (iter_ge hf.ref x i))).trans (hf.mono ih)

theorem Scale.up (hf : Scale n m f F) (a : ℕ) :
    Scale n m (iterateAt f a) (speed F) := by
  have hu : ∀ x ≥ m, 2*speed F x+3 ≤ iterateAt f a (2*x+3) := by
    intro x hx
    rw [show 2*x+3 = x+2+(x+1) by omega]
    exact hf.iter_step a hx _
  refine ⟨hf.mono.comp (row_mono hf.grows a),?_,?_,hu,?_,fun x => iter_ge hf.ref x (x+1)⟩
  · intro i
    have := iter_growth hf.grows a i
    omega
  · intro x hx
    have hr := row_growth hf.grows a x
    exact (hf.covers x hx).trans (hf.mono (by omega))
  intro x hx
  have hx' : m ≤ speed F x := hx.trans (iter_ge hf.ref ..)
  have he : speed F x ≤ iterateAt f a (2*x+3) := by have := hu x hx; omega
  have h₁ := (hf.covers _ hx').trans (hf.mono he)
  have h₂ := (hf.covers _ (hx'.trans (H_ge ..))).trans (hf.mono h₁)
  rw [show 2*x+5 = 2*x+3+1+1 by omega,iterate_step_at,iterate_step_at]
  exact h₂

def start (n m i : ℕ) := (H (n-2))^[i-2] m

theorem start_scale (hn : 10 ≤ n) (hm : n+1 ≤ m) :
    Scale n m (start n m) (level n 0) := by
  have hr : 2 ≤ n-2 := by omega
  have hmono := (H_strict hr).monotone
  have hs : ∀ x ≥ m, H (n-2) x ≤ start n m x := by
    intro x hx
    rw [start,show x-2 = x-3+1 by omega,Function.iterate_succ_apply']
    exact hmono (by have := iterate_step hr m (x-3); omega)
  refine ⟨fun _ _ h => iterates_mono (H_ge _) _ (Nat.sub_le_sub_right h _),?_,hs,?_,?_,H_ge _⟩
  · intro i
    unfold start
    have := iterate_step hr m (i-2)
    omega
  · intro x hx
    rw [level,start,show 2*x+3-2 = 2*x-2+1+1+1 by omega,
      Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply']
    have hv := iterate_step hr m (2*x-2)
    have hg := H_ge (n-2) x
    have h₁ : H (n-2) x ≤ H (n-2) ((H (n-2))^[2*x-2] m) := hmono (by omega)
    exact le_trans (by omega) ((four_times hr (by omega : 4 ≤ H (n-2) x)).trans
      ((hmono h₁).trans (H_ge ..)))
  intro x hx
  rw [level,start,show 2*x+5-2 = 2*x+1+1+1 by omega,
    Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply']
  exact hmono (hmono (hmono (by have := iterate_step hr m (2*x); omega)))

end
end GPalette.Mix
#print axioms GPalette.Mix.Scale.up
#print axioms GPalette.Mix.start_scale
