import ThreeColourProofs.RamseyMixProject

/-!
If the weights have the form 2f, grouping along f^[i](a) returns the weights 2f^[i+1](a). One
grouping costs one point and does not lower the arity. It suffices that 2d+j ≤ 2f(a) and j <
f(a), where j is the number of points already charged.
-/
namespace GPalette.Mix
open Finset
noncomputable section
variable {d j L a : ℕ} {f : ℕ → ℕ} {g : Paint 2}

def doubleAt (f : ℕ → ℕ) (i : ℕ) := 2*f i

def row (f : ℕ → ℕ) (a i : ℕ) := f^[i] a

def iterateAt (f : ℕ → ℕ) (a i : ℕ) := f (row f a i)

theorem row_growth (hf : ∀ i, i+3 ≤ f i) (a i : ℕ) : a+3*i ≤ row f a i := by
  induction i with
  | zero => simp [row]
  | succ i ih =>
    rw [row,Function.iterate_succ_apply']
    exact le_trans (by unfold row at ih; omega) (hf _)

theorem row_mono (hf : ∀ i, i+3 ≤ f i) (a : ℕ) : Monotone (row f a) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [row,row,Function.iterate_succ_apply']
  exact (by have := hf (f^[i] a); omega)

theorem row_succ (f : ℕ → ℕ) (a i : ℕ) :
    row f a (i+1) = iterateAt f a i := Function.iterate_succ_apply' ..

theorem iterate_step_at (f : ℕ → ℕ) (a i : ℕ) :
    iterateAt f a (i+1) = f (iterateAt f a i) := by rw [iterateAt,row_succ]

theorem regroup (hd : 4 ≤ d) (hf : Monotone f) (hg : ∀ i, i+3 ≤ f i)
    (hj : j < f a) (hbig : 2*d+j ≤ 2*f a)
    (h : Avoid (doubleAt (iterateAt f a)) (j+1) d 0 L g) :
    ∃ G, Avoid (doubleAt f) j d a (row f a L) G := by
  let q := row f a
  let p : ℕ → ℕ := fun x =>
    if h : x ∈ Ico (q 0) (q L) then (groups_cover (Nat.zero_le L) h).choose else 0
  have hp : ∀ x ∈ Ico a (row f a L), p x ∈ Ico 0 L ∧ x ∈ Ico (q (p x)) (q (p x+1)) := by
    intro x hx
    change x ∈ Ico (q 0) (q L) at hx
    dsimp [p]
    rw [dite_eq_left hx]
    exact (groups_cover (Nat.zero_le L) hx).choose_spec
  refine ⟨supportOuter p g,?_⟩
  rintro S hs _ ⟨x,hx,hxc⟩ ⟨c,hc⟩
  unfold doubleAt at hxc
  have ha := hf (mem_Ico.mp (hs hx)).1
  obtain ⟨h₁,h₂⟩ := hp x (hs hx)
  have hh := hf (mem_Ico.mp h₂).1
  rcases support_project hd (by omega) hc with ⟨k,hk⟩ | ⟨hk,hh'⟩
  · rw [hk _ hx] at hh
    have hz : S ⊆ Ico (q k) (q (k+1)) := by
      intro y hy
      rw [← hk _ hy]
      exact (hp _ (hs hy)).2
    have hz' := card_le_card hz
    have hq : q (k+1) = f (q k) := row_succ ..
    have hq' := hf (show a ≤ q k from (row_mono hg a (Nat.zero_le k)))
    rw [Nat.card_Ico,hq] at hz'
    omega
  apply h _ _ (by omega) _ ⟨c,hh'⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (hp _ (hs hz)).1
  refine ⟨p x,mem_image_of_mem p hx,?_⟩
  change 2*f (q (p x)) ≤ _
  omega

end
end GPalette.Mix
#print axioms GPalette.Mix.regroup
