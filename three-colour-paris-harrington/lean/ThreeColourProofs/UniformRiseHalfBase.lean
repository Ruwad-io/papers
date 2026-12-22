import ThreeColourProofs.CutFinite
import ThreeColourProofs.PHBudget

/-!
Unwinding of the induction with an arbitrary number of copies per premise. The natural sum adds
the coefficients exactly.
-/
namespace GCut.Half
open DescentPH
noncomputable section

variable {d m n l k s x u v : ℕ} {e : family 0 k} {Γ : Seq} {f : ℕ → Form}

theorem more (e : family 0 k) {u v : ℕ} (h : u < v) : copies e u < copies e v :=
  strictMono_nat_of_lt_succ (copies_lt e) h

theorem positive (e : family 0 k) {u : ℕ} (hu : 0 < u) : nilCNF 1 k < copies e u := by
  simpa [copies] using more e hu

theorem relax (p : D d m (copies e u) Γ) (hm : m ≤ n) (hu : u ≤ v)
    (he : norm e ≤ n) (hv : v ≤ n) : D d n (copies e v) Γ := by
  have := p.lower
  rcases hu.eq_or_lt with rfl|h
  · exact p.weak hm (Set.Subset.refl _)
  exact .rep (by omega) (copies_norm he (by omega) hv) (more e h)
    (p.weak (by omega) (Set.Subset.refl _))

theorem unroll (hs : s ≤ d+1) (hp : ∀ i, Pos s (f i)) (hu : 0 < u)
    (base : D d v (copies e u) (insert (f 0) Γ))
    (step : ∀ i < x, D d v (copies e u)
      (insert (f i).dual (insert (f (i+1)) Γ))) :
    D d ((x+1)*v) (copies e ((x+1)*u)) (insert (f x) Γ) := by
  induction x with
  | zero => simpa using base
  | succ x ih =>
    have prev := ih (fun i hi => step i (by omega))
    have hh := D.merge hs (hp x) (positive e (Nat.mul_pos (Nat.succ_pos _) hu))
      (positive e hu) (prev.add_side (f (x+1))) (step x (by omega))
    rw [copies_add] at hh
    rw [Nat.succ_mul (x+1),Nat.succ_mul (x+1)]
    exact hh

/-- One rule receives unbounded parameters. The other premises are all treated with the same
coefficient u and the same cost v. -/
theorem assemble (p : FinD (d+1) m l Γ) (he : norm e ≤ m)
    (hu : 0 < u) (hv : 3*m ≤ v) (huv : u ≤ v)
    (prem : ∀ {n t Δ}, 2*m ≤ n → n ≤ 3*m → t < l → FinD (d+1) n t Δ → D d v (copies e u) Δ)
    {goal : Prop}
    (collect : D d ((m+1)*v) (copies e ((m+1)*u)) Γ → goal)
    (univ : ∀ f : ℕ → Form, Form.all f ∈ Γ → ∀ t : ℕ → ℕ, (∀ i, t i < l) →
      (∀ i, FinD (d+1) (2*m+i) (t i) (insert (f i) Γ)) → goal) : goal := by
  have hm := p.lower
  have h₀ : 2*v ≤ (m+1)*v := Nat.mul_le_mul_right _ (by omega)
  have h₁ : 2*u ≤ (m+1)*u := Nat.mul_le_mul_right _ (by omega)
  have h₂ : (m+1)*u ≤ (m+1)*v := Nat.mul_le_mul_left _ huv
  have h₃ : norm (copies e ((m+1)*u)) ≤ (m+1)*v :=
    copies_norm (by omega) (by omega) h₂
  cases p with
  | ax _ hp hΓ => exact collect (.ax (by omega) h₃ hp hΓ)
  | rep _ ht q =>
    exact collect (relax (prem (by omega) (by omega) ht q) (by omega) (by omega) (by omega) h₂)
  | ex _ he' hx ht q =>
    exact collect (.ex (by omega) h₃ he' (hx.trans (by omega)) (more e (by omega))
      ((prem (by omega) (by omega) ht q).weak (by omega) (Set.Subset.refl _)))
  | all _ he' b ht q => exact univ _ he' b ht q
  | cut _ hs hp hl hr p q =>
    have hh := D.merge hs hp (positive e hu) (positive e hu)
      (prem (by omega) (by omega) hl p) (prem (by omega) (by omega) hr q)
    rw [copies_add] at hh
    exact collect (relax hh (by omega) (by omega) (by omega) h₂)
  | @ind _ s x _ _ _ f _ hs hp hx he' hl c hr p q =>
    have hh := unroll (x := x) hs hp hu (prem (by omega) (by omega) hl p)
      (fun i hi => prem (by omega) (by omega) (hr i hi) (q i hi))
    rw [Set.insert_eq_of_mem he'] at hh
    have hg := Nat.succ_le_succ hx
    exact collect (relax hh (Nat.mul_le_mul_right _ hg) (Nat.mul_le_mul_right _ hg)
      (by omega) h₂)

end
#print axioms unroll
#print axioms assemble
end GCut.Half
