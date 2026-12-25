import ThreeColourProofs.UniformRiseSuccessor

/-!
A finite exponent costs two rules per unit once the choices are paid. The induction can add zero
or one copy, pointwise, without any intermediate branching.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section

open Profile
variable {d n k s b N : ℕ} {P : Profile 1 (k+1) s} {a f : family 0 (k+1)}

def band (a : family 0 (k+1)) (x : ℕ) := (k+1-bottom a)*(2*x+2)

theorem band_le {x : ℕ} (a : family 0 (k+1)) (hk : k ≤ x) : band a x ≤ entry x :=
  Nat.mul_le_mul_right _ (by omega)

theorem norm_bottom (a : family 0 (k+1)) : norm a ≤ k :=
  Nat.le_of_lt_succ (bottom_lt (by omega) a)

def PowerAt (P : Profile 1 (k+1) s) (d b N : ℕ) (a : family 0 (k+1)) :=
  ∀ {n}, n+2*bottom a+3 ≤ N → ∀ A : Env n → family 1 (k+1), Fits A (band a) →
    (∀ ρ, high (A ρ) a) → ∀ j : Amount n, (∀ ρ, j ρ ≤ 1) →
    U d (b+2*bottom a+2)
      [P.stmt (fun ρ => appendTerm (A ρ) a (j ρ)),(P.stmt A).dual]

/-- At this level the challenge is always the last variable introduced. -/
structure FiniteBudget (P : Profile 1 (k+1) s) (d b N : ℕ) : Prop where
  size : 3*s+6 ≤ b
  adjust : ∀ {n} (A : Env (n+1) → family 1 (k+1)) (w : Amount (n+1)), n+1 ≤ N →
    Fits A spare → (∀ ρ, w ρ ≤ max (ρ 0) (P.adjust (A ρ) (ρ 0))) → U d b [need w]

theorem finite_next (hd : 2 ≤ d) (hs : s+1 ≤ d) (r : FiniteBudget P d b N)
    (ht : bottom a = bottom f+1) (he : ∀ x, step a x = some (f,true))
    (hf : PowerAt P d b N f) : PowerAt P d b N a := by
  intro n hn A ha hh j hj
  let D := fun ρ => A (tail ρ)
  let B := fun ρ => appendTerm (D ρ) a (j (tail ρ))
  let T := fun _ : Env (n+1) => f
  let q : Amount (n+1) := fun ρ => ρ 0
  let m := fun ρ => if j (tail ρ) = 0 then 0 else P.index (q ρ)+1
  let w := fun ρ => if j (tail ρ) = 0 then q ρ else P.adjust (B ρ) (q ρ)
  have hb : Fits B spare := by
    intro ρ x hρ
    have hu : norm (D ρ) ≤ entry x := (ha _ _ hρ.tail).trans (band_le a hρ.1)
    have hv := (norm_bottom a).trans hρ.1
    have hw := hj (tail ρ)
    exact (append_le _ _ _).trans (by unfold spare; omega)
  have hm (ρ) : m ρ ≤ q ρ+1 := by
    unfold m
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (P.le _)
  have hw (ρ) : w ρ ≤ max (q ρ) (P.adjust (B ρ) (q ρ)) := by
    unfold w
    split
    · exact le_max_left ..
    · exact le_max_right ..
  have lim (ρ) : act (P.formula (B ρ)) (q ρ) =
      act (P.formula (appendTerm (D ρ) (T ρ) (m ρ))) (w ρ) := by
    by_cases hz : j (tail ρ) = 0
    · simp [w,m,hz,B]
    · simp only [m,w,ite_eq_right hz]
      apply P.limit
      unfold B D
      rw [show j (tail ρ) = 1 by have := hj (tail ρ); omega,step_app (hh _),he,advance]
      rfl
  rw [show b+2*bottom a+2 = b+2*bottom f+3+1 by omega]
  apply intro_reverse
  apply limit_direct (A := D) (B := B) (E := T) hd hs (by have := r.size; omega) q m w hm
    (U.up (r.adjust B w (by omega) hb hw) (by omega)) (.succ (.var 0))
    (by simp [Term.depth]) hm lim
  intro i l hi hl
  let C := fun ρ => appendTerm (D (tail ρ)) f (i ρ)
  have hc : Fits C (band f) := by
    intro ρ x hρ
    have h₁ : norm (D (tail ρ)) ≤ band a x := ha _ _ hρ.tail.tail
    have h₂ := (norm_bottom f).trans hρ.1
    have h₃ := (hi ρ).trans (hρ.tail.2 0)
    have h₄ := bottom_lt (by omega : 1 ≤ k+1) a
    have eq : band f x = band a x+(2*x+2) := by
      unfold band
      rw [show k+1-bottom f = (k+1-bottom a)+1 by omega,Nat.succ_mul]
    exact (append_le _ _ _).trans (by omega)
  have hu (ρ) : high (C ρ) f := ((hh (tail (tail ρ))).lower (step_lt (he 0))).append (i ρ)
  simp only [append_add _ _ (i _) (l _),List.map_nil]
  exact hf (by omega) C hc hu l hl

theorem finite_power_direct (hd : 2 ≤ d) (hs : s+1 ≤ d) (r : FiniteBudget P d b N)
    (hp : Succ P d b N) (a : family 0 (k+1)) : PowerAt P d b N a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases h : 0 < bottom a
    · let f : family 0 (k+1) := (⟨bottom a-1,by
        have := bottom_lt (by omega : 1 ≤ k+1) a
        omega⟩ : Fin (max (k+1) 1))
      have he (x : ℕ) : step a x = some (f,true) := by rw [step,ite_eq_left h]
      have ht : bottom a = bottom f + 1 := (Nat.sub_add_cancel h).symm
      exact finite_next hd hs r ht he (ih f (step_lt (he 0)))
    · have eq : a = nilCNF 0 (k+1) := bottom_inj (show bottom a = 0 by omega)
      subst a
      intro hn A ha _ j hj
      change U d (b+2) _
      have hc : Fits A entry := fun _ _ hρ => (ha _ _ hρ).trans (band_le _ hρ.1)
      exact optional hs (by have := r.size; omega) j hj (hp (by omega) A hc)

theorem finite_power (hd : 2 ≤ d) (hs : s+1 ≤ d) (r : Ready P d b N)
    (hp : Succ P d b N) (a : family 0 (k+1)) : PowerAt P d b N a := by
  intro n hn
  refine finite_power_direct hd hs ?_ hp a hn
  exact ⟨r.size,fun A w hn ha hw =>
    r.adjust A (fun ρ => ρ 0) w hn ha (fun _ _ hρ => hρ 0) hw⟩

end
#print axioms finite_power_direct
#print axioms finite_next
#print axioms finite_power
end GCut.Syntax.Rise.Uniform
