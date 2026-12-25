import ThreeColourProofs.CutRiseReverse
import ThreeColourProofs.DescentPHMono

/-!
The ordinal prefix may depend on all free variables. A jump at the exponent e adds a single
monomial ω^e. The successor case is an induction on the number of copies of the lower monomial.
-/
namespace GCut.Syntax.Rise
open DescentPH
noncomputable section
variable {d n k h : ℕ} {e f : family h k}

def Boost (d : ℕ) {h k : ℕ} (e : family h k) : Prop :=
  ∀ n (A : Env n → family (h+1) k), (∀ ρ, high (A ρ) e) →
    Pr d [major (fun ρ => fast (appendTerm (A ρ) e 1)),(major (fun ρ => fast (A ρ))).dual]

theorem boost_zero (hd : 1 ≤ d) (he : ∀ x, step e x = none) : Boost d e := by
  intro n A hA
  have eq : (fun ρ => fast (appendTerm (A ρ) e 1)) =
      (fun ρ x => (fast (A ρ))^[x+1] x) := by
    funext ρ x
    have hh := step_app (hA ρ) x
    rw [he,advance] at hh
    exact fast_succ hh
  rw [eq]
  exact iterate_major hd (fun ρ => (fast_strict (A ρ)).monotone)

theorem boost_succ (hd : 2 ≤ d) (he : ∀ x, step e x = some (f,true))
    (hf : Boost d f) : Boost d e := by
  intro n A hA
  have he' : f < e := step_lt (he 0)
  have hc : ∀ ρ, high (A ρ) f := fun ρ => (hA ρ).lower he'
  let F (ρ : Env n) (i : ℕ) := fast (appendTerm (A ρ) f i)
  have hm (ρ : Env n) (i x : ℕ) : F ρ i x ≤ F ρ (i+1) x :=
    (Reach.reduce x f (A ρ) (hc ρ) (show i ≤ i+1 by omega)).bound
  have hstep (σ : Env (n+2) → Env n) (i : Env (n+2) → ℕ) :
      Pr d [major (fun ρ => F (σ ρ) (i ρ+1)),(major (fun ρ => F (σ ρ) (i ρ))).dual] := by
    simp only [F,append_succ _ f (i _)]
    exact hf _ (fun ρ => appendTerm (A (σ ρ)) f (i ρ)) (fun ρ => (hc (σ ρ)).append (i ρ))
  have eq : (fun ρ => fast (appendTerm (A ρ) e 1)) = (fun ρ x => F ρ (x+1) x) := by
    funext ρ x
    have hh := step_app (hA ρ) x
    rw [he,advance] at hh
    exact fast_limit hh
  rw [eq]
  simpa only [F,append_zero] using diagonal_major hd F hm hstep

theorem boost_finite (hd : 2 ≤ d) (a : family 0 k) : Boost d a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases h : 0 < bottom a
    · let b : family 0 k := (⟨bottom a-1,by
        have : bottom a < max k 1 := (a : Fin (max k 1)).isLt
        omega⟩ : Fin (max k 1))
      have he (x : ℕ) : step a x = some (b,true) := by rw [step,ite_eq_left h]
      exact boost_succ hd he (ih b (step_lt (he 0)))
    · exact boost_zero (by omega) (fun x => by rw [step,ite_eq_right h])

theorem boost_tower (hd : 2 ≤ d) (hk : 1 ≤ k)
    (he : Boost d (tower h k)) :
    Pr d [major (fun _ : Env 0 => endPoint (h+2) k)] := by
  let F : Rate 0 := fun _ => fast (nilCNF (h+1) (k+1))
  have hz : Pr d [major F] := by
    apply Pr.all (B := need (atHead F)) (.head _) (Ξ := [need (atHead F)])
    · simp [List.cons_subset]
    apply need_of_term (.succ (.var 0))
    intro ρ
    exact (fast_zero (nil_step (h+1) (k+1) (ρ 0))).le
  have hh := he 0 (fun _ => nilCNF _ _) (fun _ => high_nil _)
  have htop : (fun _ : Env 0 => fast (appendTerm (nilCNF (h+1) (k+1)) (tower h k) 1)) =
      (fun _ : Env 0 => endPoint (h+2) k) := by
    funext ρ x
    exact tower_endPoint (h+1) k x hk
  rw [htop] at hh
  apply Pr.cut hd (major_neg F) _ _ hh hz
  · simp [List.cons_subset,F]
  · simp [List.cons_subset]

end
#print axioms boost_zero
#print axioms boost_succ
#print axioms boost_finite
#print axioms boost_tower
end GCut.Syntax.Rise
