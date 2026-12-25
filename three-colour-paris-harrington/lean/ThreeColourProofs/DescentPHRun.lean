import ThreeColourProofs.DescentPHFast
/-! Evaluating a fast-growing function by a finite decreasing Hardy run. -/
namespace DescentPH
noncomputable section

variable {h k : ℕ}

inductive Run : family h k → ℕ → family h k → ℕ → Prop where
  | stay {a x} : Run a x a x
  | before {a b c : family h k} {x y z : ℕ} {flag : Bool}
      (st : step a x = some (b,flag)) (count : y = x + (if flag then 1 else 0))
      (tail : Run b y c z) : Run a x c z

theorem Run.seq {a b c : family h k} {x y z : ℕ}
    (P : Run a x b y) (Q : Run b y c z) : Run a x c z := by
  induction P with
  | stay => exact Q
  | before st count _ ih => exact .before st count (ih Q)

theorem run_one (e : family h k) (r : family (h+1) k) (hr : high r e) (x : ℕ) :
    Run (appendTerm r e 1) x r (fast e x) := by
  induction e using WellFoundedLT.induction generalizing x r with
  | ind e ih =>
    have st := step_app hr x
    cases he : step e x with
    | none =>
      rw [he, advance] at st
      rw [fast_zero he]
      exact .before st rfl .stay
    | some p =>
      obtain ⟨e', flag⟩ := p
      rw [he, advance] at st
      have hl := step_lt he
      have h' := hr.lower hl
      have repeated (n y : ℕ) :
          Run (appendTerm r e' n) y r ((fast e')^[n] y) := by
        induction n generalizing y with
        | zero =>
          rw [append_zero]
          exact .stay
        | succ n ind =>
          rw [append_succ, Function.iterate_succ_apply]
          exact (ih e' hl _ (h'.append n) y).seq (ind (fast e' y))
      rw [fast_step he]
      exact .before st rfl (repeated _ _)

theorem run_many (e : family h k) (r : family (h+1) k) (hr : high r e) (n x : ℕ) :
    Run (appendTerm r e n) x r ((fast e)^[n] x) := by
  induction n generalizing x with
  | zero =>
    rw [append_zero]
    exact .stay
  | succ n ih =>
    rw [append_succ, Function.iterate_succ_apply]
    exact (run_one e _ (hr.append n) x).seq (ih (fast e x))

theorem run_top (h k x : ℕ) :
    Run (topStep (h+1) k x).1 x (nilCNF (h+1) k) (endPoint (h+1) k x) := by
  rw [endPoint, topStep]
  exact run_many _ _ (high_nil _) _ _

theorem Run.trace {a b : family h k} {x y : ℕ} (H : Run a x b y)
    (B : ℕ) (hx : x ≤ B) (ha : norm a ≤ B) :
    ∃ (n : ℕ) (u : ℕ → family h k), y ≤ x+n ∧ u 0 = a ∧
      (∀ i, i ≤ n → norm (u i) ≤ B+i) ∧ (∀ i, i < n → u (i+1) < u i) := by
  induction H generalizing B with
  | stay =>
    exact ⟨0, fun _ => _, by omega, rfl, fun i _ => ha.trans (Nat.le_add_right _ i), fun _ hi => by omega⟩
  | @before a' b' c' x' y' z' flag st count tail ih =>
    have hs := step_valid a' x'
    rw [st] at hs
    simp only [validStep] at hs
    have hc : y' ≤ x'+1 := by cases flag <;> simp_all
    obtain ⟨n, u, hn, hu, hb, hd⟩ := ih (B+1) (by omega) (by omega)
    let w : ℕ → family h k := fun i => Nat.casesOn i a' (fun j => u j)
    refine ⟨n+1, w, by omega, rfl, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact ha
      | succ i =>
        change norm (u i) ≤ B+(i+1)
        have := hb i (by omega)
        omega
    · intro i hi
      cases i with
      | zero =>
        change u 0 < a'
        exact hu ▸ hs.1
      | succ i => exact hd i (by omega)

end
end DescentPH
#print axioms DescentPH.run_top
#print axioms DescentPH.Run.trace
