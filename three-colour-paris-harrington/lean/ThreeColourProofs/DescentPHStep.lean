import ThreeColourProofs.DescentPHOrdinal
/-! Fundamental sequences use the multiplicity x+1, in Freund's convention.
An output flag true denotes a predecessor, false a limit approximation. -/
namespace DescentPH
noncomputable section
variable {h k : ℕ}

def times (flag : Bool) (x : ℕ) : ℕ := if flag then x+1 else 1

theorem times_le (flag : Bool) (x : ℕ) : times flag x ≤ x+1 := by
  cases flag <;> simp [times]

def peel (a : family (h+1) k) (ha : a ≠ nilCNF (h+1) k) :
    family (h+1) k × family h k :=
  ((unappend a ha).choose, (unappend a ha).choose_spec.choose)

theorem peel_spec (a : family (h+1) k) (ha : a ≠ nilCNF (h+1) k) :
    high (peel a ha).1 (peel a ha).2 ∧ a = appendTerm (peel a ha).1 (peel a ha).2 1 :=
  (unappend a ha).choose_spec.choose_spec

theorem peel_unique {r s : family (h+1) k} {a b : family h k} (hr : high r a)
    (hs : high s b) (H : appendTerm r a 1 = appendTerm s b 1) :
    r = s ∧ a = b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have := congrArg (fun u => coeff u a) H
    simp [hs _ hab, hab.ne] at this
  · refine ⟨coeff_inj ?_, rfl⟩
    exact add_right_cancel (show coeff r + Finsupp.single a 1 =
      coeff s + Finsupp.single a 1 from congrArg coeff H)
  · have := congrArg (fun u => coeff u b) H
    simp [hr _ hba, hba.ne] at this

def advance (r : family (h+1) k) (x : ℕ) :
    Option (family h k × Bool) → family (h+1) k × Bool
  | none => (r, true)
  | some (e, flag) => (appendTerm r e (times flag x), false)

def step : {h k : ℕ} → family h k → ℕ → Option (family h k × Bool)
  | 0, k, a, _ =>
    if 0 < bottom a then
      some ((⟨bottom a-1, by
        have h₀ : bottom a < max k 1 := (a : Fin (max k 1)).isLt
        omega⟩ : Fin (max k 1)), true)
    else none
  | _+1, _, a, x =>
    if h0 : a = nilCNF _ _ then none
    else some (advance (peel a h0).1 x (step (peel a h0).2 x))

theorem step_app {r : family (h+1) k} {e : family h k} (hr : high r e) (x : ℕ) :
    step (appendTerm r e 1) x = some (advance r x (step e x)) := by
  have hn : appendTerm r e 1 ≠ nilCNF (h+1) k := by
    intro he
    have := congrArg (fun u => coeff u e) he
    simp at this
  obtain ⟨hi, ha⟩ := peel_spec _ hn
  obtain ⟨hr', he'⟩ := peel_unique hi hr ha.symm
  rw [step, dite_eq_right hn, hr', he']

def validStep (a : family h k) (x : ℕ) : Option (family h k × Bool) → Prop
  | none => a = nilCNF h k
  | some (b, _) => b < a ∧ norm b ≤ max (norm a+1) (x+1)

theorem step_valid (a : family h k) (x : ℕ) : validStep a x (step a x) := by
  induction h with
  | zero =>
    rw [step]
    split
    · simp only [validStep, norm]
      constructor
      · change bottom a - 1 < bottom a
        omega
      · change bottom a - 1 ≤ max (bottom a+1) (x+1)
        omega
    · change (a : Fin (max k 1)) = (nilCNF 0 k : Fin (max k 1))
      apply Fin.ext
      change bottom a = 0
      omega
  | succ h ih =>
    by_cases hz : a = nilCNF _ _
    · rw [step, dite_eq_left hz]
      exact hz
    obtain ⟨r, e, highr, rfl⟩ := unappend a hz
    rw [step_app highr]
    have hs := ih e
    have nr := app_norm_ge r e 1
    have ne := e_norm_ge r e
    cases he : step e x with
    | none =>
      simp only [advance, validStep]
      exact ⟨drop_last r e, by omega⟩
    | some p =>
      obtain ⟨e', flag⟩ := p
      rw [he] at hs
      simp only [validStep] at hs
      simp only [advance, validStep]
      refine ⟨replace_last r hs.1 _, app_norm_le (highr e' hs.1) ?_ ?_ ?_⟩
      · omega
      · omega
      · exact (times_le _ _).trans (le_max_right _ _)

theorem step_lt {a b : family h k} {x : ℕ} {flag : Bool}
    (H : step a x = some (b, flag)) : b < a := by
  have hs := step_valid a x
  rw [H] at hs
  exact hs.1

/-- First descent from T_h(k), which itself lies just outside this type. -/
def topStep : (h k x : ℕ) → family h k × Bool
  | 0, k, _ => ((⟨k-1, by omega⟩ : Fin (max k 1)), true)
  | h+1, k, x =>
    (appendTerm (nilCNF (h+1) k) (topStep h k x).1
      (times (topStep h k x).2 x), false)

theorem top_norm (h k x : ℕ) :
    norm (topStep h k x).1 ≤ max k x + 1 := by
  induction h with
  | zero =>
    change k-1 ≤ max k x + 1
    omega
  | succ h ih =>
    rw [topStep]
    apply app_norm_le
    · simp
    · simp
    · exact ih
    · have := times_le (topStep h k x).2 x
      omega

end
end DescentPH
