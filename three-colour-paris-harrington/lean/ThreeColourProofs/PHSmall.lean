import ThreeColourProofs.DescentPHMono
import ThreeColourProofs.PHNatural

/-! Any smaller ordinal of norm at most x lies on the descent at index x. -/
namespace DescentPH
noncomputable section

variable {h k x : ℕ}

theorem nil_le (a : family h k) : nilCNF h k ≤ a := by
  cases h with
  | zero => exact Nat.zero_le (bottom a)
  | succ h =>
    apply le_of_not_gt
    intro ha
    obtain ⟨i,_,hi⟩ := greater_iff.mp ha
    simp at hi

theorem nil_of_none {a : family h k} (H : step a x = none) : a = nilCNF h k := by
  have v := step_valid a x
  rw [H] at v
  exact v

theorem limit_large {a b : family h k} (H : step a x = some (b,false)) :
    x < norm b := by
  induction h with
  | zero =>
    rw [step] at H
    split at H <;> cases H
  | succ h ih =>
    by_cases hz : a = nilCNF _ _
    · rw [hz, nil_step] at H
      contradiction
    obtain ⟨r,e,hr,rfl⟩ := unappend a hz
    rw [step_app hr] at H
    cases hs : step e x with
    | none => rw [hs,advance] at H; cases H
    | some p =>
      obtain ⟨f,flag⟩ := p
      rw [hs,advance] at H
      cases H
      cases flag with
      | false => exact (ih hs).trans_le (e_norm_ge _ _)
      | true =>
        have hc := coeff_le_norm (appendTerm r f (times true x)) f
        simp [times] at hc ⊢
        omega

/-- At or above the last exponent e, a point strictly between r and
    r + ω^e has the same coefficients as r. -/
theorem between {a r : family (h+1) k} {e : family h k}
    (hr : high r e) (hl : r < a) (hu : a < appendTerm r e 1) :
    ∀ d, e ≤ d → coeff a d = coeff r d := by
  obtain ⟨i,hi,hlt⟩ := greater_iff.mp hl
  have H : i < e := by
    by_contra! h
    obtain ⟨j,hj,hlt'⟩ := greater_iff.mp hu
    rcases lt_trichotomy i j with hij|rfl|hji
    · simp [hi j hij, (h.trans_lt hij).ne] at hlt'
    · by_cases he : e = i
      · simp [he] at hlt'
        omega
      · simp [he] at hlt'
        omega
    · have h₀ := hj i hji
      by_cases he : e = i
      · subst i
        simp at h₀
        simp [hr j hji, hji.ne'] at hlt'
      · simp [he] at h₀
        omega
  exact fun d hd => (hi d (H.trans_le hd)).symm

theorem step_small {a b c : family h k} {flag : Bool} (H : step a x = some (b,flag))
    (hc : c < a) (hn : norm c ≤ x) : c ≤ b := by
  induction h generalizing flag with
  | zero =>
    rw [step] at H
    split at H
    · cases H
      change bottom c < bottom a at hc
      change bottom c ≤ bottom a-1
      omega
    · contradiction
  | succ h ih =>
    by_cases hz : a = nilCNF _ _
    · rw [hz] at hc
      exact False.elim ((nil_le c).not_gt hc)
    obtain ⟨r,e,hr,rfl⟩ := unappend a hz
    rw [step_app hr] at H
    rcases le_or_gt c r with hcr|hrc
    · cases hs : step e x with
      | none => rw [hs,advance] at H; cases H; exact hcr
      | some p =>
        obtain ⟨f,fl⟩ := p
        rw [hs,advance] at H
        cases H
        exact hcr.trans (show r ≤ appendTerm r f (times fl x) from by
          apply le_of_not_gt
          intro hl
          obtain ⟨i,_,hi⟩ := greater_iff.mp hl
          simp at hi)
    have ht := between hr hrc hc
    cases hs : step e x with
    | none =>
      have he := nil_of_none hs
      have hh := coeff_inj (a := c) (b := r)
        (Finsupp.ext fun i => ht i (he ▸ nil_le i))
      exact False.elim (hrc.ne hh.symm)
    | some p =>
      obtain ⟨f,fl⟩ := p
      rw [hs,advance] at H
      cases H
      refine (greater_iff.mpr ⟨f,?_,?_⟩ : c < appendTerm r f (times fl x)).le
      · intro i hi
        by_cases hit : e ≤ i
        · simp [ht i hit, hi.ne]
        have hi' := lt_of_not_ge hit
        have hci : coeff c i = 0 := by
          by_contra h₀
          exact (ih hs hi' ((subnorm c (Finsupp.mem_support_iff.mpr h₀)).trans hn)).not_gt hi
        simp [hci,hr _ hi',hi.ne]
      · have hef := step_lt hs
        cases fl with
        | true =>
          simp [hr _ hef,times]
          exact Nat.lt_succ_of_le ((coeff_le_norm c f).trans hn)
        | false =>
          have hcf : coeff c f = 0 := by
            by_contra h₀
            exact (limit_large hs).not_ge ((subnorm c (Finsupp.mem_support_iff.mpr h₀)).trans hn)
          simp [hcf,times]

theorem reach_small {a b : family h k} (H : b ≤ a) (hn : norm b ≤ x) :
    Reach x a b := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rcases H.eq_or_lt with rfl|hl
    · exact .stay
    cases hs : step a x with
    | none =>
      rw [nil_of_none hs] at hl
      exact False.elim ((nil_le b).not_gt hl)
    | some p =>
      obtain ⟨c,fl⟩ := p
      exact .before hs (ih _ (step_lt hs) (step_small hs hl hn))

end
end DescentPH
#print axioms DescentPH.reach_small
