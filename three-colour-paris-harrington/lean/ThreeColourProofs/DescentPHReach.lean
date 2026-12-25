import ThreeColourProofs.DescentPHSame
import ThreeColourProofs.PHFinite
/-! Fixed-index descents.  In contrast to a Hardy run, every ordinal
step here uses the same parameter x, including after a successor. -/
namespace DescentPH
noncomputable section

variable {h k x : ℕ}

theorem times_pos (p : Bool) (x : ℕ) : 1 ≤ times p x := by
  cases p <;> simp [times]

theorem fast_grow (a : family h k) (y : ℕ) : y < fast a y := by
  induction a using WellFoundedLT.induction generalizing y with
  | ind a ih =>
    cases hs : step a y with
    | none => rw [fast_zero hs]; omega
    | some p =>
      obtain ⟨b, f⟩ := p
      rw [fast_step hs]
      have h' := ih _ (step_lt hs)
      exact (h' y).trans_le (iterates_mono (f := fast b) (fun u => (h' u).le)
        y (times_pos _ _))

theorem fast_count (a : family h k) (y : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    (fast a)^[m] y ≤ (fast a)^[n] y :=
  iterates_mono (f := fast a) (fun u => (fast_grow a u).le) y hmn

inductive Reach (x : ℕ) : family h k → family h k → Prop where
  | stay {a} : Reach x a a
  | before {a b c : family h k} {flag : Bool} (st : step a x = some (b,flag))
      (tail : Reach x b c) : Reach x a c

theorem Reach.seq {a b c : family h k}
    (P : Reach x a b) (Q : Reach x b c) : Reach x a c := by
  induction P with
  | stay => exact Q
  | before st _ ih => exact .before st (ih Q)

theorem Reach.bound {a b : family h k} (H : Reach x a b) : fast b x ≤ fast a x := by
  induction H with
  | stay => exact le_rfl
  | @before a b c flag st _ ih =>
    rw [fast_step st]
    exact ih.trans (fast_count b x (times_pos _ _))

theorem Reach.reduceOf (e : family h k)
    (one : ∀ r, high r e → Reach x (appendTerm r e 1) r)
    (r : family (h+1) k) (hr : high r e) {n m : ℕ} (h : n ≤ m) :
    Reach x (appendTerm r e m) (appendTerm r e n) := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst n
    exact .stay
  | succ m ih =>
    rcases eq_or_lt_of_le h with rfl | hl
    · exact .stay
    · rw [append_succ r e m]
      exact (one _ (hr.append m)).seq (ih (Nat.le_of_lt_succ hl))

theorem Reach.pop (x : ℕ) (e : family h k)
    (r : family (h+1) k) (hr : high r e) : Reach x (appendTerm r e 1) r := by
  induction e using WellFoundedLT.induction generalizing r with
  | ind e ih =>
    have st := step_app hr x
    cases he : step e x with
    | none =>
      rw [he, advance] at st
      exact .before st .stay
    | some p =>
      obtain ⟨b, flag⟩ := p
      rw [he, advance] at st
      have hh := step_lt he
      have P := Reach.reduceOf b (ih b hh) r (hr.lower hh) (Nat.zero_le (times flag x))
      rw [append_zero] at P
      exact .before st P

theorem Reach.reduce (x : ℕ) (e : family h k) (r : family (h+1) k)
    (hr : high r e) {n m : ℕ} (hnm : n ≤ m) :
    Reach x (appendTerm r e m) (appendTerm r e n) :=
  .reduceOf e (Reach.pop x e) r hr hnm

theorem Reach.pred (x : ℕ) (e : family h k) (r : family (h+1) k) (hr : high r e) :
    ∃ b, Reach x (appendTerm r e 1) b ∧ step b x = some (r,true) := by
  induction e using WellFoundedLT.induction generalizing r with
  | ind e ih =>
    have st := step_app hr x
    cases he : step e x with
    | none =>
      rw [he, advance] at st
      exact ⟨_, .stay, st⟩
    | some p =>
      obtain ⟨b, flag⟩ := p
      rw [he, advance] at st
      have hr' := hr.lower (step_lt he)
      obtain ⟨c,hc,hc'⟩ := ih _ (step_lt he) r hr'
      exact ⟨c, .before st ((Reach.reduce x b r hr' (times_pos _ _)).seq hc), hc'⟩

def power (e : family h k) : family (h+1) k :=
  appendTerm (nilCNF (h+1) k) e 1

theorem Reach.lift {a b : family h k} (H : Reach x a b) :
    Reach x (power a) (power b) := by
  induction H with
  | stay => exact .stay
  | @before a b c flag st _ ih =>
    have hs := step_app (high_nil a) x
    rw [st, advance] at hs
    exact .before hs ((Reach.reduce x b _ (high_nil b) (times_pos _ _)).seq ih)

theorem Reach.extra (hx : 1 ≤ x) (e : family h k) :
    ∃ b, Reach x (appendTerm (nilCNF (h+1) k) e (x+1)) b ∧ step b x = some (power e,true) := by
  have P := Reach.reduce x e _ (high_nil e) (show 2 ≤ x+1 by omega)
  rw [append_succ _ e 1] at P
  obtain ⟨b,hb,hb'⟩ := Reach.pred x e _ ((high_nil e).append 1)
  exact ⟨b, P.seq hb, hb'⟩

end
end DescentPH
#print axioms DescentPH.Reach.extra
#print axioms DescentPH.Reach.bound
