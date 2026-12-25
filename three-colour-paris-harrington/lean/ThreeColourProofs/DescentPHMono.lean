import ThreeColourProofs.DescentPHTower
/-! Monotonicity in the input is justified via an explicit simulation
of fixed-index descents. -/
namespace DescentPH
noncomputable section

variable {h k x y : ℕ}

theorem Reach.prefix {a b : family h k} (H : Reach x a b)
    (r : family (h+1) k) (hr : high r a) :
    Reach x (appendTerm r a 1) (appendTerm r b 1) := by
  induction H with
  | stay => exact .stay
  | @before a b c flag st _ ih =>
    have hs := step_app hr x
    rw [st, advance] at hs
    have hr' := hr.lower (step_lt st)
    exact .before hs ((Reach.reduce x b r hr' (times_pos _ _)).seq (ih hr'))

theorem step_change {a b : family h k} {flag : Bool} (hxy : x ≤ y)
    (st : step a x = some (b,flag)) :
    ∃ c, step a y = some (c,flag) ∧ (if flag then c = b else Reach y c b) := by
  induction h generalizing flag with
  | zero =>
    have eq : step a y = step a x := rfl
    refine ⟨b,eq.trans st,?_⟩
    cases flag
    · exact .stay
    · rfl
  | succ h ih =>
    have hn : a ≠ nilCNF _ _ := by
      intro he
      rw [he, nil_step] at st
      contradiction
    obtain ⟨r,e,hr,rfl⟩ := unappend a hn
    rw [step_app hr] at st ⊢
    cases he : step e x with
    | none =>
      have hz := step_valid e x
      rw [he] at hz
      have hy : step e y = none := by rw [show e = nilCNF _ _ from hz, nil_step]
      rw [he, advance] at st
      cases st
      exact ⟨_, by rw [hy,advance], rfl⟩
    | some p =>
      obtain ⟨e',f⟩ := p
      obtain ⟨d,hd,hrel⟩ := ih he
      rw [he, advance] at st
      cases st
      rw [hd, advance]
      refine ⟨_,rfl,?_⟩
      cases f with
      | false =>
        have HP : Reach y d e' := hrel
        exact HP.prefix r (hr.lower (step_lt hd))
      | true =>
        have heq : d = e' := hrel
        subst d
        exact Reach.reduce y e' r (hr.lower (step_lt he)) (Nat.succ_le_succ hxy)

theorem fast_strict (a : family h k) : StrictMono (fast a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro x y hxy
    cases hs : step a x with
    | none =>
      have hz := step_valid a x
      rw [hs] at hz
      rw [show a = nilCNF _ _ from hz, fast_zero (nil_step _ _ _), fast_zero (nil_step _ _ _)]
      omega
    | some p =>
      obtain ⟨b,flag⟩ := p
      obtain ⟨c,hc,hr⟩ := step_change hxy.le hs
      have hbs := ih b (step_lt hs)
      cases flag with
      | false =>
        have HH : Reach y c b := hr
        rw [fast_limit hs, fast_limit hc]
        exact (hbs hxy).trans_le HH.bound
      | true =>
        have heq : c = b := hr
        subst c
        rw [fast_succ hs, fast_succ hc]
        exact (hbs.iterate _ hxy).trans_le (fast_count b y (Nat.succ_le_succ hxy.le))

theorem fast_at_zero (a : family h k) : fast a 0 = 1 := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    cases hs : step a 0 with
    | none => exact fast_zero hs
    | some p =>
      obtain ⟨b,f⟩ := p
      rw [fast_step hs]
      cases f <;> exact ih b (step_lt hs)

theorem endPoint_strict {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    StrictMono (endPoint r k) := by
  cases r with
  | zero => omega
  | succ h =>
    intro x y hxy
    rw [← tower_endPoint h k x hk, ← tower_endPoint h k y hk]
    exact fast_strict _ hxy

theorem endPoint_step {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (x : ℕ) :
    (endPoint r k)^[x+1] x ≤ endPoint r (k+1) x := by
  obtain ⟨h, rfl⟩ : ∃ h, r = h+2 := ⟨r-2, by omega⟩
  have eq : endPoint (h+2) k = fast (tower (h+1) k) :=
    funext fun y => (tower_endPoint _ _ _ hk).symm
  rw [eq]
  by_cases hx : x = 0
  · subst x
    change fast _ 0 ≤ fast (topStep (h+1) (k+1) 0).1 0
    simp [fast_at_zero]
  · obtain ⟨b,hb,hb'⟩ := tower_descent h k x (by omega)
    rw [← fast_succ hb']
    exact hb.bound

theorem endPoint_level {r i j : ℕ} (hr : 2 ≤ r) (hi : 1 ≤ i) (hij : i ≤ j) (x : ℕ) :
    endPoint r i x ≤ endPoint r j x := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have hj' : 1 ≤ j := hi.trans hj
    have step := iterates_mono (f := endPoint r j)
      (fun y => (endPoint_grow (by omega) hj' y).le) x (show 1 ≤ x+1 by omega)
    exact ih.trans (step.trans (endPoint_step hr hj' x))

def diagonal (r x : ℕ) : ℕ := endPoint r (x+1) x

theorem H_grow {r : ℕ} (hr : 1 ≤ r) (x : ℕ) : x < diagonal r x :=
  endPoint_grow hr (by omega) x

theorem H_strict {r : ℕ} (hr : 2 ≤ r) : StrictMono (diagonal r) := by
  intro x y he
  exact ((endPoint_strict (r := r) (k := x+1) (by omega) (by omega)) he).trans_le
    (endPoint_level hr (by omega) (Nat.succ_le_succ he.le) y)

theorem endPoint_extra_four {r y : ℕ} (hr : 2 ≤ r) (hy : 2 ≤ y) :
    ff 4 (diagonal r y) ≤ endPoint r (y+2) y := by
  have hg := H_grow (r := r) (by omega) y
  exact (ff_level (show 4 ≤ diagonal r y+1 by omega) _).trans (endPoint_extra hr (by omega))

theorem H_lower {r y : ℕ} (hr : 2 ≤ r) (hy : 1 ≤ y) :
    endPoint r 1 (diagonal r y) ≤ diagonal r (y+1) := by
  have hi : ∀ t, t ≤ endPoint r (y+1) t := fun t => (endPoint_grow (by omega) (by omega) t).le
  calc
    endPoint r 1 (diagonal r y) ≤ endPoint r (y+1) (diagonal r y) :=
      endPoint_level hr le_rfl (by omega) _
    _ = (endPoint r (y+1))^[2] y := rfl
    _ ≤ (endPoint r (y+1))^[y+1] y := iterates_mono hi y (show 2 ≤ y+1 by omega)
    _ ≤ endPoint r (y+2) y := endPoint_step hr (by omega) y
    _ ≤ diagonal r (y+1) := ((endPoint_strict (r := r) (k := y+2) (by omega)
      (by omega)) (Nat.lt_succ_self y)).le

end
end DescentPH
#print axioms DescentPH.fast_strict
#print axioms DescentPH.H_strict
#print axioms DescentPH.H_lower
#print axioms DescentPH.endPoint_extra_four
