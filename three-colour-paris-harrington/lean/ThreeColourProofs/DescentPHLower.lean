import ThreeColourProofs.DescentPHMono
/-! Change the base of finite terms by a single Cantor layer.
This identifies F_{ω_{r-1}}(z) in its tower and diagonal forms. -/
namespace DescentPH
noncomputable section

variable {h k l : ℕ}

def natural (k n : ℕ) : family 1 k :=
  appendTerm (nilCNF 1 k) (nilCNF 0 k) n

inductive Raises : {h : ℕ} → family (h+1) k → family h l → Prop
  | finite (a : family 0 l) : Raises (natural k (bottom a)) a
  | empty {h : ℕ} : Raises (nilCNF (h+2) k) (nilCNF (h+1) l)
  | last {h : ℕ} {r : family (h+2) k} {s : family (h+1) l}
      {a : family (h+1) k} {b : family h l} (hr : high r a) (hs : high s b)
      (rs : Raises r s) (ab : Raises a b) :
      Raises (appendTerm r a 1) (appendTerm s b 1)

theorem Raises.many {r : family (h+2) k} {s : family (h+1) l}
    {a : family (h+1) k} {b : family h l} (hr : high r a) (hs : high s b)
    (rs : Raises r s) (ab : Raises a b) (n : ℕ) :
    Raises (appendTerm r a n) (appendTerm s b n) := by
  induction n with
  | zero => simpa only [append_zero] using rs
  | succ n ih =>
    rw [append_succ r a n, append_succ s b n]
    exact .last (hr.append n) (hs.append n) ih ab

def RaisedStep : Option (family (h+1) k × Bool) → Option (family h l × Bool) → Prop
  | none, none => True
  | some (a,p), some (b,q) => p = q ∧ Raises a b
  | _, _ => False

theorem natural_succ (n k x : ℕ) :
    step (natural k (n+1)) x = some (natural k n, true) := by
  unfold natural
  rw [append_succ _ _ n, step_app ((high_nil _).append n), nil_step, advance]

private theorem finite_step (a : family 0 l) (x : ℕ) (ha : 0 < bottom a) :
    ∃ b, step a x = some (b,true) ∧ bottom a = bottom b + 1 := by
  rw [step]
  split
  · refine ⟨_,rfl,?_⟩
    change bottom a = bottom a - 1 + 1
    omega
  · omega

theorem Raises.step_match {a : family (h+1) k} {b : family h l} (ab : Raises a b) (x : ℕ) :
    RaisedStep (step a x) (step b x) := by
  induction ab with
  | finite a =>
    by_cases ha : 0 < bottom a
    · obtain ⟨b,hb,he⟩ := finite_step a x ha
      rw [hb, he, natural_succ]
      exact ⟨rfl, Raises.finite b⟩
    · have he : bottom a = 0 := by omega
      have hz : a = nilCNF 0 l := bottom_inj he
      rw [he, natural, append_zero, nil_step, hz, nil_step]
      trivial
  | empty =>
    rw [nil_step, nil_step]
    trivial
  | @last h r s e f hr hs rs ef _ ih =>
    rw [step_app hr, step_app hs]
    cases he : step e x with
    | none =>
      cases hf : step f x with
      | none => exact ⟨rfl,rs⟩
      | some p =>
        rw [he, hf] at ih
        exact False.elim ih
    | some p =>
      obtain ⟨e',u⟩ := p
      cases hf : step f x with
      | none =>
        rw [he,hf] at ih
        exact False.elim ih
      | some p =>
        obtain ⟨f',v⟩ := p
        rw [he,hf] at ih
        obtain ⟨rfl, heq⟩ := ih
        exact ⟨rfl, .many (hr.lower (step_lt he)) (hs.lower (step_lt hf)) rs heq _⟩

theorem Raises.fast_eq {a : family (h+1) k} {b : family h l} (ab : Raises a b) :
    fast a = fast b := by
  induction a using WellFoundedLT.induction generalizing b with
  | ind a ih =>
    funext x
    have H := ab.step_match x
    cases ha : step a x with
    | none =>
      cases hb : step b x with
      | none => rw [fast_zero ha, fast_zero hb]
      | some p =>
        rw [ha,hb] at H
        exact False.elim H
    | some p =>
      obtain ⟨a',u⟩ := p
      cases hb : step b x with
      | none =>
        rw [ha,hb] at H
        exact False.elim H
      | some p =>
        obtain ⟨b',v⟩ := p
        rw [ha,hb] at H
        obtain ⟨rfl, heq⟩ := H
        rw [fast_step ha, fast_step hb, ih _ (step_lt ha) heq]

theorem raised_top (h x : ℕ) :
    Raises (topStep (h+1) 1 x).1 (tower h (x+1)) := by
  induction h with
  | zero => exact Raises.finite (k := 1) (tower 0 (x+1))
  | succ h ih =>
    exact .last (high_nil _) (high_nil _) .empty ih

theorem endPoint_diagonal {r : ℕ} (hr : 2 ≤ r) (y : ℕ) :
    endPoint r 1 y = diagonal (r-1) y := by
  obtain ⟨h, rfl⟩ : ∃ h, r = h+2 := ⟨r-2, by omega⟩
  change fast (topStep (h+1) 1 y).1 y = endPoint (h+1) (y+1) y
  rw [(raised_top h y).fast_eq, tower_endPoint h (y+1) y (by omega)]

theorem H_previous {r y : ℕ} (hr : 2 ≤ r) (hy : 1 ≤ y) :
    diagonal (r-1) (diagonal r y) ≤ diagonal r (y+1) := by
  rw [← endPoint_diagonal hr]
  exact H_lower hr hy

theorem H_level {r : ℕ} (hr : 2 ≤ r) (y : ℕ) :
    diagonal (r-1) y ≤ diagonal r y := by
  rw [← endPoint_diagonal hr]
  exact endPoint_level hr le_rfl (by omega) y

theorem H_level_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (y : ℕ) :
    diagonal i y ≤ diagonal j y := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    exact ih.trans (H_level (r := j+1) (by omega) y)

theorem H_iter_lower {i j y : ℕ} (hi : 1 ≤ i) (hij : i < j) (hy : 1 ≤ y) :
    (diagonal i)^[y+1] y ≤ diagonal j y := by
  have he : endPoint (i+1) 1 = diagonal i :=
    funext fun x => endPoint_diagonal (r := i+1) (by omega) x
  have step := endPoint_step (r := i+1) (k := 1) (by omega) le_rfl y
  rw [he] at step
  exact step.trans ((endPoint_level (r := i+1) (i := 2) (j := y+1)
    (by omega) (by omega) (by omega) y).trans
    (H_level_mono (i := i+1) (j := j) (by omega) hij y))

theorem H_from_ff {r y : ℕ} (hr : 2 ≤ r) :
    ff (y+1) y ≤ diagonal r y := by
  rw [← endPoint_omega, endPoint_diagonal (by omega : 2 ≤ 2)]
  exact H_level_mono (by omega) (by omega) y

theorem H_dominates {i j y Q : ℕ} (hi : 2 ≤ i) (hij : i < j) (hy : 1 ≤ y)
    (hQ : Q < ff (y+1) y) : diagonal i Q < diagonal j y := by
  have hsmall := hQ.trans_le (H_from_ff hi)
  have he : diagonal i Q < (diagonal i)^[2] y := H_strict hi hsmall
  have hm := iterates_mono (f := diagonal i) (fun u => (H_grow (by omega) u).le)
    y (show 2 ≤ y+1 by omega)
  exact he.trans_le (hm.trans (H_iter_lower (by omega) hij hy))

theorem tower_extract {r a b U : ℕ} (hr : 2 ≤ r) (ha : 1 ≤ a)
    (hA : a ≤ U+1) (hB : b ≤ U) : endPoint r a b ≤ diagonal r U :=
  ((endPoint_strict (r := r) (k := a) (by omega) ha).monotone hB).trans
    (endPoint_level hr ha hA U)

end
end DescentPH
#print axioms DescentPH.endPoint_diagonal
#print axioms DescentPH.H_previous
#print axioms DescentPH.H_level
#print axioms DescentPH.H_iter_lower
#print axioms DescentPH.H_dominates
#print axioms DescentPH.tower_extract
