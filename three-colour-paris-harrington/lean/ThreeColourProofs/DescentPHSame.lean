import ThreeColourProofs.DescentPHFast
/-! Fast hierarchy values are independent of the ambient bound on finite
exponents.  This uses only the common Cantor notation, not an external
ordinal interpretation. -/
namespace DescentPH
noncomputable section

variable {h k l : ℕ}

inductive Same : {h : ℕ} → family h k → family h l → Prop
  | finite {a : family 0 k} {b : family 0 l} (eq : bottom a = bottom b) : Same a b
  | empty {h : ℕ} : Same (nilCNF (h+1) k) (nilCNF (h+1) l)
  | last {h : ℕ} {r : family (h+1) k} {s : family (h+1) l}
      {a : family h k} {b : family h l} (hr : high r a) (hs : high s b)
      (rs : Same r s) (ab : Same a b) :
      Same (appendTerm r a 1) (appendTerm s b 1)

theorem Same.many {r : family (h+1) k} {s : family (h+1) l}
    {a : family h k} {b : family h l} (hr : high r a) (hs : high s b)
    (rs : Same r s) (ab : Same a b) (n : ℕ) :
    Same (appendTerm r a n) (appendTerm s b n) := by
  induction n with
  | zero => simpa only [append_zero] using rs
  | succ n ih =>
    rw [append_succ r a n, append_succ s b n]
    exact .last (hr.append n) (hs.append n) ih ab

def SameStep : Option (family h k × Bool) → Option (family h l × Bool) → Prop
  | none, none => True
  | some (a,p), some (b,q) => p = q ∧ Same a b
  | _, _ => False

theorem Same.step_match {a : family h k} {b : family h l} (ab : Same a b) (x : ℕ) :
    SameStep (step a x) (step b x) := by
  induction ab with
  | finite eq =>
    rw [step, step]
    split <;> split
    · exact ⟨rfl, .finite (congrArg (fun t => t-1) eq)⟩
    · omega
    · omega
    · trivial
  | empty =>
    rw [step, step]
    simp [SameStep]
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

theorem Same.fast_eq {a : family h k} {b : family h l} (ab : Same a b) :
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

/-- The internal copy of T_h(k) in the system with upper bound k+1. -/
def tower : (h k : ℕ) → family h (k+1)
  | 0, k => (⟨k, by omega⟩ : Fin (max (k+1) 1))
  | h+1, k => appendTerm (nilCNF (h+1) (k+1)) (tower h k) 1

theorem tower_first (h k x : ℕ) (hk : 1 ≤ k) :
    ∃ b, step (tower h k) x = some (b, (topStep h k x).2) ∧
      Same b (topStep h k x).1 := by
  induction h with
  | zero =>
    rw [step]
    split
    · exact ⟨_,rfl,.finite rfl⟩
    next hc =>
      change ¬0 < k at hc
      omega
  | succ h ih =>
    obtain ⟨b, hb, hs⟩ := ih
    rw [tower, step_app (high_nil _), hb, advance, topStep]
    exact ⟨_,rfl,.many (high_nil _) (high_nil _) .empty hs _⟩

theorem tower_endPoint (h k x : ℕ) (hk : 1 ≤ k) :
    fast (tower h k) x = endPoint (h+1) k x := by
  obtain ⟨b, hb, hs⟩ := tower_first h k x hk
  rw [fast_step hb, hs.fast_eq, endPoint]

end
end DescentPH
#print axioms DescentPH.tower_endPoint
