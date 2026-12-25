import ThreeColourProofs.RamseyPairWeight

/-! A successor step cannot increase the weight. A limit step
can increase it by at most the current argument. -/
namespace GPalette.Pair
open DescentPH GCut Finset
noncomputable section
open scoped Classical

variable {h k i j x y l p : ℕ}

theorem weight_step {a b : family h k} {flag : Bool} (hs : step a x = some (b,flag)) :
    weight b + times flag x ≤ weight a + (x+1) := by
  induction h generalizing flag with
  | zero =>
    simp only [weight]
    exact Nat.add_le_add_left (times_le _ _) _
  | succ h ih =>
    by_cases hz : a = nilCNF _ _
    · rw [hz,nil_step] at hs
      contradiction
    obtain ⟨r,e,hr,rfl⟩ := unappend a hz
    rw [step_app hr] at hs
    cases he : step e x with
    | none =>
      rw [he,advance] at hs
      cases hs
      rw [weight_one,weigh b]
      have := times_le true x
      omega
    | some p =>
      obtain ⟨e',f⟩ := p
      rw [he,advance] at hs
      cases hs
      have hh := ih he
      have ht := times_le f x
      have hw := weight_append r e' (times f x)
      rw [weight_one,show times false x = 1 by rfl]
      omega

theorem weight_top (h k x : ℕ) :
    weight (topStep h k x).1 + times (topStep h k x).2 x ≤ x+1+h := by
  induction h with
  | zero => simp [topStep,weight,times]
  | succ h ih =>
    have H := weight_append (nilCNF (h+1) k) (topStep h k x).1 (times (topStep h k x).2 x)
    simp only [show total (nilCNF (h+1) k) = 0 by simp [total],
      show subcost (nilCNF (h+1) k) = 0 by simp [subcost]] at H
    rw [topStep]
    simp only [show times false x = 1 by rfl]
    omega

theorem run_weight {a b : family h k} (H : Run a x b y) (B : ℕ) (ha : weight a ≤ B) :
    ∃ (n : ℕ) (u : ℕ → family h k), y ≤ x+n ∧ u 0 = a ∧
      (∀ i, i ≤ n → weight (u i) ≤ B+i*(x+i)) ∧ (∀ i, i < n → u (i+1) < u i) := by
  induction H generalizing B with
  | stay =>
    refine ⟨0,fun _ => _,by omega,rfl,?_,fun _ hi => by omega⟩
    exact fun _ _ => ha.trans (Nat.le_add_right ..)
  | @before a' b' c' x' y' z' flag st count tail ih =>
    have hc : y' ≤ x'+1 := by cases flag <;> simp_all
    have hh := weight_step st
    have ht := times_pos flag x'
    obtain ⟨n,u,hn,hu0,hb,hd⟩ := ih (B+x') (by omega)
    let w : ℕ → family h k := fun i => Nat.casesOn i a' (fun j => u j)
    refine ⟨n+1,w,by omega,rfl,?_,?_⟩
    · intro i hi
      cases i with
      | zero => simpa [w] using ha
      | succ i =>
        change weight (u i) ≤ B+(i+1)*(x'+(i+1))
        have hu := hb i (by omega)
        have hi' := Nat.mul_le_mul_left i (show y'+i ≤ x'+(i+1) by omega)
        rw [Nat.succ_mul]
        omega
    · intro i hi
      cases i with
      | zero =>
        change u 0 < a'
        rw [hu0]
        exact step_lt st
      | succ i => exact hd i (by omega)

end
#print axioms weight_step
#print axioms run_weight
end GPalette.Pair
