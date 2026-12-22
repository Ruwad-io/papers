import ThreeColourProofs.DescentPHReach
import ThreeColourProofs.DescentPHHardy
/-! Tower comparisons required by the interval construction.  They use
only fixed-index descents, never unrestricted monotonicity in ordinals. -/
namespace DescentPH
noncomputable section

variable {h k x : ℕ}

theorem nil_step (h k x : ℕ) : step (nilCNF h k) x = none := by
  cases h with
  | zero =>
    rw [step]
    simp [bottom, nilCNF]
  | succ h =>
    rw [step]
    simp

theorem finite_fast (n : ℕ) :
    fast (appendTerm (nilCNF (h+1) k) (nilCNF h k) n) = ff n := by
  induction n with
  | zero =>
    rw [append_zero]
    funext y
    exact fast_zero (nil_step _ _ _)
  | succ n ih =>
    rw [append_succ _ _ n]
    funext y
    have H := step_app ((high_nil (nilCNF h k)).append n) y
    rw [nil_step, advance] at H
    rw [fast_succ H, ih, ff_succ]

theorem endPoint_omega (y : ℕ) : endPoint 2 1 y = ff (y+1) y := by
  change fast (appendTerm (nilCNF 1 1) (nilCNF 0 1) (y+1)) y = _
  rw [finite_fast]

theorem endPoint_grow {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (y : ℕ) :
    y < endPoint r k y := by
  cases r with
  | zero => omega
  | succ h =>
    rw [← tower_endPoint h k y hk]
    exact fast_grow _ _

private theorem finite_predecessor (a : family 0 k) (ha : 0 < bottom a) (x : ℕ) :
    ∃ b, Reach x a b ∧ step b x = some (nilCNF 0 k, true) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    let b : family 0 k := (⟨bottom a-1, by
      have hb : bottom a < max k 1 := (a : Fin (max k 1)).isLt
      omega⟩ : Fin (max k 1))
    have st : step a x = some (b,true) := by
      rw [step]
      split
      · rfl
      · omega
    by_cases hz : 0 < bottom b
    · obtain ⟨c,hc,hc'⟩ := ih _ (step_lt st) hz
      exact ⟨c,.before st hc,hc'⟩
    · have eq : b = nilCNF 0 k := by
        apply bottom_inj
        change bottom b = 0
        omega
      exact ⟨a,.stay,by rw [st, eq]⟩

private theorem tower_predecessor (h k x : ℕ) (hk : 1 ≤ k) :
    ∃ b, Reach x (tower h k) b ∧ step b x = some (nilCNF h (k+1),true) := by
  cases h with
  | zero => exact finite_predecessor (tower 0 k) hk x
  | succ h => exact Reach.pred x _ _ (high_nil (tower h k))

theorem tower_omega (h k x : ℕ) (hk : 1 ≤ k) :
    ff (x+1) x ≤ fast (tower (h+1) k) x := by
  obtain ⟨b,hb,hb'⟩ := tower_predecessor h k x hk
  have H := step_app (high_nil b) x
  rw [hb', advance] at H
  refine le_trans ?_ hb.lift.bound
  unfold power
  rw [fast_limit H, finite_fast]
  exact le_rfl

/-- After taking the initial step from T_{h+1}(k+1), descend to the
successor of T_{h+1}(k), at fixed input x. -/
theorem tower_descent (h k x : ℕ) (hx : 1 ≤ x) :
    ∃ b, Reach x (topStep (h+1) (k+1) x).1 b ∧
          step b x = some (tower (h+1) k,true) := by
  induction h with
  | zero => exact Reach.extra hx (tower 0 k)
  | succ h ih =>
    obtain ⟨a,ha,ha'⟩ := ih
    obtain ⟨b,hb,hb'⟩ := Reach.extra hx (tower (h+1) k)
    have H := step_app (high_nil a) x
    rw [ha', advance] at H
    refine ⟨b, ?_, hb'⟩
    exact ha.lift.seq (.before H hb)

theorem endPoint_extra {r y : ℕ} (hr : 2 ≤ r) (hy : 1 ≤ y) :
    ff (endPoint r (y+1) y+1) (endPoint r (y+1) y) ≤ endPoint r (y+2) y := by
  obtain ⟨h, rfl⟩ : ∃ h, r = h+2 := ⟨r-2, by omega⟩
  let X := endPoint (h+2) (y+1) y
  let a := tower (h+1) (y+1)
  obtain ⟨b,hb,hb'⟩ := tower_descent h (y+1) y hy
  calc
    ff (X+1) X ≤ fast a X := tower_omega h (y+1) X (by omega)
    _ = (fast a)^[2] y := by
      have H : X = fast a y := (tower_endPoint _ _ _ (by omega)).symm
      rw [H]
      rfl
    _ ≤ (fast a)^[y+1] y := fast_count a y (by omega)
    _ = fast b y := (fast_succ hb').symm
    _ ≤ fast (topStep (h+1) (y+2) y).1 y := hb.bound
    _ = endPoint (h+2) (y+2) y := rfl

end
end DescentPH
#print axioms DescentPH.endPoint_omega
#print axioms DescentPH.endPoint_grow
#print axioms DescentPH.endPoint_extra
