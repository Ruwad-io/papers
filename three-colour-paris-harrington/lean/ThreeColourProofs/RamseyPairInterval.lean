import ThreeColourProofs.RamseyPairDelay

/-! Quadratic spacing absorbs the cost of all coefficients along
one branch. The starting index is still linear in x. -/
namespace GPalette.Pair
open DescentPH GCut Finset
noncomputable section
open scoped Classical

variable {h k i j x y l p : ℕ}

def tick (x p i : ℕ) := p+i*(x+i+2)

theorem tick_step (x p i : ℕ) : tick x p (i+1) = tick x p i + x + 2*i + 3 := by
  unfold tick
  ring

theorem tick_strict (x p : ℕ) : StrictMono (tick x p) :=
  strictMono_nat_of_lt_succ (fun i => by rw [tick_step]; omega)

theorem tick_ge (x p i : ℕ) : p+i ≤ tick x p i :=
  Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _

theorem tick_exists (x p y : ℕ) : ∃ i, y < tick x p (i+1) :=
  ⟨y,by have := tick_ge x p (y+1); omega⟩

def row (x p y : ℕ) := Nat.find (tick_exists x p y)

theorem row_upper (x p y : ℕ) : y < tick x p (row x p y+1) :=
  Nat.find_spec (tick_exists x p y)

theorem row_lower (hy : p ≤ y) : tick x p (row x p y) ≤ y := by
  cases h : row x p y with
  | zero => simpa [tick] using hy
  | succ i =>
    have hi : i < Nat.find (tick_exists x p y) := by change i < row x p y; omega
    exact le_of_not_gt (Nat.find_min (tick_exists x p y) hi)

theorem row_mono (x p : ℕ) : Monotone (row x p) :=
  fun _ _ h => Nat.find_min' _ (h.trans_lt (row_upper x p _))

theorem delayed_interval (h k x p : ℕ) (hp : x ≤ p) :
    ∃ a : ℕ → family (h+2) k,
      (∀ y, p ≤ y → y < endPoint (h+2) k x → weight (a y)+p ≤ 2*x+(h+2)+4+y) ∧
      (∀ i j, p ≤ i → i < j → j < endPoint (h+2) k x → a j < a i) := by
  have hw := weight_top (h+1+1) k x
  obtain ⟨n,u,hn,_,hb,hd⟩ := run_weight (run_top (h+1) k x) (x+1+(h+2)) (by omega)
  change endPoint (h+2) k x ≤ x+n at hn
  have below (i : ℕ) (hi : i < endPoint (h+2) k x) : row x p i ≤ n := by
    have := tick_ge x p (n+1)
    exact Nat.find_min' (tick_exists x p i) (show i < tick x p (n+1) by omega)
  let a (y : ℕ) := delay (u (row x p y)) (tick x p (row x p y+1)-1-y)
  refine ⟨a,?_,?_⟩
  · intro y hy he
    let i := row x p y
    have hu := hb i (below _ he)
    have hl : tick x p i ≤ y := row_lower hy
    have hhi : y < tick x p (i+1) := row_upper _ _ _
    have ht := weight_delay (u i) (tick x p (i+1)-1-y)
    change weight (delay (u i) (tick x p (i+1)-1-y))+p ≤ _
    have ht' : tick x p i = p+i*(x+i)+2*i := by unfold tick; ring
    rw [tick_step] at hhi ht ⊢
    omega
  · intro i j _ hij hj
    rcases (row_mono x p hij.le).eq_or_lt with he|hl
    · unfold a
      rw [he]
      have h := row_upper x p j
      apply delay_same
      omega
    have hu (z : ℕ) (hz : row x p i < z) (hz' : z ≤ n) : u z < u (row x p i) := by
      induction z with
      | zero => omega
      | succ z ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hz) with rfl|hs
        · exact hd _ (by omega)
        exact (hd _ (by omega)).trans (ih hs (by omega))
    exact delay_drop (hu _ hl (below j hj)) _ _

end
#print axioms delayed_interval
end GPalette.Pair
