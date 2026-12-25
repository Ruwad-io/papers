import ThreeColourProofs.RamseyUpper

/-!
For the lower bound a weak increase of the first differences can
cost a sum of coefficients. Record that sum on a single branch
of the Cantor tree, at each level taking the most expensive child.
-/
namespace GPalette.Pair
open DescentPH GCut Finset
noncomputable section
open scoped Classical

variable {h k i j x y l p : ℕ}

def total (a : family (h+1) k) : ℕ := (coeff a).sum (fun _ n => n)

def weight : {h k : ℕ} → family h k → ℕ
  | 0, _, _ => 0
  | _+1, _, a => total a + (coeff a).support.sup weight

def subcost (a : family (h+1) k) : ℕ := (coeff a).support.sup weight

theorem weigh (a : family (h+1) k) : weight a = total a + subcost a := by
  rw [weight]; rfl

theorem subcost_le (a : family (h+1) k) {e : family h k} (he : e ∈ (coeff a).support) :
    weight e ≤ subcost a := le_sup he

@[simp] theorem weight_nil (h k : ℕ) : weight (nilCNF h k) = 0 := by
  cases h with
  | zero => rfl
  | succ h => simp [weigh,total,subcost]

theorem total_append (a : family (h+1) k) (e : family h k) (n : ℕ) :
    total (appendTerm a e n) = total a + n := by
  unfold total
  rw [coeff_app,Finsupp.sum_add_index (by simp) (by simp),
    Finsupp.sum_single_index (by simp)]

theorem sub_append_le (a : family (h+1) k) (e : family h k) (n : ℕ) :
    subcost (appendTerm a e n) ≤ max (subcost a) (weight e) := by
  apply Finset.sup_le
  intro i hi
  rw [coeff_app] at hi
  rcases Finset.mem_union.mp (Finsupp.support_add hi) with hi|hi
  · exact (subcost_le a hi).trans (le_max_left ..)
  · have : i = e := mem_singleton.mp (Finsupp.support_single_subset hi)
    exact this ▸ le_max_right _ _

theorem sub_append_one (a : family (h+1) k) (e : family h k) :
    subcost (appendTerm a e 1) = max (subcost a) (weight e) := by
  apply le_antisymm (sub_append_le ..)
  apply max_le
  · apply Finset.sup_le
    intro i hi
    apply subcost_le
    rw [Finsupp.mem_support_iff] at hi ⊢
    rw [coeff_app,add_apply]
    omega
  · apply subcost_le
    simp

theorem weight_append (a : family (h+1) k) (e : family h k) (n : ℕ) :
    weight (appendTerm a e n) ≤ total a+n+max (subcost a) (weight e) := by
  rw [weigh,total_append]
  exact Nat.add_le_add_left (sub_append_le ..) _

theorem weight_one (a : family (h+1) k) (e : family h k) :
    weight (appendTerm a e 1) = total a+1+max (subcost a) (weight e) := by
  rw [weigh,total_append,sub_append_one]

theorem weight_plus (a : family (h+1) k) (n : ℕ) :
    weight (plus a n) ≤ weight a + n := by
  rw [weigh a]
  have hi := weight_append a (nilCNF h k) n
  rw [weight_nil] at hi
  unfold plus
  omega

end
#print axioms weight_plus
#print axioms weight_one
end GPalette.Pair
