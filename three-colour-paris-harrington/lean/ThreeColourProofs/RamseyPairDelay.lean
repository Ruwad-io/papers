import ThreeColourProofs.RamseyPairRun

/-! Move the exponents e to e+1 in order to leave the bottom
coefficient available for an arbitrary finite countdown. -/
namespace GPalette.Pair
open DescentPH GCut Finset
noncomputable section
open scoped Classical

variable {h k i j x y l p : ℕ}

def up (e : family (h+1) k) := plus e 1

theorem up_strict : StrictMono (@up h k) := by
  intro a b hab
  obtain ⟨i,hi,hu⟩ := greater_iff.mp hab
  exact greater_iff.mpr ⟨i,fun j hj => by simp [up,plus,hi j hj],
    by simpa [up,plus] using hu⟩

theorem up_pos (e : family (h+1) k) : nilCNF (h+1) k < up e :=
  (nil_le _).trans_lt (drop_last e _)

def shift (a : family (h+2) k) : family (h+2) k :=
  toColex (Finsupp.mapDomain up (coeff a))

theorem shift_apply (a : family (h+2) k) (i : family (h+1) k) :
    coeff (shift a) (up i) = coeff a i :=
  Finsupp.mapDomain_apply' Set.univ (coeff a) (Set.subset_univ _) up_strict.injective.injOn
    (Set.mem_univ _)

theorem shift_off (a : family (h+2) k) (i : family (h+1) k) (hi : i ∉ Set.range up) :
    coeff (shift a) i = 0 := Finsupp.mapDomain_of_notMem_range _ _ hi

theorem weight_shift (a : family (h+2) k) : weight (shift a) ≤ weight a + 1 := by
  have he : total (shift a) = total a := by
    exact Finsupp.sum_mapDomain_index (h := fun _ n => n) (by simp) (by simp)
  have hs : subcost (shift a) ≤ subcost a + 1 := by
    apply Finset.sup_le
    intro i hi
    have hu : i ∈ Set.range up := by
      by_contra hn
      exact Finsupp.mem_support_iff.mp hi (shift_off _ _ hn)
    obtain ⟨e,rfl⟩ := hu
    have hv : e ∈ (coeff a).support := by
      rw [Finsupp.mem_support_iff,← shift_apply]
      exact Finsupp.mem_support_iff.mp hi
    exact (weight_plus _ _).trans (Nat.add_le_add_right (subcost_le _ hv) _)
  rw [weigh,weigh a,he]
  omega

def delay (a : family (h+2) k) (n : ℕ) := plus (shift a) n

theorem weight_delay (a : family (h+2) k) (n : ℕ) :
    weight (delay a n) ≤ weight a+1+n :=
  (weight_plus (shift a) n).trans (Nat.add_le_add_right (weight_shift a) _)

theorem delay_same (a : family (h+2) k) (hij : i < j) : delay a i < delay a j :=
  greater_iff.mpr ⟨nilCNF (h+1) k,fun _ hz => by simp [delay,plus,hz.ne'],
    by simpa [delay,plus] using hij⟩

theorem delay_drop {a b : family (h+2) k} (hab : a < b) (i j : ℕ) :
    delay a i < delay b j := by
  obtain ⟨e,he,hlt⟩ := greater_iff.mp hab
  have h := up_pos e
  apply greater_iff.mpr
  refine ⟨up e,fun z hz => ?_,by simpa [delay,plus,h.ne',shift_apply] using hlt⟩
  have hn := (h.trans hz).ne'
  by_cases hu : z ∈ Set.range up
  · obtain ⟨w,rfl⟩ := hu
    simp [delay,plus,hn,shift_apply,he _ (up_strict.lt_iff_lt.mp hz)]
  simp [delay,plus,hn,shift_off _ _ hu]

end
#print axioms weight_delay
#print axioms delay_drop
end GPalette.Pair
