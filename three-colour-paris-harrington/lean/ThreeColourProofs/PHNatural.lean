import ThreeColourProofs.DescentPHOrdinal

/-! Natural sum on finite-height Cantor forms. -/
namespace GCut
open DescentPH
noncomputable section
variable {h k : ℕ}

def natural (a b : family (h+1) k) : family (h+1) k :=
  toColex (coeff a + coeff b)

@[simp] theorem coeff_natural (a b : family (h+1) k) :
    coeff (natural a b) = coeff a + coeff b := rfl

theorem natural_comm (a b : family (h+1) k) : natural a b = natural b a := by
  apply coeff_inj
  simp only [coeff_natural, add_comm]

theorem natural_left {a b : family (h+1) k} (H : a < b) (c : family (h+1) k) :
    natural a c < natural b c := by
  obtain ⟨e,he,hlt⟩ := greater_iff.mp H
  exact greater_iff.mpr ⟨e,fun d hd => by simp [he d hd],by simpa using hlt⟩

theorem natural_right {a b : family (h+1) k} (H : a < b) (c : family (h+1) k) :
    natural c a < natural c b := by
  rw [natural_comm c a, natural_comm c b]
  exact natural_left H c

theorem natural_ge_left (a b : family (h+1) k) : a ≤ natural a b := by
  apply le_of_not_gt
  intro H
  obtain ⟨e,_,h₁⟩ := greater_iff.mp H
  simp at h₁

theorem natural_ge_right (a b : family (h+1) k) : b ≤ natural a b := by
  rw [natural_comm]
  exact natural_ge_left _ _

theorem natural_norm (a b : family (h+1) k) : norm (natural a b) ≤ norm a + norm b := by
  have hs : (coeff (natural a b)).support ⊆ (coeff a).support ∪ (coeff b).support :=
    Finsupp.support_add
  refine norm_le ?_ ?_ ?_
  · exact (Finset.card_le_card hs).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add (card_le_norm _) (card_le_norm _)))
  · intro i
    exact Nat.add_le_add (coeff_le_norm a i) (coeff_le_norm b i)
  · intro i hi
    rcases Finset.mem_union.mp (hs hi) with H|H
    · exact (subnorm a H).trans (Nat.le_add_right ..)
    · exact (subnorm b H).trans (Nat.le_add_left ..)

end
end GCut
#print axioms GCut.natural_norm
