import ThreeColourProofs.RelBoundStrategy

/-!
The top depends only on the height l. A power plus two has at most two exponents and
coefficients at most three, even if the main exponent is zero. The budget is not dilated.
-/
namespace GCut.Rel
open DescentPH
noncomputable section

variable {h k m l r : ℕ} {a : family 0 k} {Γ Δ : Seq} {g : Seed}

theorem norm_power_two {e : family h k} (hm : 4 ≤ m) (he : norm e ≤ m) :
    norm (plus (power e) 2) ≤ m := by
  let A := plus (power e) 2
  have hs : (coeff A).support ⊆ ({e,nilCNF h k} : Finset _) := by
    intro i hi
    by_contra hn
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    exact (Finsupp.mem_support_iff.mp hi) (by simp [A,plus,power,Ne.symm hn.1,Ne.symm hn.2])
  apply DescentPH.norm_le
  · have hp := Finset.card_insert_le e ({nilCNF h k} : Finset _)
    rw [Finset.card_singleton] at hp
    exact (Finset.card_le_card hs).trans (hp.trans (by omega))
  · intro i
    simp only [plus,power,coeff_app,coeff_nil,zero_add,add_apply,Finsupp.single_apply]
    split_ifs <;> omega
  · intro i hi
    rcases Finset.mem_insert.mp (hs hi) with rfl|hi'
    · exact he
    rw [Finset.mem_singleton.mp hi']
    cases h with
    | zero => exact Nat.zero_le _
    | succ _ => simp

theorem norm_peak (hm : 4 ≤ m) (ha : norm a ≤ m) (j : ℕ) :
    norm (peak a j) ≤ m := by
  induction j with
  | zero => exact ha
  | succ j ih => exact pow_norm ih (by omega)

theorem ceiling (p : D 1 m (peak (ofNatK l (show l < l+2 by omega)) (r+1)) Γ)
    (hl : l ≤ m) (hs : Simple Δ) (side : Sides g m Γ Δ) :
    Solved Δ (g.endPoint (r+2) (l+1) m) := by
  let a := ofNatK l (show l < l+2 by omega)
  have he : a < tower 0 (l+1) := show l < l+1 by omega
  have hlt : plus (peak a (r+1)) 2 < tower (r+1) (l+1) := by
    rw [← peak_tower]
    exact gap_at_power (peak_strict he r) 2
  have hn := norm_power_two p.lower (norm_peak (a := a) p.lower hl r)
  exact (strategic p hs side).mono (g.bound (reach_small hlt.le hn))

end
end GCut.Rel
#print axioms GCut.Rel.norm_power_two
#print axioms GCut.Rel.ceiling
