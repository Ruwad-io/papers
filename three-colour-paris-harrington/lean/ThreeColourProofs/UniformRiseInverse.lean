import ThreeColourProofs.UniformRiseControl
import ThreeColourProofs.PHBudget

/-!
In the layer of polynomials in ω, a term of the fundamental sequence of a limit determines both
the limit and the index of the sequence. The multiplicity of the last monomial is this index
plus one.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section

open scoped Classical
variable {k i j : ℕ} {a b c : family 1 k}

theorem split_limit (h : step a i = some (c,false)) :
    ∃ (r : family 1 k) (s t : family 0 k), high r s ∧ t < s ∧ bottom s = bottom t+1 ∧
      a = appendTerm r s 1 ∧ c = appendTerm r t (i+1) := by
  have hn : a ≠ nilCNF 1 k := by
    intro hz
    rw [hz,nil_step] at h
    contradiction
  obtain ⟨r,s,hs,rfl⟩ := unappend a hn
  rw [step_app hs,step] at h
  split at h
  next ht =>
    let t : family 0 k := (⟨bottom s-1,by
      have : bottom s < max k 1 := (s : Fin (max k 1)).isLt
      omega⟩ : Fin (max k 1))
    have hh : bottom s = bottom t+1 := (Nat.sub_add_cancel ht).symm
    change some (appendTerm r t (i+1),false) = some (c,false) at h
    exact ⟨r,s,t,hs,show bottom s-1 < bottom s by omega,hh,rfl,
      (Prod.mk.inj (Option.some.inj h)).1.symm⟩
  · simp [advance] at h

theorem limit_unique (ha : step a i = some (c,false)) (hb : step b j = some (c,false)) :
    i = j ∧ a = b := by
  obtain ⟨r,s,t,hr,ht,hs,rfl,hc⟩ := split_limit ha
  obtain ⟨R,S,T,hR,hT,hS,rfl,hC⟩ := split_limit hb
  have eq := hc.symm.trans hC
  have h₀ := eq
  rw [append_succ _ _ i, append_succ _ _ j] at h₀
  obtain ⟨_,rfl⟩ := peel_unique ((hr.lower ht).append i) ((hR.lower hT).append j) h₀
  have hij := congrArg (fun u => coeff u t) eq
  simp [hr t ht,hR t hT] at hij
  subst j
  have hrR : r = R := coeff_inj (add_right_cancel
    (show coeff r + Finsupp.single t (i+1) = coeff R + Finsupp.single t (i+1) from
      congrArg coeff eq))
  have hsS := bottom_inj (hs.trans hS.symm)
  exact ⟨rfl,by rw [hrR,hsS]⟩

theorem app_one (r : family 1 k) (s : family 0 k) :
    norm (appendTerm r s 1) ≤ max (norm r+1) (norm s) := by
  have su : (coeff (appendTerm r s 1)).support ⊆ insert s (coeff r).support := by
    intro i hi
    by_cases h : i = s
    · simp [h]
    · rw [Finsupp.mem_support_iff] at hi
      have hn : coeff r i ≠ 0 := by simpa [h] using hi
      exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr hn)
  apply norm_le
  · exact (Finset.card_le_card su).trans ((Finset.card_insert_le _ _).trans
      ((Nat.succ_le_succ (card_le_norm r)).trans (le_max_left ..)))
  · intro i
    have := coeff_le_norm r i
    by_cases h : i = s
    · simp [h] at *
      omega
    · simp [h]
      omega
  · intro i hi
    rcases Finset.mem_insert.mp (su hi) with rfl|hs
    · exact le_max_right ..
    · have := subnorm _ hs
      omega

def parent (c : family 1 k) : family 1 k :=
  if h : ∃ a : family 1 k, ∃ i, step a i = some (c,false) then h.choose else c

theorem parent_of (ha : step a i = some (c,false)) : parent c = a := by
  have h : ∃ b : family 1 k, ∃ j, step b j = some (c,false) := ⟨a,i,ha⟩
  rw [parent,dite_eq_left h]
  obtain ⟨j,hj⟩ := h.choose_spec
  exact (limit_unique hj ha).2

theorem parent_ge (c : family 1 k) : c ≤ parent c := by
  rw [parent]
  split
  next h =>
    obtain ⟨_,hj⟩ := h.choose_spec
    exact (step_lt hj).le
  · exact le_rfl

theorem parent_norm (c : family 1 k) : norm (parent c) ≤ norm c+1 := by
  rw [parent]
  split
  next h =>
    obtain ⟨j,hj⟩ := h.choose_spec
    obtain ⟨r,s,t,_,_,he,ha,hc⟩ := split_limit hj
    have hr : norm r ≤ norm c := by rw [hc]; exact app_norm_ge ..
    have ht : norm t ≤ norm c := by rw [hc,append_succ _ _ j]; exact e_norm_ge ..
    rw [ha]
    apply (app_one _ _).trans
    change norm s = norm t+1 at he
    omega
  · omega

end
#print axioms limit_unique
#print axioms parent_of
#print axioms parent_norm
end GCut.Syntax.Rise.Uniform
