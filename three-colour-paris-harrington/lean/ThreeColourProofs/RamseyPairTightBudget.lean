import ThreeColourProofs.RamseyPairTight
import ThreeColourProofs.RamseyPairBudget

/-! Closed input with the absolute tight price of a tower. -/
namespace GCut.Syntax.Rise
open DescentPH Uniform
noncomputable section

variable {d k t x : ℕ}

theorem top_input_tight :
    ∃ C, ∀ {d : ℕ}, 2 ≤ d → ∀ {k : ℕ}, 1 ≤ k → ∀ t,
      t+1 ≤ 2^(5*d+2*k) →
      Z d 1 (C+5*d+2*k)
        [need (fun _ : Env 0 => endPoint d k t)] := by
  obtain ⟨C,hC⟩ := uniform_tower_tight
  obtain ⟨L,hL⟩ := cheap_absolute Primrec.id
  refine ⟨C+L+6,?_⟩
  intro d hd k hk t ht
  let F : Rate 0 := fun _ => endPoint d k
  let X : Amount 0 := fun _ => t
  let Y : Amount 0 := fun _ => endPoint d k t
  have hX : U d (L+Nat.clog 2 (t+1)) [need X] :=
    hL hd (k := t) X (fun _ _ h => h.1) (by omega)
  have hu : U d 4 [(need X).dual,need Y,(major F).dual] :=
    Uniform.use_result (fun _ _ h => (endPoint_strict (by omega : 1 ≤ d) hk).monotone h)
  have hv : U d (max (L+Nat.clog 2 (t+1)) 4+1) [need Y,(major F).dual] := by
    refine U.cut (by omega : 1 ≤ d) (need_pos X) ?_ (List.Subset.refl _) hX hu
    simp [List.cons_subset]
  have := Nat.clog_le_of_le_pow ht
  refine U.up (U.cut hd (major_neg F) ?_ ?_ hv (hC hd hk)) (by omega)
  · simp [List.cons_subset,Y]
  · simp [List.cons_subset,F]

theorem top_sentence_tight :
    ∃ C, ∀ {d : ℕ}, 2 ≤ d → ∀ {k : ℕ}, 1 ≤ k → ∀ t,
      t+1 ≤ 2^(5*d+2*k) → ∀ P : ℕ → Prop, (∀ i ≥ endPoint d k t, P i) →
      Z d 1 (C+5*d+2*k) [sentence P] := by
  obtain ⟨C,hC⟩ := top_input_tight
  refine ⟨C+1,?_⟩
  intro d hd k hk t ht P h
  let X : Amount 0 := fun _ => endPoint d k t
  refine U.up (U.cut (by omega : 1 ≤ d) (need_pos X) ?_ (List.Subset.refl _)
    (hC hd hk t ht) (need_sentence _ h)) (by omega)
  simp [List.cons_subset,X]

end
#print axioms top_input_tight
#print axioms top_sentence_tight
end GCut.Syntax.Rise

