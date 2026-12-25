import ThreeColourProofs.RamseyPairUniformPlain

/-! A closed input can be supplied within the height of the tower's
own proof. Only depth-one terms are used. -/
namespace GCut.Syntax.Rise
open DescentPH Uniform
noncomputable section

variable {d k t x : ℕ}

theorem top_input :
    ∃ C, ∀ {d : ℕ}, 2 ≤ d → ∀ {k : ℕ}, 1 ≤ k → ∀ t,
      t+1 ≤ 2^(5*d+2*k) →
      Z d 1 (C+5*d+2*k+Nat.clog 2 (k+1))
        [need (fun _ : Env 0 => endPoint d k t)] := by
  obtain ⟨C,hC⟩ := uniform_tower_absolute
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

theorem need_sentence {P : ℕ → Prop} (d : ℕ) (h : ∀ i ≥ x, P i) :
    U d 2 [(need (fun _ : Env 0 => x)).dual,sentence P] := by
  let R : Env 1 → Prop := fun ρ => ¬ x ≤ ρ 0
  let S : Env 2 → Prop := fun ρ => P (ρ 0)
  apply U.all (B := .atom R) (.head _) (Ξ := [.atom R,(sentence P).weaken])
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  let A := (.atom S : Formula 2).inst (.var 0)
  apply U.ex (B := .atom S) (.var 0) (by simp [Term.depth]) (.tail _ (.head _)) (Δ := [A,.atom R])
  · simp [List.cons_subset,A]
  unfold A
  rw [inst_reindex,Formula.reindex]
  apply Z.ax
  intro ρ
  by_cases hx : x ≤ ρ 0
  · exact ⟨_,.head _,by simpa [S,Term.eval] using h _ hx⟩
  · exact ⟨_,.tail _ (.head _),hx⟩

theorem top_sentence :
    ∃ C, ∀ {d : ℕ}, 2 ≤ d → ∀ {k : ℕ}, 1 ≤ k → ∀ t,
      t+1 ≤ 2^(5*d+2*k) → ∀ P : ℕ → Prop, (∀ i ≥ endPoint d k t, P i) →
      Z d 1 (C+5*d+2*k+Nat.clog 2 (k+1)) [sentence P] := by
  obtain ⟨C,hC⟩ := top_input
  refine ⟨C+1,?_⟩
  intro d hd k hk t ht P h
  let X : Amount 0 := fun _ => endPoint d k t
  refine U.up (U.cut (by omega : 1 ≤ d) (need_pos X) ?_ (List.Subset.refl _)
    (hC hd hk t ht) (need_sentence _ h)) (by omega)
  simp [List.cons_subset,X]

end
#print axioms top_input
#print axioms top_sentence
end GCut.Syntax.Rise
