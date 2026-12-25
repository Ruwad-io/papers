import ThreeColourProofs.PHLearning
import ThreeColourProofs.PHGrantThreshold

/-! No amount of parallel admission can replace the missing sequential depth. -/
namespace GCut.Syntax
open DescentPH
noncomputable section

variable {r m b j l t : ℕ} {P : ℕ → Prop} {L : List Rule} {A : Set Rule}

theorem Z.serve_grade (p : Z r t l (grant P L)) (hr : 2 ≤ r)
    (hm : 4 ≤ m) (hl : l ≤ m) (ht : t ≤ m) (hL : ∀ Q ∈ L, Grade r m Q) :
    ∃ i ≤ rangeLimit r m, P i := by
  obtain ⟨h,rfl⟩ : ∃ h, r = h+2 := ⟨r-2,by omega⟩
  have side : Sides (reserve m (h+1)) (rangeLimit (h+2) m) m
      (insert (stmt P) (debts L)) (insert (ask P) ∅) := by
    intro A hA
    rcases Set.mem_insert_iff.mp hA with rfl|⟨Q,hQ,rfl⟩
    · exact .inl (Set.mem_insert _ _)
    · exact .inr ((hL Q hQ).refute hm _ le_rfl)
  have hs : Simple ∅ := by intro A hA; cases hA
  have H := (p.grant_eval hm ht).strategic hl (hs.add (.ask P)) side
  exact H.question.resolve_right (by simp [Solved])

theorem policy_ceiling (hr : 2 ≤ r) (hm : 4 ≤ m) (hb : b ≤ m)
    (B : ℕ → Set Rule) (init : ∀ Q ∈ B 0, Grade r m Q)
    (step : ∀ i, B (i+1) ⊆ next r b (B i)) (hL : ∀ Q ∈ L, Q ∈ B j)
    (p : Z r t l (grant P L)) (hl : l ≤ m+j) (ht : t ≤ m+j) :
    ∃ i ≤ rangeLimit r (m+j), P i :=
  p.serve_grade hr (by omega) hl ht (fun _ h => policy_bound hr hm hb B init step (hL _ h))

end
end GCut.Syntax

namespace GPalette
open GCut.Syntax DescentPH
noncomputable section

variable {c n m M b t l j : ℕ} {P : ℕ → Prop} {L : List Rule}

theorem serial_depth (hn : 10 ≤ n) (hm : n+1 ≤ m) (hc : 3 ≤ c)
    (hM : 4 ≤ M) (hb : b ≤ M) (B : ℕ → Set Rule)
    (init : ∀ Q ∈ B 0, Grade (n-2) M Q)
    (step : ∀ i, B (i+1) ⊆ GCut.Syntax.next (n-2) b (B i))
    (hL : ∀ Q ∈ L, Q ∈ B j) (p : Z (n-2) t l (grant P L))
    (hl : l ≤ M+j) (ht : t ≤ M+j) (out : ∀ i, P i → ∃ N ≤ i, PH c m n N) :
    v n m < M+j := by
  have hr : 2 ≤ n-2 := by omega
  by_contra! hsmall
  obtain ⟨i,hi,hP⟩ := policy_ceiling hr hM hb B init step hL p hl ht
  obtain ⟨N,hN,h⟩ := out i hP
  exact (grant_shortfall hn hm hc h).not_ge ((hN.trans hi).trans
    ((H_strict hr).monotone (by omega : 8*(M+j) ≤ 8*v n m)))

theorem depth_or_rank (hn : 10 ≤ n) (hm : n+1 ≤ m) (hc : 3 ≤ c)
    (hM : 4 ≤ M) (B : ℕ → Set Rule)
    (init : ∀ Q ∈ B 0, Grade (n-2) M Q)
    (step : ∀ i, B (i+1) ⊆ GCut.Syntax.next (n-2) M (B i))
    (hL : ∀ Q ∈ L, Q ∈ B j) (p : Z (n-2) t l (grant (PH c m n) L))
    (hl : l ≤ M) (ht : t ≤ M) :
    (H (n-2))^[n-6] m < M+j ∧
    Z (n-2) m 3 (grant (PH c m n) [ramseyLaw c n]) :=
  ⟨serial_depth hn hm hc hM le_rfl B init step hL p (by omega) (by omega)
    (fun i h => ⟨i,le_rfl,h⟩),grant_specialize (List.mem_singleton_self _)⟩

end
end GPalette
#print axioms GCut.Syntax.policy_ceiling
#print axioms GPalette.serial_depth
#print axioms GPalette.depth_or_rank
