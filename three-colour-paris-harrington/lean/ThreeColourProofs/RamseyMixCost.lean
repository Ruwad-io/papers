import ThreeColourProofs.RamseyMixStages

/-!
The cost follows for every floor above m that leaves two applications of H for the extraction.
The floor may depend on n and m.
-/
namespace GPalette.Mix
open DescentPH
noncomputable section
variable {n m c p x t : ℕ}

def Floor (c n m z : ℕ) : Prop :=
  m ≤ z ∧ ∀ N, PH c m n N → H (n-2) (H (n-2) z) < N

theorem Floor.cost {z : ℕ} (h : Floor c n m z) (hn : 10 ≤ n) (hm : n+1 ≤ m)
    (hp : ZProof c n m p) : z < p := by
  by_contra! hsmall
  have hv := h.1
  obtain ⟨N,hN,hcst⟩ := Z_cap hp (by omega) (by omega : 4 ≤ z) hsmall
  exact (h.2 _ hN).not_ge (hcst.trans
    ((H_strict (by omega : 2 ≤ n-2)).monotone (four_times (by omega) (by omega))))

theorem floor_price {P : ℕ → ℕ → ℕ → Prop} {J : ℕ → ℕ}
    (hP : Extracts c P) (hJ : Envelope J) :
    ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n+1, ∀ p, P n m p →
      ∀ z, Floor c n m z → ∀ u ≤ z, J u < p := by
  obtain ⟨q,hq,hw⟩ := hP
  obtain ⟨k,hk⟩ := absorb hJ hq
  refine ⟨k+10,?_⟩
  intro n hn m hm p h z hz u hu
  obtain ⟨w,hy,hJw,hqw⟩ := hk (n-2) (by omega) z (by have := hz.1; omega) u hu
  by_contra! hsmall
  obtain ⟨N,hN,hcost⟩ := hw n m p w (by omega) hm (hz.1.trans hy) (hsmall.trans hJw) h
  exact (H_strict (by omega : 2 ≤ n-2) hqw).not_ge ((hz.2 N hN).le.trans hcost)

theorem level_ge (n t x : ℕ) : x ≤ level n t x := by
  induction t generalizing x with
  | zero => exact H_ge ..
  | succ t ih => exact iter_ge ih x (x+1)

theorem steps_floor (hn : 10 ≤ n) (hm : n+1 ≤ m) (hx : m ≤ x)
    (hsize : 2*x+5 < (H (n-2))^[m+2] m) (ht : 2+t ≤ (H (n-2))^[m+2] m)
    (hc : 3 ≤ c) : Floor c n m (level n t x) :=
  ⟨hx.trans (level_ge ..), fun _ h => steps_iterates hn hm hx hsize ht hc h⟩

theorem limit_floor (hn : 10 ≤ n) (hm : n+1 ≤ m) (hc : 3 ≤ c) :
    Floor c n m (limitLevel n (nextLevel n m)) :=
  ⟨(H_iterate_ge (n-2) (m+1) m).trans (level_ge ..), fun _ h => limit_iterates hn hm hc h⟩

theorem Z_limit (hn : 10 ≤ n) (hm : n+1 ≤ m) (hc : 3 ≤ c)
    (hp : ZProof c n m p) : limitLevel n (nextLevel n m) < p :=
  (limit_floor hn hm hc).cost hn hm hp

theorem Z_limit_price {J : ℕ → ℕ} (hc : 3 ≤ c) (hJ : Envelope J) :
    ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n+1, ∀ p, ZProof c n m p →
      ∀ u ≤ limitLevel n (nextLevel n m), J u < p := by
  obtain ⟨k,hk⟩ := floor_price (Z_extracts c) hJ
  exact ⟨k+10,fun n hn m hm p hp => hk n (by omega) m hm p hp _
    (limit_floor (by omega) hm hc)⟩

end
end GPalette.Mix
#print axioms GPalette.Mix.floor_price
#print axioms GPalette.Mix.Z_limit
#print axioms GPalette.Mix.Z_limit_price
