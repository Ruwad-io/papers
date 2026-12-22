import ThreeColourProofs.RamseyMixCycles

/-!
The final floor is U^[n−5](G(m)), with G = F_{ω_r+1} and U(x) = F_{ω_r+x+1}(x). The two
additional applications of H remain available for the bound given by the extraction.
-/
namespace GPalette.Mix
open Finset DescentPH
noncomputable section
variable {n m c p N x z : ℕ}

def cyclesFloor (n m : ℕ) := (limitLevel n)^[n-5] (nextLevel n m)

theorem reaches_iterates (hn : 10 ≤ n) (hm : n+1 ≤ m)
    (hz : Reaches n (n-2) 2 (m+4) z (start n m))
    (hc : 3 ≤ c) (h : PH c m n N) : H (n-2) (H (n-2) z) < N := by
  obtain ⟨L,hL,hgap,hg⟩ := hz
  obtain ⟨g,hg⟩ := shift_start (by omega) hg
  have h₁ := avoid_lift (a := 1) (b := m+4) (j := 1) (by omega : 3 ≤ n-1)
    (weight_mono n m) (.inr (by rw [weight]; omega)) hg
  have h₀ := avoid_lift (a := 0) (b := 1) (j := 0) (by omega : 3 ≤ n)
    (weight_mono n m) (.inl (by omega)) h₁
  have he : Outer (weight n m) L m n (liftBit 1 (liftBit (m+4) g)) := by
    intro S hs hi hw
    apply h₀ S _ (hm.trans hi) hw
    exact fun _ hx => mem_Ico.mpr ⟨Nat.zero_le _,mem_range.mp (hs hx)⟩
  rw [← Nat.sub_add_cancel (by omega : 2 ≤ L)] at he
  exact hgap.trans_lt (weighted_iterates hn hm he hc h)

theorem cycles_iterates (hn : 10 ≤ n) (hm : n+1 ≤ m)
    (hc : 3 ≤ c) (h : PH c m n N) :
    H (n-2) (H (n-2) (cyclesFloor n m)) < N := by
  have hh : m ≤ nextLevel n m := H_iterate_ge ..
  have he : start n m (m+4) = H (n-2) (nextLevel n m) :=
    Function.iterate_succ_apply' (H (n-2)) (m+1) m
  have hb := four_times (by omega : 2 ≤ n-2) (by omega : 4 ≤ nextLevel n m)
  apply reaches_iterates hn hm _ hc h
  rw [cyclesFloor, show n-5=n-6+1 by omega]
  exact cycles hn hm (start_scale hn hm) hh (by rwa [he]) (by omega) (by omega) (by omega)

theorem cycles_floor (hn : 10 ≤ n) (hm : n+1 ≤ m) (hc : 3 ≤ c) :
    Floor c n m (cyclesFloor n m) :=
  ⟨(H_iterate_ge (n-2) (m+1) m).trans
    (iter_ge (F := limitLevel n) (fun _ => level_ge ..) ..),
    fun _ h => cycles_iterates hn hm hc h⟩

theorem Z_cycles (hn : 10 ≤ n) (hm : n+1 ≤ m) (hc : 3 ≤ c)
    (hp : ZProof c n m p) : cyclesFloor n m < p :=
  (cycles_floor hn hm hc).cost hn hm hp

theorem cycles_price {P : ℕ → ℕ → ℕ → Prop} {J : ℕ → ℕ}
    (hc : 3 ≤ c) (hP : Extracts c P) (hJ : Envelope J) :
    ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n+1, ∀ p, P n m p →
      ∀ u ≤ cyclesFloor n m, J u < p := by
  obtain ⟨k,hk⟩ := floor_price hP hJ
  exact ⟨k+10,fun n hn m hm p hp => hk n (by omega) m hm p hp _
    (cycles_floor (by omega) hm hc)⟩

theorem Z_cycles_price {J : ℕ → ℕ} (hc : 3 ≤ c) (hJ : Envelope J) :
    ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n+1, ∀ p, ZProof c n m p →
      ∀ u ≤ cyclesFloor n m, J u < p :=
  cycles_price hc (Z_extracts c) hJ

end
end GPalette.Mix
#print axioms GPalette.Mix.cycles_iterates
#print axioms GPalette.Mix.Z_cycles
#print axioms GPalette.Mix.cycles_price
#print axioms GPalette.Mix.Z_cycles_price
