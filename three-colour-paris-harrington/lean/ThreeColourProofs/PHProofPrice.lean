import ThreeColourProofs.PHExtraction

/-!
Cost of any proof relation for which the extraction estimate is justified.
The quantified relation is an explicit hypothesis, not a coding of PA.
-/
namespace GPalette
open DescentPH
noncomputable section

/-- Bookkeeping for a fixed number of colours. P n m p asserts that p certifies
    existence of a Paris–Harrington witness for the indicated arity and size.
    The code p may be replaced by a cost with the same extraction bound. -/
def Extracts (c : ℕ) (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ q, Nat.Primrec q ∧ ∀ n m p w, 7 ≤ n → n+1 ≤ m → m ≤ w → p ≤ w → P n m p →
    ∃ N, PH c m n N ∧ N ≤ H (n-2) (q w)

theorem early_input {p : ℕ → ℕ} (hp : Nat.Primrec p) :
    ∃ k, ∀ r ≥ 2, ∀ x ≥ k, ∀ u ≤ x+2, p u < H r x := by
  obtain ⟨i,hi⟩ := exists_lt_ack_of_nat_primrec hp
  refine ⟨i+2, ?_⟩
  intro r hr x hx u hu
  calc
    p u < ack i u := hi u
    _ ≤ ack i (x+2) := ack_mono_right _ hu
    _ ≤ ack (i+1) (x+1) := ack_succ_right_le_ack_succ_left i (x+1)
    _ ≤ ack (i+2) x := ack_succ_right_le_ack_succ_left (i+1) x
    _ ≤ ff (i+2) x := ack_below _ _ (by omega)
    _ ≤ ff (x+1) x := ff_level (by omega) _
    _ ≤ H r x := H_omega hr _

theorem absorb {J q : ℕ → ℕ} (hJ : Envelope J) (hq : Nat.Primrec q) :
    ∃ k, ∀ r ≥ k, ∀ y ≥ k, ∀ u ≤ y,
     ∃ w, y ≤ w ∧ J u ≤ w ∧ q w < H r y := by
  obtain ⟨t,p,ht,hp,hj⟩ := hJ
  obtain ⟨a,ha⟩ := early_input hp
  obtain ⟨b,hb⟩ := H_pr hq
  refine ⟨a+b+t+4, ?_⟩
  intro r hr y hy u hu
  obtain ⟨x,rfl⟩ : ∃ x, y = x+2 := ⟨y-2,by omega⟩
  have hr' : 2 ≤ r := by omega
  have hx : x+2 ≤ H r (x+1) := H_grow (by omega) _
  refine ⟨H r (x+1),hx,?_,?_⟩
  · calc
      J u ≤ H t (p u) := hj _
      _ ≤ H t (H r x) := (H_strict ht).monotone (ha r hr' x (by omega) u hu).le
      _ ≤ H (r-1) (H r x) := H_rank ht (by omega) _
      _ ≤ H r (x+1) := H_previous hr' (by omega)
  · exact (hb (r-1) (by omega) (H r (x+1)) (by omega)).trans_le
      (H_previous hr' (by omega))

theorem price {c : ℕ} {P : ℕ → ℕ → ℕ → Prop} {J : ℕ → ℕ}
    (hc : 3 ≤ c) (hP : Extracts c P) (hJ : Envelope J) :
    ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n+1, ∀ p, P n m p → ∀ u ≤ v n m, J u < p := by
  obtain ⟨q,hq,hw⟩ := hP
  obtain ⟨k,hk⟩ := absorb hJ hq
  refine ⟨k+7+ramsey 3 4 4,?_⟩
  intro n hn m hm p h u hu
  have hv := v_ge n m
  have hi : StrictMono (H (n-2)) := H_strict (by omega)
  obtain ⟨w,hy,hJw,hqw⟩ := hk (n-2) (by omega) (v n m) (by omega) u hu
  by_contra! hsmall
  obtain ⟨N,hN,hcost⟩ := hw n m p w (by omega) hm (hv.trans hy) (hsmall.trans hJw) h
  have hhigh := double_gap (by omega) hm (by omega) hc hN
  exact (hi hqw).not_ge (hhigh.le.trans hcost)

theorem freund_eight {P : ℕ → ℕ → ℕ → Prop} (hP : Extracts 8 P) :
    ∃ n₀, ∀ n ≥ n₀, ∀ p, P n (n+1) p → H (n-2) (n-3) < p := by
  obtain ⟨k,hk⟩ := price (by decide : 3 ≤ 8) hP (primitive_envelope Nat.Primrec.id)
  refine ⟨k+7,?_⟩
  intro n hn p h
  exact hk n (by omega) (n+1) le_rfl p h _ (v_freund (by omega) le_rfl)

end
end GPalette
#print axioms GPalette.absorb
#print axioms GPalette.price
#print axioms GPalette.freund_eight
