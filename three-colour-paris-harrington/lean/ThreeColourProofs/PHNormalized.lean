import ThreeColourProofs.PHArithmetic
import ThreeColourProofs.PHExplicit
import Mathlib.Computability.Primrec.Basic

/-! No extraction hypothesis is used here. The proof system is GCut.Syntax.Z.
A witness of P must provide an endpoint no larger than that witness. -/
namespace GPalette
open DescentPH GCut.Syntax
noncomputable section

variable {c n m p l t : ℕ} {P : ℕ → Prop} {L : List (ℕ → Prop)}

def ZProof (c n m p : ℕ) : Prop :=
  ∃ (l t : ℕ) (P : ℕ → Prop) (L : List (ℕ → Prop)),
    l ≤ p ∧ t ≤ p ∧ (∀ i, P i → ∃ N ≤ i, PH c m n N) ∧ (∀ Q ∈ L, ∀ i, ¬ Q i) ∧
    Z (n-2) t l (goals P L)

theorem Z_direct (h : Z (n-2) t l (goals (PH c m n) L)) (hL : ∀ Q ∈ L, ∀ i, ¬ Q i) :
    ZProof c n m (max l t) :=
  ⟨l,t,PH c m n,L,le_max_left ..,le_max_right ..,fun i hi => ⟨i,le_rfl,hi⟩,hL,h⟩

theorem Z_cap (h : ZProof c n m p) (hn : 4 ≤ n) {w : ℕ} (hw : 4 ≤ w) (hp : p ≤ w) :
    ∃ N, PH c m n N ∧ N ≤ H (n-2) (4*w) := by
  obtain ⟨l,t,P,L,hl,ht,hP,hL,hZ⟩ := h
  obtain ⟨i,hi,h⟩ := hZ.diagonal (by omega) hL
  obtain ⟨N,hN,he⟩ := hP i h
  exact ⟨N,he,(hN.trans hi).trans ((H_strict (by omega : 2 ≤ n-2)).monotone
    (by unfold level; omega))⟩

theorem Z_extracts (c : ℕ) : Extracts c (ZProof c) := by
  refine ⟨fun w => 4*w,?_,?_⟩
  · exact Primrec.nat_iff.mp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)
  · intro n m p w hn hm hw hp h
    exact Z_cap h (by omega) (by omega) hp

theorem Z_price {J : ℕ → ℕ} (hc : 3 ≤ c) (hJ : Envelope J) :
    ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n+1, ∀ p, ZProof c n m p → ∀ u ≤ v n m, J u < p :=
  price hc (Z_extracts c) hJ

theorem four_times {r x : ℕ} (hr : 2 ≤ r) (hx : 4 ≤ x) : 4*x ≤ H r x := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ x by omega)
  calc
    _ ≤ (x+1)*2^2 := by omega
    _ ≤ (x+1)*2^x := Nat.mul_le_mul_left _ hp
    _ ≤ ff 2 x := ff_two x
    _ ≤ ff (x+1) x := ff_level (by omega) _
    _ ≤ H r x := H_omega hr _

theorem Z_explicit (hn : 10 ≤ n) (hm : n+1 ≤ m) (hc : 3 ≤ c)
    (h : ZProof c n m p) : v n m < p := by
  by_contra! hsmall
  have hv := v_ge n m
  obtain ⟨N,hN,hcst⟩ := Z_cap h (by omega) (by omega : 4 ≤ v n m) hsmall
  have hi := three_iterates hn hm hc hN
  rw [show n-4 = (n-6)+1+1 by omega, Function.iterate_succ_apply',
    Function.iterate_succ_apply'] at hi
  exact hi.not_ge (hcst.trans ((H_strict (by omega : 2 ≤ n-2)).monotone
    (four_times (by omega) (by omega))))

theorem Z_eight (hn : 10 ≤ n) (h : ZProof 8 n (n+1) p) : H (n-2) (n-3) < p :=
  (v_freund (by omega) le_rfl).trans_lt (Z_explicit hn le_rfl (by omega) h)

end
end GPalette
#print axioms GPalette.Z_extracts
#print axioms GPalette.Z_price
#print axioms GPalette.Z_explicit
#print axioms GPalette.Z_eight
