import ThreeColourProofs.PHGrant
import ThreeColourProofs.PHNormalized

/-! A short derivation forces a large response by at least one law at a
    bounded input. The number of imported laws plays no part in this bound. -/
namespace GPalette
open DescentPH GCut.Syntax
noncomputable section

variable {c n m l t : ℕ} {P : ℕ → Prop} {L : List (ℕ → ℕ → Prop)}

theorem eight_times {r x : ℕ} (hr : 2 ≤ r) (hx : 4 ≤ x) : 8*x ≤ H r x := by
  calc
    _ ≤ (x+1)*2^3 := by omega
    _ ≤ (x+1)*2^x := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ ff 2 x := ff_two x
    _ ≤ ff (x+1) x := ff_level (by omega) _
    _ ≤ H r x := H_omega hr _

theorem grant_shortfall (hn : 10 ≤ n) (hm : n+1 ≤ m) (hc : 3 ≤ c)
    {N : ℕ} (h : PH c m n N) : rangeLimit (n-2) (v n m) < N := by
  have hv := v_ge n m
  have hi := three_iterates hn hm hc h
  rw [show n-4 = (n-6)+1+1 by omega, Function.iterate_succ_apply',
    Function.iterate_succ_apply'] at hi
  exact lt_of_le_of_lt ((H_strict (by omega : 2 ≤ n-2)).monotone
    (eight_times (by omega) (by omega : 4 ≤ v n m))) hi

theorem grant_gap (hn : 10 ≤ n) (hm : n+1 ≤ m) (hc : 3 ≤ c)
    (p : Z (n-2) t l (grant P L)) (hl : l ≤ v n m) (ht : t ≤ v n m)
    (out : ∀ i, P i → ∃ N ≤ i, PH c m n N) :
    ∃ Q ∈ L, (∃ x ≤ rangeLimit (n-2) (v n m),
      ∀ y ≤ replyLimit (n-2) (v n m) x, ¬ Q x y) ∧
        ∀ a < v n m, ∀ b ≤ v n m, ¬ Z (n-2) b a [law Q] := by
  have hv := v_ge n m
  apply p.import_gap (by omega) (by omega) hl ht
  intro i hi hp
  obtain ⟨N,hN,h⟩ := out i hp
  exact (grant_shortfall hn hm hc h).not_ge (hN.trans hi)

theorem grant_split (hn : 10 ≤ n) (hm : n+1 ≤ m) (hc : 3 ≤ c)
    (p : Z (n-2) t l (grant (PH c m n) L)) :
    v n m < max l t ∨
    ∃ Q ∈ L, (∃ x ≤ rangeLimit (n-2) (v n m),
      ∀ y ≤ replyLimit (n-2) (v n m) x, ¬ Q x y) ∧
        ∀ a < v n m, ∀ b ≤ v n m, ¬ Z (n-2) b a [law Q] := by
  by_cases hs : v n m < max l t
  · exact .inl hs
  · exact .inr (grant_gap hn hm hc p (by omega) (by omega) (fun i h => ⟨i,le_rfl,h⟩))

def ramseyLaw (c n : ℕ) (x N : ℕ) := PH c x n N

theorem grant_specialize (hL : ramseyLaw c n ∈ L) :
    Z (n-2) m 3 (grant (PH c m n) L) := Z.use_law _ _ hL

theorem replies_small {r u : ℕ} {Q : ℕ → ℕ → Prop}
    (hr : 2 ≤ r) (hu : 4 ≤ u) (hq : ∀ x, ∃ y ≤ u, Q x y) :
    Replies r u Q := by
  intro x _
  obtain ⟨y,hy,h⟩ := hq x
  exact ⟨y,hy.trans ((show u ≤ 8*max u x by omega).trans
    (endPoint_grow (by omega : 1 ≤ r) (by omega : 1 ≤ u) _).le),h⟩

theorem archive_obstruction (hn : 10 ≤ n) (hm : n+1 ≤ m) (hc : 3 ≤ c)
    (p : Z (n-2) t l (grant P L))
    (out : ∀ i, P i → ∃ N ≤ i, PH c m n N)
    (old : ∀ Q ∈ L, (∀ x, ∃ y ≤ v n m, Q x y) ∨
      ∃ a < v n m, ∃ b ≤ v n m, Z (n-2) b a [law Q]) : v n m < max l t := by
  by_contra! hsmall
  have hv := v_ge n m
  obtain ⟨Q,hQ,⟨x,hx,H⟩,h⟩ := grant_gap hn hm hc p (by omega) (by omega) out
  rcases old Q hQ with hs|⟨a,ha,b,hb,hp⟩
  · obtain ⟨y,hy,hq⟩ := replies_small (by omega : 2 ≤ n-2) (by omega) hs x hx
    exact H y hy hq
  · exact h a ha b hb hp

end
end GPalette
#print axioms GPalette.grant_gap
#print axioms GPalette.grant_split
#print axioms GPalette.grant_specialize
#print axioms GPalette.archive_obstruction
