import ThreeColourProofs.RamseyPairClock

/-!
Binary Paris–Harrington on a zero-based initial segment. For arity
n = r+2 and required cardinality n+k, the endpoint has rank r and
parameter 2k+2. The input t can be chosen linear in n+k.
-/
namespace GPalette
open DescentPH GCut.Syntax Finset
noncomputable section

variable {r n k m t : ℕ}

theorem ramsey_pair_explicit (hr : 2 ≤ r) (ht : 4*(r+2)+5 ≤ t)
    (hk : k+k+5 ≤ t) (hm : r+2+k ≤ t) :
    PH 2 (r+2+k) (r+2) (endPoint r (k+k+2) t) := by
  obtain ⟨h,rfl⟩ : ∃ h, r = h+2 := ⟨r-2,by omega⟩
  let N := endPoint (h+2) (k+k+2) t
  have hn : 0 < N := (Nat.zero_le t).trans_lt
    (endPoint_grow (by omega : 1 ≤ h+2) (by omega : 1 ≤ k+k+2) t)
  intro f
  by_contra miss
  have hb : Pair.Avoid 0 k (h+1+3) f (Ico (h+2+2+k) N) := by
    intro Y hY hy hL _ _ _ _ h
    apply miss
    refine ⟨Y,fun x hx => ?_,hy,hL,h⟩
    rcases mem_insert.mp (hY hx) with rfl|hx
    · exact mem_range.mpr hn
    exact mem_range.mpr (mem_Ico.mp hx).2
  have H := Pair.descent hb (fun _ hx => by rw [Nat.zero_add]; exact (mem_Ico.mp hx).1)
  exact lt_irrefl N (Pair.interval (Nat.succ_pos _) H
    (by unfold Pair.threshold; omega) hm)

theorem ramsey_binary (hn : 4 ≤ n) (hm : n ≤ m) :
    PH 2 m n (endPoint (n-2) (2*(m-n)+2) (max (4*n+5) (2*(m-n)+5))) := by
  let r := n-2
  let k := m-n
  have H := ramsey_pair_explicit (r := r) (k := k) (t := max (4*n+5) (2*k+5))
    (by omega) (by omega) (by omega) (by omega)
  rw [show r+2+k = m by omega,show r+2 = n by omega,show k+k+2 = 2*k+2 by omega] at H
  exact H

theorem ramsey_binary_two (hn : 4 ≤ n) :
    PH 2 (n+2) n (endPoint (n-2) 6 (4*n+5)) := by
  have h := ramsey_binary hn (by omega : n ≤ n+2)
  rw [show 2*(n+2-n)+2 = 6 by omega,show max (4*n+5) (2*(n+2-n)+5) = 4*n+5 by omega] at h
  exact h

end
#print axioms ramsey_pair_explicit
#print axioms ramsey_binary
#print axioms ramsey_binary_two
end GPalette
