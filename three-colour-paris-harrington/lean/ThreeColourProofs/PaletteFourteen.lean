import ThreeColourProofs.PaletteFourteenRamsey
import ThreeColourProofs.PaletteGrowth

/-!
The threshold of fourteen points replaces R(3,4,4) in the first ordinal interval. For n≥10 and
m≥n+1 the remaining size is at least n+4≥14. Only the two numerical comparisons of endpoints are
still required.
-/
namespace GPalette.Fourteen
open Finset DescentPH
variable {n m t N c : ℕ}

theorem initial_source (hn : 10 ≤ n) (hm : n+1 ≤ m)
    (h0 : B n m ≤ endPoint 2 1 (m/2)) :
    ∃ f, Bad m n (Ico (2*m-2) (B n m)) f := by
  obtain ⟨z,hb,hd⟩ := interval (h := 2) (k := 1) (by omega) (by omega) (m/2)
    (2*m-2) (by omega)
  let D := Ico (2*m-2) (B n m)
  have he : D ⊆ Ico (2*m-2) (endPoint 2 1 (m/2)) := by
    intro x hx
    have := mem_Ico.mp hx
    exact mem_Ico.mpr ⟨this.1,this.2.trans_le h0⟩
  have hr : RamseyOn 3 4 14 (triples z) D := by
    apply ramsey_fourteen
    intro i hi j hj hij
    exact hd i j (mem_Ico.mp (he hi)).1 hij (mem_Ico.mp (he hj)).2
  refine ⟨headTest 4 3 (triples z),?_⟩
  intro S hs _ hl hh
  obtain ⟨p,hp,hpc⟩ := hl
  have hne : S.Nonempty := ⟨p,hp⟩
  have hmin := S.min'_mem hne
  have hlow := (mem_Ico.mp (hs hmin)).1
  apply head_bound (a := 2*m-2) (x := m/2) (by omega) hr hs
    ((S.min'_le p hp).trans hpc) (by omega) hh hmin (fun i hi => S.min'_le i hi) _
    (by omega) (by omega)
  intro U hu hminU _ hU
  have hun : U.Nonempty := ⟨_,hminU⟩
  have hg := ordinal_gap (h := 2) (k := 1) (by omega) (by omega) z hb hd
    (hu.trans he) hun hU
  have := U.min'_le _ hminU
  omega

theorem iterated_to (hn : 10 ≤ n) (hm : n+1 ≤ m) (ht : t+4 ≤ n)
    (h0 : B n m ≤ endPoint 2 1 (m/2))
    (hstep : ∀ y, m ≤ y → B n (H (n-2) y) ≤ endPoint (n-2) (y+2) y) :
    ¬PH 3 m n (B n ((H (n-2))^[t] m)) := by
  apply glue_chain (P := fun i => B n ((H (n-2))^[i] m)) (by omega) hm ht
  · exact initial_source hn hm h0
  intro i _
  have hy := H_iterate_ge (n-2) i m
  rw [Function.iterate_succ_apply']
  exact later_source (by omega) (hm.trans hy) (hstep _ hy)

theorem iterated (hn : 10 ≤ n) (hm : n+1 ≤ m)
    (h0 : B n m ≤ endPoint 2 1 (m/2))
    (hstep : ∀ y, m ≤ y → B n (H (n-2) y) ≤ endPoint (n-2) (y+2) y) :
    ¬PH 3 m n (B n ((H (n-2))^[n-2-2] m)) :=
  iterated_to hn hm (by omega) h0 hstep

theorem witness_bound (hn : 10 ≤ n) (hm : n+1 ≤ m)
    (h0 : B n m ≤ endPoint 2 1 (m/2))
    (hstep : ∀ y, m ≤ y → B n (H (n-2) y) ≤ endPoint (n-2) (y+2) y)
    (hc : 3 ≤ c) (h : PH c m n N) :
    (H (n-2))^[n-2-2] m < B n ((H (n-2))^[n-2-2] m) ∧
    B n ((H (n-2))^[n-2-2] m) < N := by
  constructor
  · exact B_gt ((show 0 < m by omega).trans_le (H_iterate_ge _ _ _))
  · exact lt_of_not_ge (fun hN =>
      iterated hn hm h0 hstep (ph_restrict (by omega) hN hc h))

#print axioms initial_source
#print axioms iterated_to
#print axioms iterated
#print axioms witness_bound

end GPalette.Fourteen
