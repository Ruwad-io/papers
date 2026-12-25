import ThreeColourProofs.RamseyPairPay

/-! Erdős–Rado branching for triples. The exponent is the number
of cells yet to be visited in a branch. -/
namespace GPalette.Pair
open DescentPH GCut Finset Upper
noncomputable section
open scoped Classical

variable {q k l m n d s p x : ℕ} {S T U : Nodes} {f : Paint 2} {c : Fin 2}

theorem select (a : Count q) (x : ℕ) (hh : Trace right (budget q) a {x}) :
    ∃ b < a, right b ≤ budget q x ∧ ∀ c < a, right c ≤ budget q x → c ≤ b := by
  obtain ⟨w,hw⟩ := hh
  have H := hw x (mem_singleton_self _)
  let _ := (pairs q).finite (budget q x)
  let _ := Fintype.ofFinite {a // @right q a ≤ budget q x}
  let J := univ.filter (fun b : {a // @right q a ≤ budget q x} => b.val < a)
  have he : J.Nonempty := ⟨⟨w x,H.2.1⟩,mem_filter.mpr ⟨mem_univ _,H.1⟩⟩
  let b := J.max' he
  refine ⟨b.val,(mem_filter.mp (max'_mem J he)).2,b.property,?_⟩
  intro c hc hs
  exact le_max' J ⟨c,hs⟩ (mem_filter.mpr ⟨mem_univ _,hc⟩)


theorem build {A B : Nodes} {a : Count q}
    (ho : Before A B) (hc : Coherent 2 f A B)
    (H : ∀ Y ⊆ B, Stable 2 f (A ∪ Y) → Trace right (budget q) a Y) :
    Trace norm (allowance (expense q) 2 1 A.card)
      (charge (left a) (pay (right a) A.card)) B := by
  have hq : 1 ≤ 2 := by decide
  have hR := expense_mono q
  induction B using Finset.strongInductionOn generalizing A a with
  | _ B ih =>
    by_cases he : B.Nonempty
    · let x := B.min' he
      have hx : x ∈ B := min'_mem B he
      have hl : ∀ i ∈ B.erase x, x < i := fun _ h => B.min'_lt_of_mem_erase_min' he h
      have hA : A.card ≤ x := (card_le_card
        (show A ⊆ range x from fun i hi => mem_range.mpr (ho _ hi _ hx))).trans_eq (card_range _)
      have hAx : x ∉ A := fun h => lt_irrefl _ (ho _ h _ hx)
      have hcard := card_insert_of_notMem hAx
      obtain ⟨b,hb,hs,hmax⟩ := select a x
        (H _ (singleton_subset_iff.mpr hx) (stable_last ho hc hx))
      obtain ⟨I,V,hI,hV,hh⟩ := split_depth (by decide : 1 ≤ 2) ho hc hx hl
      have hwI := hI.trans (width_mono (by decide : 1 ≤ 2) 1 hA)
      let F := allowance (expense q) 2 1 (A.card+1)
      have child (i : ℕ) (hi : i ∈ I) :
          Trace norm F (charge (left b) (pay (right b) (A.card+1))) (V i) := by
        obtain ⟨hv,ho',hc'⟩ := hh i hi
        have hss : V i ⊂ B := Finset.ssubset_of_subset_of_ssubset hv (erase_ssubset hx)
        unfold F
        rw [← hcard]
        apply ih _ hss ho' hc'
        intro Y hY hY'
        have hst : Stable 2 f (A ∪ insert x Y) := by
          rwa [union_insert,← insert_union]
        exact (H (insert x Y) (insert_subset hx (hY.trans (hv.trans (erase_subset ..)))) hst).tail
          (fun _ hy => hl _ (hv (hY hy))) hmax
      have hn (i : ℕ) (hi : i ∈ I) (y : ℕ) (hy : y ∈ V i) :
          norm (charge (left b) (pay (right b) (A.card+1))) ≤ F y :=
        (size_pay hs hA).trans ((hR (hl y ((hh i hi).1 hy)).le).trans (allowance_ge hq (expense q) _ _ _))
      have ht := collect I V (left b) (pay (right b) (A.card+1)) (allowance_mono hq hR _ _) hn child
      rw [hV] at ht
      have ht' := ht.mono (g' := allowance (expense q) 2 1 A.card) (fun y hy =>
        allowance_succ (hA.trans (hl _ hy).le) (hwI.trans (width_mono hq 1 (hl _ hy).le)) (expense q))
      have hw : norm (charge (left b) (I.card * pay (right b) (A.card+1))) ≤ allowance (expense q) 2 1 A.card x := by
        have hu := (size_pay hs hA).trans (allowance_ge hq (expense q) 1 (A.card+1) x)
        exact (charge_norm _ _ _).trans ((Nat.mul_le_mul_left _ hu).trans (allowance_succ hA hwI (expense q)))
      have h := ht'.prepend hl (strict_pay hb hI) hw
      rwa [insert_erase hx] at h
    · rw [not_nonempty_iff_eq_empty.mp he]
      exact Trace.empty ..

end
#print axioms build
end GPalette.Pair
