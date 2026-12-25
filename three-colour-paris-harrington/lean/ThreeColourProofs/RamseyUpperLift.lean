import ThreeColourProofs.RamseyUpperBranch

/-!
One arity step. The extensive version of the argument labels every
possible future branch. Here the label passed to the children is just
the largest currently admissible label below the parent's.
-/
namespace GPalette.Upper
open DescentPH GCut Finset
noncomputable section
open scoped Classical

variable {α : Type} [LinearOrder α] {s : α → ℕ} {a : α}
    {g R : ℕ → ℕ} {A B S : Nodes} {x h k q d : ℕ} {f : Paint q}

structure Lift (s : α → ℕ) (g R : ℕ → ℕ) (q d h k : ℕ) where
  expo : α → family h k
  copies : α → ℕ
  finite : ∀ j, Finite {a // s a ≤ j}
  size : ∀ b x, s b ≤ g x → norm (charge (expo b) (copies b)) ≤ R x
  strict : ∀ a b, b < a → ∀ x n, n ≤ width q d x →
    charge (expo b) (n * copies b) < charge (expo a) (copies a)

def allowance (R : ℕ → ℕ) (q d t x : ℕ) := (width q d x)^(x+1-t)*R x

theorem allowance_mono (hq : 1 ≤ q) (hR : Monotone R) (d t : ℕ) :
    Monotone (allowance R q d t) := by
  intro i j hij
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left (width_mono hq d hij) _).trans
    (Nat.pow_le_pow_right (Nat.pow_pos hq) (Nat.sub_le_sub_right (Nat.succ_le_succ hij) t)))
    (hR hij)

theorem allowance_ge (hq : 1 ≤ q) (R : ℕ → ℕ) (d t x : ℕ) :
    R x ≤ allowance R q d t x :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.pow_pos hq))

theorem allowance_succ {t n : ℕ} (ht : t ≤ x)
    (hn : n ≤ width q d x) (R : ℕ → ℕ) :
    n*allowance R q d (t+1) x ≤ allowance R q d t x := by
  unfold allowance
  rw [← Nat.mul_assoc,Nat.add_sub_add_right,Nat.succ_sub ht,pow_succ']
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)

namespace Lift

variable (L : Lift s g R q d h k)

include L in
theorem choose (a : α) (x : ℕ) (hh : Trace s g a {x}) :
    ∃ b < a, s b ≤ g x ∧ ∀ c < a, s c ≤ g x → c ≤ b := by
  obtain ⟨w,hw⟩ := hh
  have H := hw x (mem_singleton_self _)
  let _ := L.finite (g x)
  let _ := Fintype.ofFinite {a // s a ≤ g x}
  let J := univ.filter (fun b : {a // s a ≤ g x} => b.val < a)
  have he : J.Nonempty := ⟨⟨w x,H.2.1⟩,mem_filter.mpr ⟨mem_univ _,H.1⟩⟩
  let b := J.max' he
  refine ⟨b.val,(mem_filter.mp (max'_mem J he)).2,b.property,?_⟩
  intro c hc hs
  exact le_max' J ⟨c,hs⟩ (mem_filter.mpr ⟨mem_univ _,hc⟩)

theorem build (hq : 1 ≤ q) (hR : Monotone R) (ho : Before A B)
    (hc : Coherent (d+1) f A B)
    (H : ∀ Y ⊆ B, Stable (d+1) f (A ∪ Y) → Trace s g a Y) :
    Trace norm (allowance R q d A.card) (charge (L.expo a) (L.copies a)) B := by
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
      obtain ⟨b,hb,hs,hmax⟩ := L.choose a x
        (H _ (singleton_subset_iff.mpr hx) (stable_last ho hc hx))
      obtain ⟨I,V,hI,hV,hh⟩ := split hq ho hc hx hl
      let F := allowance R q d (A.card+1)
      have child (i : ℕ) (hi : i ∈ I) :
          Trace norm F (charge (L.expo b) (L.copies b)) (V i) := by
        obtain ⟨hv,ho',hc'⟩ := hh i hi
        have hss : V i ⊂ B := Finset.ssubset_of_subset_of_ssubset hv (erase_ssubset hx)
        unfold F
        rw [← hcard]
        apply ih _ hss ho' hc'
        intro Y hY hY'
        have hst : Stable (d+1) f (A ∪ insert x Y) := by
          rwa [union_insert,← insert_union]
        exact (H (insert x Y) (insert_subset hx (hY.trans (hv.trans (erase_subset ..)))) hst).tail
          (fun _ hy => hl _ (hv (hY hy))) hmax
      have hn (i : ℕ) (hi : i ∈ I) (y : ℕ) (hy : y ∈ V i) :
          norm (charge (L.expo b) (L.copies b)) ≤ F y :=
        (L.size b x hs).trans ((hR (hl y ((hh i hi).1 hy)).le).trans (allowance_ge hq R _ _ _))
      have ht := collect I V (L.expo b) (L.copies b) (allowance_mono hq hR _ _) hn child
      rw [hV] at ht
      have ht' := ht.mono (g' := allowance R q d A.card) (fun y hy =>
        allowance_succ (hA.trans (hl _ hy).le) (hI.trans (width_mono hq d (hl _ hy).le)) R)
      have hw : norm (charge (L.expo b) (I.card * L.copies b)) ≤ allowance R q d A.card x := by
        have hu := (L.size b x hs).trans (allowance_ge hq R d (A.card+1) x)
        exact (charge_norm _ _ _).trans ((Nat.mul_le_mul_left _ hu).trans (allowance_succ hA hI R))
      have h := ht'.prepend hl (L.strict _ _ hb x _ hI) hw
      rwa [insert_erase hx] at h
    · rw [not_nonempty_iff_eq_empty.mp he]
      exact Trace.empty ..

end Lift
end
#print axioms Lift.build
end GPalette.Upper
