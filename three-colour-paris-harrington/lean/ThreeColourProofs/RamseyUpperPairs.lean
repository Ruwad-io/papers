import ThreeColourProofs.RamseyUpperLift

/-!
For unary colourings, record the number of colours still unseen and
the number of remaining points that use a seen colour. The second
counter only costs a coefficient at the first arity lift.
-/
namespace GPalette.Upper
open DescentPH GCut Finset
noncomputable section
open scoped Classical

variable {q d h k : ℕ} {S : Nodes} {f : Paint q}

abbrev Count (q : ℕ) := Lex (Fin (q+1) × ℕ)

def left (a : Count q) : family 0 (q+2) :=
  ofNatK (ofLex a).1.val (Nat.lt_succ_of_lt (ofLex a).1.isLt)

def right (a : Count q) : ℕ := (ofLex a).2

def start (q : ℕ) : Count q := toLex (⟨q,Nat.lt_succ_self _⟩,0)

theorem unary (hf : Bad 1 f S) : Trace right (fun x => q*x) (start q) S := by
  let c (i : ℕ) := f {i}
  let seen (x : ℕ) := (S.filter (· ≤ x)).image c
  let rest (x : ℕ) := S.filter (fun i => x < i ∧ c i ∈ seen x)
  let a (x : ℕ) : Fin (q+1) := ⟨q-(seen x).card,by omega⟩
  have bound (x : ℕ) : (seen x).card ≤ q := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have has (x : ℕ) (hx : x ∈ S) : c x ∈ seen x :=
    mem_image_of_mem _ (mem_filter.mpr ⟨hx,le_rfl⟩)
  refine ⟨fun x => toLex (a x,(rest x).card),fun x hx => ⟨?_,?_,?_⟩⟩
  · have hpos := card_pos.mpr (show (seen x).Nonempty from ⟨_,has x hx⟩)
    have := bound x
    exact Prod.Lex.toLex_lt_toLex.mpr (.inl (show q-(seen x).card < q by omega))
  · change (rest x).card ≤ q*x
    by_contra! h
    obtain ⟨j,hj,hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := rest x) (t := seen x) (f := c) (fun _ hi => (mem_filter.mp hi).2.2)
      ((Nat.mul_le_mul_right x (bound x)).trans_lt h)
    obtain ⟨i,hi,hij⟩ := mem_image.mp hj
    have hu : (rest x).filter (fun k => c k = j) ⊆ S.filter (fun k => c k = j) := by
      intro k hk
      obtain ⟨hk,hj⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨(mem_filter.mp hk).1,hj⟩
    have large : Large (S.filter (fun k => c k = j)) :=
      ⟨i,mem_filter.mpr ⟨(mem_filter.mp hi).1,hij⟩,
        ((mem_filter.mp hi).2.trans hc.le).trans (card_le_card hu)⟩
    apply hf _ (filter_subset _ _) large
    refine ⟨j,fun U hU hcard => ?_⟩
    obtain ⟨i,rfl⟩ := card_eq_one.mp hcard
    exact (mem_filter.mp (singleton_subset_iff.mp hU)).2
  · intro y _ hy
    have sub : seen y ⊆ seen x := by
      apply image_subset_image
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,((mem_filter.mp hi).2.trans hy.le)⟩
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases he : seen y = seen x
    · have hss : rest x ⊂ rest y := by
        refine ⟨?_,fun h => ?_⟩
        · intro i hi
          obtain ⟨hi,hxi,hc⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨hi,hy.trans hxi,he.symm ▸ hc⟩
        · have hh : x ∈ rest y := mem_filter.mpr ⟨hx,hy,he.symm ▸ has x hx⟩
          exact lt_irrefl _ (mem_filter.mp (h hh)).2.1
      exact .inr ⟨show a x = a y by simp [a,he],card_lt_card hss⟩
    · have hi := card_lt_card (show seen y ⊂ seen x from ⟨sub,fun h => he (Subset.antisymm sub h)⟩)
      have := bound x
      exact .inl (show q-(seen x).card < q-(seen y).card by omega)

def pairCost (q x : ℕ) := q+1+(q+1)^(q*x)

def pairs (q : ℕ) : Lift (@right q) (fun x => q*x) (pairCost q) q 0 0 (q+2) where
  expo := left
  copies a := (q+1)^right a
  finite j := by
    let enc (a : {a : Count q // right a ≤ j}) : Fin (q+1) × Fin (j+1) :=
      ((ofLex a.val).1,⟨(ofLex a.val).2,Nat.lt_succ_of_le a.property⟩)
    apply Finite.of_injective enc
    intro a b he
    apply Subtype.ext
    apply ofLex.injective
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg (fun z => z.2.val) he
    exact Prod.ext h₁ h₂
  size b x hb := by
    have le : norm (left b) < q+1 := (ofLex b).1.isLt
    have hi := Nat.pow_le_pow_right (by omega : 0 < q+1) hb
    unfold pairCost
    exact mono_norm (by omega) (by omega) (by omega)
  strict a b h x n hn := by
    have hq : n ≤ q := by simpa [width] using hn
    rcases Prod.Lex.lt_iff.mp h with hl|⟨he,hlt⟩
    · have h' : left b < left a := hl
      apply greater_iff.mpr
      refine ⟨left a,fun i hi => ?_,?_⟩
      · simp [charge,hi.ne',(h'.trans hi).ne]
      · simp [charge,h'.ne,Nat.pow_pos (by omega : 0 < q+1)]
    · have he' : left b = left a := by simp [left,he]
      have h' : n*(q+1)^right b < (q+1)^right a := by
        have hi := Nat.pow_le_pow_right (by omega : 0 < q+1)
          (show right b+1 ≤ right a from hlt)
        rw [pow_succ'] at hi
        exact (Nat.mul_lt_mul_of_pos_right (show n < q+1 by omega)
          (Nat.pow_pos (by omega))).trans_le hi
      rw [he']
      exact greater_iff.mpr ⟨left a,fun i hi => by simp [charge,hi.ne'],by simpa [charge] using h'⟩

end
#print axioms unary
#print axioms pairs
end GPalette.Upper
