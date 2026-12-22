import ThreeColourProofs.PaletteCompress
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
Existence of witnesses for arbitrary parameters. A single ultrafilter that refines the tails of
ℕ extends homogeneous sets and then gives the case of colourings of finite intervals. This proof
gives no effective bound on the witnesses.
-/
namespace GPalette.Stream
open Filter Finset
noncomputable section

variable {k n : ℕ} {S : Nodes} {f : Paint k}

private def U : Ultrafilter ℕ := Ultrafilter.of atTop

private theorem later (S : Nodes) : ∀ᶠ x in U, ∀ i ∈ S, i < x :=
  (eventually_all_finset S).mpr fun i _ =>
    (eventually_gt_atTop i).filter_mono (Ultrafilter.of_le atTop)

private theorem constant_color (g : ℕ → Fin k) : ∃ c, ∀ᶠ x in U, g x = c :=
  Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun x => ⟨g x,rfl⟩)

private def shade (g : ℕ → Fin k) := Classical.choose (constant_color g)

private theorem shade_spec (g : ℕ → Fin k) : ∀ᶠ x in U, g x = shade g :=
  Classical.choose_spec (constant_color g)

private def shadow (f : Paint k) : ℕ → Paint k
  | 0 => f
  | i+1 => fun A => shade (fun x => shadow f i (insert x A))

private def Stable (n : ℕ) (f : Paint k) (S : Nodes) : Prop :=
  ∀ A ⊆ S, A.card ≤ n → shadow f (n-A.card) A = shadow f n ∅

private theorem extend (h : Stable n f S) : ∃ x ∉ S, Stable n f (insert x S) := by
  have hw : ∀ᶠ x in U, ∀ A ∈ S.powerset,
      shadow f (n-(A.card+1)) (insert x A) = shadow f (n-(A.card+1)+1) A :=
    (eventually_all_finset _).mpr fun A _ => shade_spec _
  obtain ⟨x,hx,hx'⟩ := ((later S).and hw).exists
  refine ⟨x,fun hs => (lt_irrefl x) (hx x hs),?_⟩
  intro B hB hb
  by_cases hxB : x ∈ B
  · have hs := subset_insert_iff.mp hB
    have hc : (B.erase x).card+1 = B.card := card_erase_add_one hxB
    have hi := hx' (B.erase x) (mem_powerset.mpr hs)
    rw [show n-((B.erase x).card+1)+1 = n-(B.erase x).card by omega,
      hc,insert_erase hxB] at hi
    exact hi.trans (h _ hs (by omega))
  · exact h B ((subset_insert_iff_of_notMem hxB).mp hB) hb

private theorem augment (h : Stable n f S) (a : ℕ) :
    ∃ T : Nodes, S ⊆ T ∧ a ≤ T.card ∧ Stable n f T := by
  induction a with
  | zero => exact ⟨S,Subset.rfl,Nat.zero_le _,h⟩
  | succ a ih =>
    obtain ⟨T,ht,hc,hw⟩ := ih
    obtain ⟨x,hx,h'⟩ := extend hw
    exact ⟨insert x T,ht.trans (subset_insert _ _),
      by rw [card_insert_of_notMem hx]; omega,h'⟩

theorem large_homogeneous (m n : ℕ) (f : Paint k) :
    ∃ S : Nodes, m ≤ S.card ∧ Large S ∧ Homogeneous n f S := by
  have h : Stable n f ∅ := by
    intro A ha _
    rw [subset_empty.mp ha,card_empty,Nat.sub_zero]
  obtain ⟨x,_,hx⟩ := extend h
  obtain ⟨S,hs,hc,hw⟩ := augment hx (m+x)
  refine ⟨S,by omega,⟨x,hs (mem_insert_self ..),by omega⟩,shadow f n ∅,?_⟩
  intro A ha hb
  have hi := hw A ha hb.le
  rwa [hb,Nat.sub_self,shadow] at hi

theorem available (k m n : ℕ) : ∃ N, PH k m n N := by
  by_contra h
  have bad (N : ℕ) : ∃ f : Paint k,
      ¬ ∃ S ⊆ range N, m ≤ S.card ∧ Large S ∧ Homogeneous n f S :=
    not_forall.mp (not_exists.mp h N)
  choose g hg using bad
  let f : Paint k := fun A => shade (fun N => g N A)
  obtain ⟨S,hc,hl,i,hi⟩ := large_homogeneous m n f
  have hw : ∀ᶠ N in U, ∀ A ∈ S.powerset, g N A = f A :=
    (eventually_all_finset _).mpr fun A _ => shade_spec _
  obtain ⟨N,hn,he⟩ := ((later S).and hw).exists
  refine hg N ⟨S,fun j hj => mem_range.mpr (hn j hj),hc,hl,i,?_⟩
  exact fun A ha hb => (he A (mem_powerset.mpr ha)).trans (hi A ha hb)

end
#print axioms large_homogeneous
#print axioms available
end GPalette.Stream
