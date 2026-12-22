import ThreeColourProofs.PHDepth
import ThreeColourProofs.CutStreamExistence
import ThreeColourProofs.CutLibraryDom

/-! A one-colour prefix turns an ordinal descent into a Ramsey
    majorant at one arity below the hard instance. -/
namespace GPalette
open Finset DescentPH GCut.Syntax
noncomputable section
open scoped Classical

variable {q k r n x m N P : ℕ} {S : Nodes} {f : Paint q}

def reservePrefix (P : ℕ) (f : Paint q) : Paint (q+1) := fun A =>
  if ∀ i ∈ A, P ≤ i then (f A).succ else 0

theorem prefix_miss (hn : 1 ≤ n) (hs : P+n ≤ S.card)
    (hh : Homogeneous n (reservePrefix P f) S) :
    (∀ i ∈ S, P ≤ i) ∧ Homogeneous n f S := by
  obtain ⟨j,hj⟩ := hh
  have hc := le_card_sdiff (range P) S
  rw [card_range] at hc
  obtain ⟨A,hA,hcA⟩ := le_card_iff_exists_subset_card.mp
    (by omega : n ≤ (S \ range P).card)
  have he := hj A (hA.trans sdiff_subset) hcA
  have K : ∀ i ∈ A, P ≤ i := fun i hi => Nat.le_of_not_gt (fun hl =>
    (mem_sdiff.mp (hA hi)).2 (mem_range.mpr hl))
  rw [reservePrefix,ite_eq_left K] at he
  subst j
  have hu : ∀ i ∈ S, P ≤ i := by
    intro i hi
    obtain ⟨B,hB,hBS,hcB⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hi)
      (by simpa using hn : ({i} : Nodes).card ≤ n) (by omega)
    have H := hj B hBS hcB
    by_contra hl
    have H' : ¬ ∀ z ∈ B, P ≤ z := fun h => hl (h i (hB (mem_singleton_self _)))
    rw [reservePrefix, ite_eq_right H'] at H
    exact (Fin.succ_ne_zero _) H.symm
  refine ⟨hu,f A,?_⟩
  intro B hBS hcB
  have H := hj B hBS hcB
  rw [reservePrefix, ite_eq_left (fun i hi => hu i (hBS hi))] at H
  exact Fin.succ_injective _ H

theorem ramsey_cofinal (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hm : max k x + 3*r + 3 ≤ m) (H : PH (k+3*(r-1)+1) m (r+1) N) :
    endPoint r k x < N := by
  by_contra! hsmall
  let P := max k x + 2*r + 2
  obtain ⟨f,h⟩ := finite_gap hr hk (P := P) le_rfl hsmall
  obtain ⟨S,hS,hc,hL,hH⟩ := H (reservePrefix P f)
  obtain ⟨hu,hf⟩ := prefix_miss (by omega) (by unfold P; omega) hH
  have hs : S ⊆ Ico P N :=
    fun i hi => mem_Ico.mpr ⟨hu i hi,mem_range.mp (hS hi)⟩
  obtain ⟨i,hi,hi'⟩ := hL
  let he : S.Nonempty := ⟨i,hi⟩
  have hg := h S hs _ (min'_mem _ he) (fun _ hz => min'_le _ _ hz) hf
  have H' := min'_le S i hi
  unfold P at hg
  omega

def scaleLaw (r k : ℕ) : Rule := fun x N =>
  PH (k+3*(r-1)+1) (8*(k+x)+3*r+3) (r+1) N

theorem scale_exists (r k x : ℕ) : ∃ N, scaleLaw r k x N :=
  Stream.available _ _ _

theorem scale_cofinal (hr : 1 ≤ r) (hk : 1 ≤ k) (h : scaleLaw r k x N) :
    endPoint r k (8*(k+x)) < N :=
  ramsey_cofinal hr hk (by omega) h

/-- This predicate only compares responses. It mentions no ordinal. -/
def BelowRamsey (r : ℕ) (Q : Rule) : Prop :=
  ∃ k ≥ 4, ∀ x N, scaleLaw r k x N → ∃ y ≤ N, Q x y

theorem below_ramsey (hr : 2 ≤ r) {Q : Rule} (H : Slow r Q) : BelowRamsey r Q := by
  obtain ⟨b,hb,hQ⟩ := H
  refine ⟨b,hb,?_⟩
  intro i C hc
  obtain ⟨y,hy,h⟩ := hQ i
  exact ⟨y,hy.trans (scale_cofinal (by omega) (by omega) hc).le,h⟩

end
end GPalette
#print axioms GPalette.ramsey_cofinal
#print axioms GPalette.below_ramsey
