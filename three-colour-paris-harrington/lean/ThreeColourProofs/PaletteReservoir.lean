import ThreeColourProofs.PaletteBoolean
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
One round of the Ramsey construction keeps a single class for the vector of all colours obtained
by adding a future point. The proof assumes neither an order on the colours nor a previous
Ramsey theorem.
-/
namespace GPalette
open Finset
variable {d n q m t p : ℕ} {S A B D : Nodes} {f : Paint q}

theorem thin (hq : 0 < q) (ha : A.card ≤ t)
    (hb : q^(t^d)*m ≤ B.card) (f : Paint q) :
    ∃ C ⊆ B, m ≤ C.card ∧
      ∀ U ⊆ A, U.card = d → ∀ x ∈ C, ∀ y ∈ C, f (insert x U) = f (insert y U) := by
  classical
  let g : ℕ → ↥(A.powersetCard d) → Fin q := fun x U => f (insert x U.val)
  have hc : (univ : Finset (↥(A.powersetCard d) → Fin q)).card ≤ q^(t^d) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_powersetCard]
    exact Nat.pow_le_pow_right hq ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ha d))
  have he : (univ : Finset (↥(A.powersetCard d) → Fin q)).Nonempty :=
    ⟨g 0,mem_univ _⟩
  obtain ⟨v,_,hv⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := g) (fun _ _ => mem_univ _) he ((Nat.mul_le_mul_right m hc).trans hb)
  refine ⟨_,filter_subset _ _,hv,?_⟩
  intro U hu hU x hx y hy
  have heq : g x = g y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  exact congrFun heq ⟨U,mem_powersetCard.mpr ⟨hu,hU⟩⟩

def Coherent (d : ℕ) (f : Paint q) (A B : Nodes) : Prop :=
  ∀ U ⊆ A, U.card = d → ∀ x ∈ A ∪ B, (∀ i ∈ U, i < x) →
    ∀ y ∈ B, f (insert x U) = f (insert y U)

theorem coherent_insert {x : ℕ} {C : Nodes}
    (ho : Before A B) (h : Coherent d f A B) (hx : x ∈ B)
    (hc : C ⊆ B) (hv : ∀ U ⊆ insert x A, U.card = d →
      ∀ z ∈ C, ∀ y ∈ C, f (insert z U) = f (insert y U)) :
    Coherent d f (insert x A) C := by
  intro U hu hU z hz hlt y hy
  by_cases hn : x ∈ U
  · have hl := hlt _ hn
    have hzc : z ∈ C := by
      rcases mem_union.mp hz with hz | hz
      · rcases mem_insert.mp hz with rfl | hz
        · exact False.elim (lt_irrefl _ hl)
        · exact False.elim (lt_asymm hl (ho z hz x hx))
      · exact hz
    exact hv U hu hU z hzc y hy
  · have hua : U ⊆ A := by
      intro i hi
      exact (mem_insert.mp (hu hi)).resolve_left (fun e => hn (e ▸ hi))
    have hsub : insert x A ∪ C ⊆ A ∪ B :=
      union_subset (insert_subset (mem_union_right _ hx) subset_union_left)
        (hc.trans subset_union_right)
    exact h U hua hU z (hsub hz) hlt y (hc hy)

def fuel (p m : ℕ) : ℕ := (m+1)*p^m

theorem fuel_succ (hp : 0 < p) (m : ℕ) : 1 + p * fuel p m ≤ fuel p (m+1) := by
  unfold fuel
  rw [Nat.mul_comm p ((m+1)*p^m),Nat.mul_assoc,← pow_succ,
    Nat.succ_mul (m+1) (p^(m+1))]
  have := Nat.pow_pos hp (n := m+1)
  omega

theorem reservoir (hq : 0 < q) (ho : Before A B)
    (h : Coherent d f A B) (ha : A.card+m = t)
    (hb : fuel (q^(t^d)) m ≤ B.card) :
    ∃ U V : Nodes, U ∪ V ⊆ A ∪ B ∧ U.card = t ∧ V.Nonempty ∧ Coherent d f U V := by
  induction m generalizing A B with
  | zero =>
    exact ⟨A,B,Subset.refl _,by omega,card_pos.mp (by simpa [fuel] using hb),h⟩
  | succ m ih =>
    have hc := (fuel_succ (Nat.pow_pos hq) m).trans hb
    have he : B.Nonempty := card_pos.mp (by omega)
    let x := B.min' he
    have hx : x ∈ B := B.min'_mem he
    have hnx : x ∉ A := fun hn => lt_irrefl _ (ho x hn x hx)
    have hax : (insert x A).card = A.card+1 := card_insert_of_notMem hnx
    have hb' : q^(t^d) * fuel (q^(t^d)) m ≤ (B.erase x).card := by
      rw [card_erase_of_mem hx]
      omega
    obtain ⟨C,hcB,hc',hv⟩ := thin hq (A := insert x A) (by omega) hb' f
    have hcsub : C ⊆ B := hcB.trans (erase_subset _ _)
    have ho' : Before (insert x A) C := by
      intro i hi j hj
      rcases mem_insert.mp hi with rfl | hi
      · exact B.min'_lt_of_mem_erase_min' he (hcB hj)
      · exact ho i hi j (hcsub hj)
    obtain ⟨U,V,hUV,hU,hV,hh⟩ := ih ho' (coherent_insert ho h hx hcsub hv) (by omega) hc'
    refine ⟨U,V,hUV.trans ?_,hU,hV,hh⟩
    exact union_subset (insert_subset (mem_union_right _ hx) subset_union_left)
      (hcsub.trans subset_union_right)

#print axioms thin
#print axioms reservoir

end GPalette
