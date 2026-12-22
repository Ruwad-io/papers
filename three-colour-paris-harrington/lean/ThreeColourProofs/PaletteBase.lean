import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

/-!
A colouring of the m-subsets is represented by a total map. Only the values on subsets of size m
are used. The convention on largeness is that of Freund, minimum at most cardinality.
-/
namespace GPalette
open Finset

abbrev Nodes := Finset ℕ
abbrev Paint (k : ℕ) := Nodes → Fin k
variable {m n k u v : ℕ} {S A B T P R : Nodes} {f : Paint k} {c : Fin 3}

def Mono (m : ℕ) (f : Paint k) (S : Nodes) (i : Fin k) : Prop :=
  ∀ A ⊆ S, A.card = m → f A = i

def Homogeneous (m : ℕ) (f : Paint k) (S : Nodes) : Prop :=
  ∃ i, Mono m f S i

def Large (S : Nodes) : Prop := ∃ i ∈ S, i ≤ S.card

theorem large_iff (hs : S.Nonempty) : Large S ↔ S.min' hs ≤ S.card := by
  constructor
  · rintro ⟨i,hi,h⟩
    exact (S.min'_le i hi).trans h
  · exact fun h => ⟨_,S.min'_mem hs,h⟩

def Before (A T : Nodes) := ∀ i ∈ A, ∀ j ∈ T, i < j

def Highest (B S : Nodes) :=
  B ⊆ S ∧ ∀ i ∈ S, i ∉ B → ∀ j ∈ B, i < j

theorem peel (h : m ≤ S.card) :
    ∃ P T : Nodes, S = P ∪ T ∧ T.card = m ∧ P.card + m = S.card ∧ Before P T := by
  induction m generalizing S with
  | zero => exact ⟨S,∅,by simp,by simp,by simp,by simp [Before]⟩
  | succ m ih =>
    have hs : S.Nonempty := card_pos.mp (by omega)
    let x := S.max' hs
    have hx : x ∈ S := S.max'_mem hs
    have hc := card_erase_of_mem hx
    obtain ⟨P,T,he,ht,hp,ho⟩ := ih (S := S.erase x) (by omega)
    have hlt : ∀ i ∈ P ∪ T, i < x := by
      rw [← he]
      exact fun _ hh => S.lt_max'_of_mem_erase_max' hs hh
    have hn : x ∉ T := fun h => lt_irrefl _ (hlt _ (mem_union_right _ h))
    refine ⟨P,insert x T,?_,?_,by omega,?_⟩
    · rw [union_insert,← he,insert_erase hx]
    · rw [card_insert_of_notMem hn,ht]
    · intro i hi j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact hlt _ (mem_union_left _ hi)
      · exact ho _ hi _ hj

theorem Highest.last (h : Highest B (A ∪ T)) (hb : B.card = T.card)
    (ht : Before A T) : B = T := by
  have he : T ⊆ B := by
    intro x hx
    by_contra hn
    have hu : ¬B ⊆ T := fun h' => hn ((eq_of_subset_of_card_le h' hb.ge).symm ▸ hx)
    obtain ⟨y,hy,hyt⟩ := not_subset.mp hu
    have hya : y ∈ A := (mem_union.mp (h.1 hy)).resolve_right hyt
    exact lt_asymm (ht y hya x hx) (h.2 x (mem_union_right _ hx) hn y hy)
  exact (eq_of_subset_of_card_le he hb.le).symm

def compare3 (i j : Fin k) : Fin 3 :=
  if i.val < j.val then 0 else if i.val = j.val then 1 else 2

def compress (f : Paint k) (A : Nodes) : Fin 3 :=
  if h : A.Nonempty then
    compare3 (f (A.erase (A.max' h))) (f (A.erase (A.min' h)))
  else 1

theorem slide (ha : A.Nonempty) (hx : ∀ i ∈ A, i < u) (f : Paint k) :
    compress f (insert u A) =
      compare3 (f A) (f ((insert u A).erase (A.min' ha))) := by
  have hn : u ∉ A := fun h => lt_irrefl _ (hx u h)
  have he := insert_nonempty u A
  have hl : (insert u A).min' he = A.min' ha := by
    apply (min'_eq_iff _ _ _).mpr
    refine ⟨mem_insert_of_mem (A.min'_mem ha),?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact (hx _ (A.min'_mem ha)).le
    · exact A.min'_le i hi
  have hh : (insert u A).max' he = u := by
    apply (max'_eq_iff _ _ _).mpr
    refine ⟨mem_insert_self _ _,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact le_rfl
    · exact (hx _ hi).le
  rw [compress,dite_eq_left he,hl,hh,erase_insert hn]

#print axioms peel
#print axioms slide

end GPalette
