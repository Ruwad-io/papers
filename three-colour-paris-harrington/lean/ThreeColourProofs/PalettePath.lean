import ThreeColourProofs.PaletteBase

/-!
The witness obtained after sliding is the set of the m largest elements of the union. This
avoids any assumption of connectedness of the full set of m-subsets.
-/
namespace GPalette
open Finset
variable {m n k u v : ℕ} {S A B T P R : Nodes} {f : Paint k} {c : Fin 3}

def Drift (c : Fin 3) (i j : Fin k) (t : ℕ) :=
  (c = 0 → i.val + t ≤ j.val) ∧ (c = 1 → i = j) ∧ (c = 2 → j.val + t ≤ i.val)

theorem Drift.next {i j l : Fin k} {t : ℕ}
    (h : Drift c j l t) (he : compare3 i j = c) : Drift c i l (t+1) := by
  obtain ⟨hl,hm,hr⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro hc
    have := hl hc
    unfold compare3 at he
    split at he <;> try split at he
    all_goals omega
  · intro hc
    have := hm hc
    unfold compare3 at he
    split at he <;> try split at he
    all_goals omega
  · intro hc
    have := hr hc
    unfold compare3 at he
    split at he <;> try split at he
    all_goals omega

theorem path (h : Mono (m+1) (compress f) S c) (hm : 0 < m)
    (ha : A ⊆ S) (ht : T ⊆ S) (hc : A.card = m) (ho : Before A T) :
    ∃ B, B.card = m ∧ Highest B (A ∪ T) ∧ Drift c (f A) (f B) T.card := by
  induction T using Finset.strongInductionOn generalizing A with
  | _ T ih =>
    by_cases hn : T.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hn]
      refine ⟨A,hc,?_,?_⟩
      · simp [Highest]
        exact fun _ h h' => False.elim (h' h)
      · simp [Drift]
    have hna : A.Nonempty := card_pos.mp (by omega)
    let x := T.min' hn
    let y := A.min' hna
    let A' := (insert x A).erase y
    let T' := T.erase x
    have hx : x ∈ T := T.min'_mem hn
    have hy : y ∈ A := A.min'_mem hna
    have hl : ∀ i ∈ A, i < x := fun i hi => ho i hi x hx
    have hnx : x ∉ A := fun h => lt_irrefl _ (hl _ h)
    have ht' : T' ⊂ T := erase_ssubset hx
    have has : insert x A ⊆ S := insert_subset (ht hx) ha
    have hca : (insert x A).card = m+1 := by rw [card_insert_of_notMem hnx,hc]
    have hca' : A'.card = m := by
      unfold A'
      rw [card_erase_of_mem (mem_insert_of_mem hy),hca]
      omega
    have ha' : A' ⊆ S := (erase_subset _ _).trans has
    have ho' : Before A' T' := by
      intro i hi j hj
      have hh := mem_erase.mp hj
      have hj' : x < j := lt_of_le_of_ne (T.min'_le j hh.2) (Ne.symm hh.1)
      rcases mem_insert.mp (mem_erase.mp hi).2 with rfl | hi'
      · exact hj'
      · exact (hl i hi').trans hj'
    obtain ⟨B,hB,hhi,hd⟩ := ih T' ht' ha' (ht'.1.trans ht) hca' ho'
    have hpart : A ∪ T = insert y (A' ∪ T') := by
      ext z
      simp only [A',T',mem_union,mem_erase,mem_insert]
      by_cases hzy : z = y
      · subst z; simp [hy]
      by_cases hzx : z = x
      · subst z; simp [hx,hzy]
      simp [hzx,hzy]
    have hlow : ∀ z ∈ A' ∪ T', y < z := by
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · obtain ⟨hne,hz⟩ := mem_erase.mp hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hl _ hy
        · exact lt_of_le_of_ne (A.min'_le z hz) (Ne.symm hne)
      · exact ho _ hy _ (mem_erase.mp hz).2
    refine ⟨B,hB,?_,?_⟩
    · rw [hpart]
      refine ⟨hhi.1.trans (subset_insert _ _),?_⟩
      intro i hi hn j hj
      rcases mem_insert.mp hi with rfl | hi
      · exact hlow j (hhi.1 hj)
      · exact hhi.2 i hi hn j hj
    · have hstep := h _ has hca
      rw [slide hna hl] at hstep
      have hlen : T.card = T'.card + 1 := by
        have := card_pos.mpr hn
        rw [show T' = T.erase x from rfl,card_erase_of_mem hx]
        omega
      rw [hlen]
      exact hd.next hstep

#print axioms path

end GPalette
