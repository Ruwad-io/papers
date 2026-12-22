import ThreeColourProofs.PaletteBase

/-!
The binary test only looks at constancy on the d-subsets. One n-subset that passes the test is
enough when the colour is constant on all n-subsets. An exchange of one point then links two
d-subsets whose union has at most d+1 elements.
-/
namespace GPalette
open Finset
variable {m n k u v : ℕ} {S A B T P R : Nodes} {f : Paint k} {c : Fin 3}

def test (m : ℕ) (f : Paint k) (S : Nodes) : Fin 2 :=
  if ∃ j : Fin k, ∀ A ∈ S.powersetCard m, f A = j then 1 else 0

theorem test_yes : test m f S = 1 ↔ Homogeneous m f S := by
  simp [test,Homogeneous,Mono,mem_powersetCard,and_imp]

theorem exchange (hd : m < n) (hs : n ≤ S.card)
    (h : ∀ U ⊆ S, U.card = n → Homogeneous m f U)
    (ha : A ⊆ S) (hb : B ⊆ S) (hca : A.card = m) (hcb : B.card = m) :
    f A = f B := by
  generalize he : (A \ B).card = t
  induction t using Nat.strong_induction_on generalizing A with
  | ind t ih =>
    by_cases hab : A ⊆ B
    · rw [eq_of_subset_of_card_le hab (by omega)]
    obtain ⟨x,hx,hxb⟩ := not_subset.mp hab
    have hba : ¬B ⊆ A := fun h' => hab (eq_of_subset_of_card_le h' (by omega)).symm.subset
    obtain ⟨y,hy,hya⟩ := not_subset.mp hba
    let A' := (insert y A).erase x
    have hcnt : (insert y A).card = m+1 := by rw [card_insert_of_notMem hya,hca]
    have hsub : insert y A ⊆ S := insert_subset (hb hy) ha
    obtain ⟨U,hu,hU,hc⟩ := exists_subsuperset_card_eq hsub (show (insert y A).card ≤ n by omega) hs
    obtain ⟨j,hj⟩ := h U hU hc
    have hA' : A'.card = m := by
      unfold A'
      rw [card_erase_of_mem (mem_insert_of_mem hx),hcnt]
      omega
    have hA's : A' ⊆ insert y A := erase_subset _ _
    have hlt : A' \ B ⊂ A \ B := by
      apply (ssubset_iff_of_subset _).mpr
      · exact ⟨x,mem_sdiff.mpr ⟨hx,hxb⟩,fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl⟩
      · intro z hz
        obtain ⟨hz,hzb⟩ := mem_sdiff.mp hz
        rcases mem_insert.mp (hA's hz) with rfl | hz
        · exact False.elim (hzb hy)
        · exact mem_sdiff.mpr ⟨hz,hzb⟩
    calc
      f A = j := hj A ((subset_insert _ _).trans hu) hca
      _ = f A' := (hj A' (hA's.trans hu) hA').symm
      _ = f B := ih _ ((card_lt_card hlt).trans_eq he) (hA's.trans hsub) hA' rfl

theorem propagate (hd : m < n) (hs : n ≤ S.card)
    (h : ∀ U ⊆ S, U.card = n → Homogeneous m f U) : Homogeneous m f S := by
  obtain ⟨B,hb,hc⟩ := exists_subset_card_eq (show m ≤ S.card by omega)
  exact ⟨f B,fun A ha hA => exchange hd hs h ha hb hA hc⟩

theorem boolean_local (hd : m < n) (h : Homogeneous n (test m f) S)
    (hh : ∃ U ⊆ S, U.card = n ∧ Homogeneous m f U) : Homogeneous m f S := by
  obtain ⟨U,hu,hc,hm⟩ := hh
  obtain ⟨j,hj⟩ := h
  have he : j = 1 := (hj U hu hc).symm.trans (test_yes.mpr hm)
  exact propagate hd (hc.ge.trans (card_le_card hu))
    (fun V hv hv' => test_yes.mp ((hj V hv hv').trans he))

def RamseyOn (m n R : ℕ) (f : Paint k) (D : Nodes) : Prop :=
  ∀ S ⊆ D, R ≤ S.card → ∃ U ⊆ S, U.card = n ∧ Homogeneous m f U

theorem boolean_transfer {R : ℕ} {D : Nodes} (hd : m < n)
    (hr : RamseyOn m n R f D) (hs : S ⊆ D) (hc : R ≤ S.card)
    (h : Homogeneous n (test m f) S) :
    Homogeneous m f S := boolean_local hd h (hr S hs hc)

#print axioms exchange
#print axioms boolean_local
#print axioms boolean_transfer

end GPalette
