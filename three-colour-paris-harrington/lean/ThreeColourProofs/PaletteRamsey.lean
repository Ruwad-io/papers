import ThreeColourProofs.PaletteReservoir

/-!
An explicit Ramsey bound for all positive arities. Dimension zero does not occur.
-/
namespace GPalette
open Finset
variable {d n q m t : ℕ} {S A B D : Nodes} {f : Paint q}

def ramsey : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => n
  | 1, n, q => q*(n-1)+1
  | d+2, n, q =>
    let t := ramsey (d+1) n q
    (t+1) * q^(t^(d+2))

theorem ramsey_pos (hd : 1 ≤ d) (hq : 1 ≤ q) : 0 < ramsey d n q := by
  match d with
  | 1 => rw [ramsey]; omega
  | d+2 =>
    rw [ramsey]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hq)

theorem ramsey_one (f : Paint q) (S : Nodes) (hc : ramsey 1 n q ≤ S.card) :
    ∃ U ⊆ S, U.card = n ∧ Homogeneous 1 f U := by
  let g : ℕ → Fin q := fun i => f {i}
  have hh : (univ : Finset (Fin q)).card * (n-1) < S.card := by
    rw [card_univ,Fintype.card_fin]
    rw [ramsey] at hc
    exact hc
  obtain ⟨j,_,hj⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := g) (fun _ _ => mem_univ _) hh
  obtain ⟨U,hu,hU⟩ := exists_subset_card_eq
    (show n ≤ (S.filter (fun x => g x = j)).card by omega)
  refine ⟨U,hu.trans (filter_subset _ _),hU,j,?_⟩
  intro V hv hV
  obtain ⟨x,rfl⟩ := card_eq_one.mp hV
  exact (mem_filter.mp (hu (singleton_subset_iff.mp hv))).2

theorem ramsey_step (hd : 1 ≤ d) (hq : 1 ≤ q)
    (ih : ∀ (g : Paint q) (V : Nodes), ramsey d n q ≤ V.card →
      ∃ U ⊆ V, U.card = n ∧ Homogeneous d g U)
    (f : Paint q) (S : Nodes) (hc : ramsey (d+1) n q ≤ S.card) :
    ∃ U ⊆ S, U.card = n ∧ Homogeneous (d+1) f U := by
  let t := ramsey d n q
  have hb : fuel (q^(t^d)) t ≤ S.card := by
    unfold fuel t
    rw [← pow_mul,← pow_succ]
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [Nat.add_comm 1 e] at hc ⊢
    exact hc
  have ho : Before ∅ S := by simp [Before]
  have h : Coherent d f ∅ S := by
    intro U hu hU
    have := card_le_card hu
    rw [card_empty] at this
    omega
  obtain ⟨A,B,hAB,hA,hB,he⟩ := reservoir hq ho h (by simp) hb
  obtain ⟨b,hb⟩ := hB
  have ha : A ⊆ S := by
    rw [empty_union] at hAB
    exact subset_union_left.trans hAB
  obtain ⟨U,hu,hU,j,hj⟩ := ih (fun X => f (insert b X)) A hA.ge
  refine ⟨U,hu.trans ha,hU,j,?_⟩
  intro V hv hV
  have hne : V.Nonempty := card_pos.mp (by omega)
  let x := V.max' hne
  have hx : x ∈ V := V.max'_mem hne
  have hvx := (erase_subset x V).trans hv
  have hvc : (V.erase x).card = d := by rw [card_erase_of_mem hx,hV]; omega
  have hex := he (V.erase x) (hvx.trans hu) hvc x (mem_union_left _ (hu (hv hx)))
    (fun _ hi => V.lt_max'_of_mem_erase_max' hne hi) b hb
  rw [insert_erase hx] at hex
  exact hex.trans (hj _ hvx hvc)

theorem ramsey_exists (hd : 1 ≤ d) (hq : 1 ≤ q) (f : Paint q)
    (S : Nodes) (hc : ramsey d n q ≤ S.card) :
    ∃ U ⊆ S, U.card = n ∧ Homogeneous d f U := by
  induction d generalizing S f with
  | zero => omega
  | succ d ih =>
    by_cases hz : d = 0
    · subst d; exact ramsey_one f S hc
    exact ramsey_step (by omega) hq (ih (by omega)) f S hc

theorem ramsey_on (hd : 1 ≤ d) (hq : 1 ≤ q) (f : Paint q) (D : Nodes) :
    RamseyOn d n (ramsey d n q) f D :=
  fun S _ hc => ramsey_exists hd hq f S hc

theorem binary_test (hd : 1 ≤ d) (hdn : d < n) (hq : 1 ≤ q)
    (hc : ramsey d n q ≤ S.card) (h : Homogeneous n (test d f) S) :
    Homogeneous d f S := boolean_local hdn h (ramsey_exists hd hq f S hc)

#print axioms ramsey_one
#print axioms ramsey_step
#print axioms ramsey_exists
#print axioms binary_test

end GPalette
