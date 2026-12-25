import ThreeColourProofs.PaletteRamsey
import ThreeColourProofs.PaletteCompress
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
Two colours and minimum size n+1. A finite Ramsey number for sets of size n bounds
the witness, so no fast-growing function is needed. The colour of S ∪ W with S below
n+2 and W in a homogeneous tail depends on S only. Unless a large homogeneous set
mixes the two parts, this colour depends only on the size of S.
-/
namespace GPalette
open Finset Classical
noncomputable section
variable {n N k q : ℕ} {S A B V W Z H K : Nodes}

def Initial (P V : Nodes) := P ⊆ V ∧ ∀ x ∈ P, ∀ y ∈ V, y ∉ P → x < y

theorem Initial.unique (ha : Initial A V) (hb : Initial B V) (hc : A.card = B.card) :
    A = B := by
  apply eq_of_subset_of_card_le _ hc.ge
  intro x hx
  by_contra hn
  obtain ⟨y,hy,hy'⟩ := not_subset.mp (fun h : B ⊆ A =>
    hn ((eq_of_subset_of_card_le h hc.le).symm ▸ hx))
  exact lt_asymm (ha.2 x hx y (hb.1 hy) hy') (hb.2 y hy x (ha.1 hx) hn)

def low (V : Nodes) (k : ℕ) : Nodes :=
  if h : ∃ P, Initial P V ∧ P.card = k then h.choose else ∅

theorem low_eq (h : Before W Z) : low (W ∪ Z) W.card = W := by
  have hi : Initial W (W ∪ Z) := ⟨subset_union_left,fun x hx y hy hn =>
    h x hx y ((mem_union.mp hy).resolve_left hn)⟩
  have he : ∃ P, Initial P (W ∪ Z) ∧ P.card = W.card := ⟨W,hi,rfl⟩
  unfold low
  split_ifs
  exact he.choose_spec.1.unique hi he.choose_spec.2

abbrev Table (n : ℕ) := {S // S ∈ (range (n+2)).powerset} → Fin 2

theorem table_card (n : ℕ) : Fintype.card (Table n) = 2^2^(n+2) := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_powerset,card_range]

/-- A homogeneous tail makes the colour a function of the part below n+2. -/
theorem uniform_tail (f : Paint 2) (R : Nodes)
    (hR : ramsey n (2*n) (2^2^(n+2)) ≤ R.card) (hn : 1 ≤ n) :
    ∃ H ⊆ R, H.card = n ∧ ∃ c : Nodes → Fin 2,
      ∀ S ⊆ range (n+2), ∀ W ⊆ H, S.card+W.card = n → f (S ∪ W) = c S := by
  let e := Fintype.equivFinOfCardEq (table_card n)
  let g : Paint (2^2^(n+2)) := fun V => e fun S => f (S.1 ∪ low V (n-S.1.card))
  obtain ⟨U,hu,hU,j,hj⟩ := ramsey_exists hn (Nat.pow_pos (by omega)) g R hR
  obtain ⟨H,T,he,hT,hH,hb⟩ := peel (S := U) (m := n) (by omega)
  have h1 : H ⊆ U := he ▸ subset_union_left
  have h2 : T ⊆ U := he ▸ subset_union_right
  refine ⟨H,h1.trans hu,by omega,
    fun S => if hs : S ∈ (range (n+2)).powerset then e.symm j ⟨S,hs⟩ else 0,?_⟩
  intro S hs W hw hc
  obtain ⟨Z,hz,hZ⟩ := exists_subset_card_eq (show S.card ≤ T.card by omega)
  have ho : Before W Z := fun x hx y hy => hb x (hw hx) y (hz hy)
  have hd : Disjoint W Z := disjoint_left.mpr fun x hx hy => lt_irrefl _ (ho x hx x hy)
  have hh := hj (W ∪ Z) (union_subset (hw.trans h1) (hz.trans h2))
    (by rw [card_union_of_disjoint hd]; omega)
  have hs' := mem_powerset.mpr hs
  change f (S ∪ W) = if hs : S ∈ (range (n+2)).powerset then e.symm j ⟨S,hs⟩ else 0
  rw [dite_eq_left hs',← hh,Equiv.symm_apply_apply,show n-S.card = W.card by omega,low_eq ho]

theorem binary_diagonal (hn : 1 ≤ n) :
    PH 2 (n+1) n (n+2+ramsey n (2*n) (2^2^(n+2))) := by
  intro f
  let M := n+2+ramsey n (2*n) (2^2^(n+2))
  obtain ⟨H,hH,hHc,c,hc⟩ := uniform_tail (n := n) f (Ico (n+2) M)
    (by rw [Nat.card_Ico]; omega) hn
  have hK : range (n+2) ⊆ range M := range_mono (by omega)
  have hHM : H ⊆ range M := fun x hx => mem_range.mpr (mem_Ico.mp (hH hx)).2
  have hdis : ∀ {T W : Nodes}, T ⊆ range (n+2) → W ⊆ H → Disjoint T W := by
    intro T W ht hw
    refine disjoint_left.mpr fun x hx hy => ?_
    have := mem_range.mp (ht hx)
    have := (mem_Ico.mp (hH (hw hy))).1
    omega
  by_contra hno
  have key : ∀ t ≤ n, ∃ i, ∀ T ⊆ range (n+2), T.card = t → c T = i := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨c ∅,fun T _ h => by rw [card_eq_zero.mp h]⟩
    | succ t ih =>
      intro ht
      obtain ⟨i,hi⟩ := ih (by omega)
      have hne : ∀ T ⊆ range (n+2), T.card = t+1 → c T ≠ i := by
        intro T hT hTc hci
        obtain ⟨W,hw,hW⟩ := exists_subset_card_eq (show n-t ≤ H.card by omega)
        have hd := hdis hT hw
        have hX : (T ∪ W).card = n+1 := by rw [card_union_of_disjoint hd]; omega
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
        refine hno ⟨T ∪ W,union_subset (hT.trans hK) (hw.trans hHM),hX.ge,
          ⟨x,mem_union_left _ hx,?_⟩,i,?_⟩
        · have := mem_range.mp (hT hx); omega
        intro A ha hA
        obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card
          (show A.card < (T ∪ W).card by omega)
        have hAe : A = (T ∪ W).erase y := eq_of_subset_of_card_le
          (fun z hz => mem_erase.mpr ⟨fun h => hy' (h ▸ hz),ha hz⟩)
          (by rw [card_erase_of_mem hy]; omega)
        rw [hAe,erase_union_distrib]
        rcases mem_union.mp hy with h|h
        · have hyw : y ∉ W := disjoint_left.mp hd h
          have h3 := card_erase_of_mem h
          rw [erase_eq_of_notMem hyw,hc _ ((erase_subset _ _).trans hT) _ hw (by omega)]
          exact hi _ ((erase_subset _ _).trans hT) (by omega)
        · have hyt : y ∉ T := disjoint_right.mp hd h
          have h3 := card_erase_of_mem h
          rw [erase_eq_of_notMem hyt,hc _ hT _ ((erase_subset _ _).trans hw) (by omega)]
          exact hci
      refine ⟨⟨1-i.val,by omega⟩,fun T hT hTc => ?_⟩
      have h1 := hne T hT hTc
      apply Fin.ext
      have : (c T).val ≠ i.val := fun h => h1 (Fin.ext h)
      change (c T).val = 1-i.val
      omega
  obtain ⟨i,hi⟩ := key n le_rfl
  refine hno ⟨range (n+2),hK,by rw [card_range]; omega,
    ⟨0,mem_range.mpr (by omega),Nat.zero_le _⟩,i,?_⟩
  intro A ha hA
  have := hc A ha ∅ (empty_subset _) (by rw [hA,card_empty,Nat.add_zero])
  rw [union_empty] at this
  exact this.trans (hi A ha hA)

end
end GPalette
#print axioms GPalette.uniform_tail
#print axioms GPalette.binary_diagonal
