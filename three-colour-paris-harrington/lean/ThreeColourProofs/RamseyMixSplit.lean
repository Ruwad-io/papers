import ThreeColourProofs.RamseyMixGrowth

/-!
Two classes of indices. The parity bit forces confinement by an exchange. This step can serve as
the last level in a recursion where j final points have already been removed. The weights are
always the original ones.
-/
namespace GPalette.Mix
open Finset
noncomputable section
variable {n m t N c i j a b d L x y : ℕ} {S A : Nodes} {w : ℕ → ℕ} {g : Paint 2}

def low (b : ℕ) (S : Nodes) := S.filter fun x => x < b
def high (b : ℕ) (S : Nodes) := S.filter fun x => ¬x < b

theorem sizes (b : ℕ) (S : Nodes) : (low b S).card + (high b S).card = S.card :=
  card_filter_add_card_filter_not ..

theorem low_le (h : S ⊆ Ico a L) : (low b S).card ≤ b-a := by
  rw [← Nat.card_Ico]
  apply card_le_card
  intro i hi
  obtain ⟨hi,hb⟩ := mem_filter.mp hi
  exact mem_Ico.mpr ⟨(mem_Ico.mp (h hi)).1,hb⟩

theorem low_range (S : Nodes) : (low b S).card ≤ b := by
  apply le_trans _ (card_range b).le
  apply card_le_card
  exact fun _ hi => mem_range.mpr (mem_filter.mp hi).2

theorem high_le (h : S ⊆ range L) : (high b S).card ≤ L-b := by
  rw [← Nat.card_Ico]
  apply card_le_card
  intro i hi
  obtain ⟨hi,hb⟩ := mem_filter.mp hi
  exact mem_Ico.mpr ⟨le_of_not_gt hb,mem_range.mp (h hi)⟩

def splitBit (b : ℕ) (A : Nodes) : Fin 2 := ⟨(low b A).card % 2,by omega⟩

theorem split_same (hd : 1 ≤ d) (hs : d+1 ≤ S.card)
    (h : Homogeneous d (splitBit b) S) :
    (low b S).card = 0 ∨ (high b S).card = 0 := by
  by_contra! hne
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (low b S).card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (high b S).card by omega)
  obtain ⟨hx,hxb⟩ := mem_filter.mp hx
  obtain ⟨hy,hyb⟩ := mem_filter.mp hy
  have he : x ≠ y := by omega
  have hy' : y ∈ S.erase x := mem_erase.mpr ⟨he.symm,hy⟩
  have hc : d-1 ≤ ((S.erase x).erase y).card := by
    rw [card_erase_of_mem hy',card_erase_of_mem hx]
    omega
  obtain ⟨U,hu,hU⟩ := exists_subset_card_eq hc
  have huS : U ⊆ S := hu.trans ((erase_subset ..).trans (erase_subset ..))
  have hxn : x ∉ U := fun h => notMem_erase x S ((erase_subset ..) (hu h))
  have hyn : y ∉ U := fun h => notMem_erase y _ (hu h)
  obtain ⟨j,hj⟩ := h
  have h1 := congrArg Fin.val (hj (insert x U) (insert_subset hx huS)
    (by rw [card_insert_of_notMem hxn]; omega))
  have h2 := congrArg Fin.val (hj (insert y U) (insert_subset hy huS)
    (by rw [card_insert_of_notMem hyn]; omega))
  change (low b (insert x U)).card%2 = j.val at h1
  change (low b (insert y U)).card%2 = j.val at h2
  have hxn' : x ∉ low b U := fun h => hxn (mem_filter.mp h).1
  unfold low at hxn'
  rw [low,filter_insert,ite_eq_left hxb,card_insert_of_notMem hxn'] at h1
  rw [low,filter_insert,ite_eq_right hyb] at h2
  omega

/-- A large remaining set may have lost j points on the right. -/
def Avoid (w : ℕ → ℕ) (j d a L : ℕ) (g : Paint 2) : Prop :=
  ∀ S ⊆ Ico a L, d+1 ≤ S.card → (∃ i ∈ S, w i ≤ S.card+j) → ¬Homogeneous d g S

theorem split_avoid (hd : 1 ≤ d) (hw : Monotone w)
    (h₁ : b-a+j < w a) (h₂ : L-b+j < w b) :
    Avoid w j d a L (splitBit b) := by
  rintro S hs hc ⟨i,hi,hi'⟩ hh
  have hs' : S ⊆ range L := fun _ h => mem_range.mpr (mem_Ico.mp (hs h)).2
  have sc := sizes b S
  rcases split_same hd hc hh with h | h
  · have hb : b ≤ i := by
      by_contra! hlt
      have := card_pos.mpr (show (low b S).Nonempty from ⟨i,mem_filter.mpr ⟨hi,hlt⟩⟩)
      omega
    have := hw hb
    have := high_le (b := b) hs'
    omega
  · have := hw (mem_Ico.mp (hs hi)).1
    have := low_le (b := b) hs
    omega

theorem split_outer (hd : 1 ≤ d) (hm : d+1 ≤ m) (hw : Monotone w)
    (h₁ : b < m) (h₂ : L-b < w b) : Outer w L m d (splitBit b) := by
  rintro S hs hc ⟨i,hi,hi'⟩ hh
  have sc := sizes b S
  rcases split_same hd (hm.trans hc) hh with h | h
  · have hb : b ≤ i := by
      by_contra! hlt
      have := card_pos.mpr (show (low b S).Nonempty from ⟨i,mem_filter.mpr ⟨hi,hlt⟩⟩)
      omega
    have := hw hb
    have := high_le (b := b) hs
    omega
  · have := low_range (b := b) S
    omega

theorem two_groups (hn : 10 ≤ n) (hm : n+1 ≤ m)
    (hc : 3 ≤ c) (h : PH c m n N) :
    let t := m - 4 + weight n m (m-1)
    (H (n-2))^[t] m < N := by
  have := weight_index hn hm (m-1)
  exact weighted_iterates hn hm
    (split_outer (by omega) hm (weight_mono n m) (b := m-1) (by omega) (by omega)) hc h

end
end GPalette.Mix
#print axioms GPalette.Mix.split_avoid
#print axioms GPalette.Mix.two_groups
