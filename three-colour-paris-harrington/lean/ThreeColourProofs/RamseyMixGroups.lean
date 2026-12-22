import ThreeColourProofs.RamseyMixSupport
import ThreeColourProofs.RamseyMixPrice

/-!
The weight at the first index after zero already pays for 2m−3 groups up to one unit. With m+1
groups one gets the full second successor at the same argument m.
-/
namespace GPalette.Mix
open Finset
noncomputable section
variable {n m q₀ q₁ j d N c i : ℕ} {w q : ℕ → ℕ}

theorem groups_cover (hle : q₀ ≤ q₁) (hi : i ∈ Ico (q q₀) (q q₁)) :
    ∃ k ∈ Ico q₀ q₁, i ∈ Ico (q k) (q (k+1)) := by
  induction q₁, hle using Nat.le_induction with
  | base => simp at hi
  | succ k hk ih =>
    obtain ⟨hl,hh⟩ := mem_Ico.mp hi
    by_cases h : q k ≤ i
    · exact ⟨k,mem_Ico.mpr ⟨hk,by omega⟩,mem_Ico.mpr ⟨h,hh⟩⟩
    obtain ⟨x,hx,hx'⟩ := ih (mem_Ico.mpr ⟨hl,by omega⟩)
    obtain ⟨hx,hxl⟩ := mem_Ico.mp hx
    exact ⟨x,mem_Ico.mpr ⟨hx,by omega⟩,hx'⟩

theorem support_avoid (hd : 2 ≤ d) (hw : Monotone w) (hle : q₀ ≤ q₁)
    (hbig : 2*d+j ≤ w (q q₀)) (hcount : q₁-q₀+j < w (q q₀))
    (hroom : ∀ i, q₀ ≤ i → i < q₁ → q (i+1)-q i+j < w (q i)) :
    ∃ g, Avoid w j d (q q₀) (q q₁) g := by
  let p : ℕ → ℕ := fun x =>
    if h : x ∈ Ico (q q₀) (q q₁) then (groups_cover hle h).choose else 0
  have hp : ∀ x ∈ Ico (q q₀) (q q₁), p x ∈ Ico q₀ q₁ ∧ x ∈ Ico (q (p x)) (q (p x+1)) := by
    intro x hx
    dsimp [p]
    rw [dite_eq_left hx]
    exact (groups_cover hle hx).choose_spec
  refine ⟨supportBit p,?_⟩
  rintro S hs _ ⟨x,hx,hxc⟩ ⟨c,hc⟩
  have ha := hw (mem_Ico.mp (hs hx)).1
  have he : S.image p ⊆ Ico q₀ q₁ := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact (hp _ (hs hy)).1
  have hcard := card_le_card he
  rw [Nat.card_Ico] at hcard
  obtain ⟨k,hk⟩ := support_pure hd (by omega) hc (by omega)
  obtain ⟨h₁,h₂⟩ := hp x (hs hx)
  rw [hk _ hx] at h₁ h₂
  have hh := hw (mem_Ico.mp h₂).1
  have hb := hroom k (mem_Ico.mp h₁).1 (mem_Ico.mp h₁).2
  have hz : S ⊆ Ico (q k) (q (k+1)) := by
    intro y hy
    rw [← hk _ hy]
    exact (hp _ (hs hy)).2
  have hz' := card_le_card hz
  rw [Nat.card_Ico] at hz'
  omega

theorem boundary_step (n m i : ℕ) :
    boundary n m (i+2) = (fun x => (H (n-2))^[x] m)^[i] (m+2) + 2 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [boundary,ih,Nat.add_sub_cancel,Function.iterate_succ_apply']

theorem boundary_one (hn : 10 ≤ n) (hm : n+1 ≤ m) (hi : 1 ≤ i) :
    boundary n m (i+1) - boundary n m i + 1 < weight n m (boundary n m i) := by
  match i with
  | 0 => omega
  | 1 => exact boundary_room hn hm hi (by omega)
  | i+2 =>
    have he := boundary_ge hn hm (i+2)
    obtain ⟨k,hk⟩ : ∃ k, boundary n m (i+2) = k+2 :=
      ⟨boundary n m (i+2)-2,by omega⟩
    rw [boundary,hk,Nat.add_sub_cancel,weight]
    have := H_iterate_ge (n-2) k m
    omega

theorem many_outer (hn : 10 ≤ n) (hm : n+1 ≤ m) (hi : i+2 < 2*m-2) :
    ∃ g, Outer (weight n m) (boundary n m (i+2)) m n g := by
  obtain ⟨g,hg⟩ := support_avoid (w := weight n m) (q := boundary n m)
    (j := 1) (d := n-1) (q₀ := 1) (q₁ := i+2)
    (by omega) (weight_mono n m) (by omega)
    (by rw [boundary,weight]; omega) (by rw [boundary,weight]; omega)
    (fun _ hx _ => boundary_one hn hm hx)
  rw [boundary] at hg
  refine ⟨liftBit 1 g,?_⟩
  intro S hs hc he
  apply avoid_lift (a := 0) (b := 1) (j := 0) (by omega : 3 ≤ n)
    (weight_mono n m) (.inl (by omega)) hg S _ (hm.trans hc) he
  exact fun _ hx => mem_Ico.mpr ⟨Nat.zero_le _,mem_range.mp (hs hx)⟩

theorem many_iterates (hn : 10 ≤ n) (hm : n+1 ≤ m)
    (hi : i+2 < 2*m-2) (hi' : 1 ≤ i) (hc : 3 ≤ c) (h : PH c m n N) :
    H (n-2) (H (n-2) ((nextLevel n)^[i+1] m)) < N := by
  obtain ⟨g,hg⟩ := many_outer hn hm hi
  rw [boundary_step] at hg
  have hmar := jump_margin hn hm (i-1)
  rw [Nat.sub_add_cancel hi'] at hmar
  rw [Function.iterate_succ_apply']
  exact (jump_covers hn m hmar).trans_lt (weighted_iterates hn hm hg hc h)

def secondLevel (n x : ℕ) := (nextLevel n)^[x+1] x

theorem second_iterates (hn : 10 ≤ n) (hm : n+1 ≤ m)
    (hc : 3 ≤ c) (h : PH c m n N) : H (n-2) (H (n-2) (secondLevel n m)) < N :=
  many_iterates hn hm (by omega) (by omega) hc h

end
end GPalette.Mix
#print axioms GPalette.Mix.support_avoid
#print axioms GPalette.Mix.many_iterates
#print axioms GPalette.Mix.second_iterates
