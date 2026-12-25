import ThreeColourProofs.PaletteBase

/-!
Zeros stay in the list of counts. A singleton adds one to the initial counter ℓ. The first
repeated group and the sum of the tail determine the colour when no group reaches n−1.
-/
namespace GPalette
variable {l c a n : ℕ} {L T V U : List ℕ}

def tone (l : ℕ) : List ℕ → ℕ
  | [] => 1 + l % 2
  | 0 :: t => tone l t
  | 1 :: t => tone (l+1) t
  | (a+2) :: t => if l = 0 then (a+2)%2 else 1 + (l + (if t.sum = 1 then 1 else 0))%2

theorem tone_lt (l : ℕ) (L : List ℕ) : tone l L < 3 := by
  induction L generalizing l with
  | nil => rw [tone]; omega
  | cons a t ih =>
    match a with
    | 0 => exact ih l
    | 1 => exact ih (l+1)
    | a+2 => rw [tone]; split <;> omega

theorem tone_pos (hl : 0 < l) (L : List ℕ) : 0 < tone l L := by
  induction L generalizing l with
  | nil => rw [tone]; omega
  | cons a t ih =>
    match a with
    | 0 => exact ih hl
    | 1 => exact ih (by omega)
    | a+2 => rw [tone,ite_eq_right (by omega)]; omega

inductive Drop : List ℕ → List ℕ → Prop
  | head (a : ℕ) (T : List ℕ) : Drop ((a+1) :: T) (a :: T)
  | tail (a : ℕ) {L V : List ℕ} : Drop L V → Drop (a :: L) (a :: V)

theorem Drop.sum (h : Drop L V) : L.sum = V.sum+1 := by
  induction h with
  | head => simp only [List.sum_cons]; omega
  | tail _ _ ih => simp only [List.sum_cons]; omega

theorem Drop.exists (h : 0 < L.sum) : ∃ V, Drop L V := by
  induction L with
  | nil => simp at h
  | cons a t ih =>
    cases a with
    | zero =>
      obtain ⟨V,hV⟩ := ih (by simpa using h)
      exact ⟨_,.tail 0 hV⟩
    | succ a => exact ⟨_,.head a t⟩

theorem Drop.left (U : List ℕ) (h : Drop L V) : Drop (U++L) (U++V) := by
  induction U with
  | nil => exact h
  | cons a _ ih => exact .tail a ih

theorem Drop.right (T : List ℕ) (h : Drop L V) : Drop (L++T) (V++T) := by
  induction h with
  | head a _ => exact .head a _
  | tail a _ ih => exact .tail a ih

theorem Drop.bound (h : Drop L V) (hb : ∀ a ∈ L, a ≤ n) : ∀ a ∈ V, a ≤ n := by
  induction h with
  | head a t =>
    simp only [List.forall_mem_cons] at hb ⊢
    exact ⟨by omega,hb.2⟩
  | tail _ _ ih =>
    simp only [List.forall_mem_cons] at hb ⊢
    exact ⟨hb.1,ih hb.2⟩

theorem Drop.split (h : Drop L V) :
    ∃ U a T, L = U ++ (a+1) :: T ∧ V = U ++ a :: T := by
  induction h with
  | head a T => exact ⟨[],a,T,rfl,rfl⟩
  | tail b _ ih =>
    obtain ⟨U,a,T,rfl,rfl⟩ := ih
    exact ⟨b :: U,a,T,rfl,rfl⟩

/-- A list with at least three more points than blocks has two deletions of different colours unless
it is pure. The counter l stands for the singletons already passed. -/
theorem tone_separates (hs : L.length+3 ≤ L.sum)
    (hm : ∀ a ∈ L, a < L.sum+l)
    (h : ∀ V, Drop L V → tone l V = c)
    (hp : 0 < l → tone (l-1) L = c) : False := by
  induction L generalizing l with
  | nil => simp at hs
  | cons a T ih =>
    simp only [List.length_cons,List.sum_cons] at hs
    simp only [List.forall_mem_cons,List.sum_cons] at hm
    match a with
    | 0 =>
      exact ih (l := l) (by omega) (fun b hb => by have := hm.2 b hb; omega)
        (fun V hd => h (0 :: V) (.tail 0 hd)) (fun hl => hp hl)
    | 1 =>
      apply ih (l := l+1) (by omega) (fun b hb => by have := hm.2 b hb; omega)
        (fun _ hd => h _ (.tail 1 hd))
      intro _
      rw [Nat.add_sub_cancel]
      exact h (0 :: T) (.head 0 T)
    | a+2 =>
      have h1 := h _ (.head (a+1) T)
      by_cases hl : l = 0
      · subst l
        obtain ⟨V,hV⟩ := Drop.exists (L := T) (by omega)
        have h2 := h _ (.tail (a+2) hV)
        rw [tone,ite_eq_left rfl] at h2
        cases a with
        | zero =>
          change tone 1 T = c at h1
          change 0 = c at h2
          have := tone_pos (l := 1) (by omega) T
          omega
        | succ a =>
          rw [tone,ite_eq_left rfl] at h1
          omega
      have hh := hp (by omega)
      rw [tone] at hh
      cases a with
      | zero =>
        obtain ⟨V,hV⟩ := Drop.exists (L := T) (by omega)
        have h2 := h _ (.tail 2 hV)
        have hd := hV.sum
        have hts : T.sum ≠ 1 := by omega
        have hvs : V.sum ≠ 1 := by
          cases T with
          | nil => simp at hs
          | cons x t => rw [List.length_cons] at hs; omega
        rw [tone,ite_eq_right hl,ite_eq_right hvs] at h2
        rw [ite_eq_right hts] at hh
        split at hh <;> omega
      | succ a =>
        rw [tone,ite_eq_right hl] at h1
        by_cases ht : T.sum = 1
        · obtain ⟨V,hV⟩ := Drop.exists (L := T) (by omega)
          have h2 := h _ (.tail (a+1+2) hV)
          have hd := hV.sum
          rw [tone,ite_eq_right hl,ite_eq_right (show V.sum ≠ 1 by omega)] at h2
          rw [ite_eq_left ht] at h1
          omega
        rw [ite_eq_right ht] at hh h1
        split at hh <;> omega

#print axioms tone_separates

end GPalette
