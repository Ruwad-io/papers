import ThreeColourProofs.PaletteTone

/-!
The two large multiplicities n and n−1 are treated separately. The separation result holds for
any number of blocks up to n−2. Empty blocks count in this number.
-/
namespace GPalette
variable {l a n : ℕ} {L T V U : List ℕ} {c : Fin 3}

def faceColor (n : ℕ) (L : List ℕ) (b : Fin 2) : Fin 3 :=
  if n ∈ L then ⟨b.val,by omega⟩
  else if n-1 ∈ L then 2 else ⟨tone 0 L,tone_lt _ _⟩

theorem mem_le_sum (h : a ∈ L) : a ≤ L.sum := by
  obtain ⟨U,T,rfl⟩ := List.mem_iff_append.mp h
  rw [List.sum_append,List.sum_cons]
  omega

theorem Drop.keeping (h : a ∈ L) (hs : a < L.sum) : ∃ V, Drop L V ∧ a ∈ V := by
  obtain ⟨U,T,rfl⟩ := List.mem_iff_append.mp h
  rw [List.sum_append,List.sum_cons] at hs
  by_cases hu : 0 < U.sum
  · obtain ⟨V,hV⟩ := Drop.exists hu
    exact ⟨_,hV.right (a :: T),List.mem_append.mpr (Or.inr (List.mem_cons_self ..))⟩
  obtain ⟨V,hV⟩ := Drop.exists (L := T) (by omega)
  exact ⟨_,(Drop.tail a hV).left U,List.mem_append.mpr (Or.inr (List.mem_cons_self ..))⟩

theorem tone_two (ha : 2 ≤ a) (hs : U.sum+T.sum+l = 2) :
    tone l (U ++ a :: T) < 2 := by
  induction U generalizing l with
  | nil =>
    rw [List.sum_nil] at hs
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [Nat.add_comm 2 b,List.nil_append,tone]
    split <;> (try split) <;> omega
  | cons b U ih =>
    rw [List.sum_cons] at hs
    match b with
    | 0 => exact ih (l := l) (by omega)
    | 1 => exact ih (l := l+1) (by omega)
    | b+2 =>
      rw [List.cons_append,tone,ite_eq_left (by omega)]
      omega

def SameFaces (n : ℕ) (L : List ℕ) (c : Fin 3) : Prop :=
  ∀ V, Drop L V → ∃ b : Fin 2, faceColor n V b = c

theorem no_max (hn : 6 ≤ n) (hs : L.sum = n+1)
    (h : SameFaces n L c) : n ∉ L := by
  intro hi
  obtain ⟨V,hV,hv⟩ := Drop.keeping hi (by omega)
  obtain ⟨b,hb⟩ := h V hV
  rw [faceColor,ite_eq_left hv] at hb
  have hc : c.val < 2 := by rw [← hb]; exact b.isLt
  obtain ⟨U,T,rfl⟩ := List.mem_iff_append.mp hi
  rw [List.sum_append,List.sum_cons] at hs
  have hd : Drop (U ++ n :: T) (U ++ (n-1) :: T) := by
    have hh := (Drop.head (n-1) T).left U
    rwa [Nat.sub_add_cancel (by omega)] at hh
  have hno : n ∉ U ++ (n-1) :: T := by
    intro he
    rcases List.mem_append.mp he with he | he
    · have := mem_le_sum he; omega
    rcases List.mem_cons.mp he with he | he
    · omega
    · have := mem_le_sum he; omega
  obtain ⟨b',hb'⟩ := h _ hd
  rw [faceColor,ite_eq_right hno,ite_eq_left (by simp)] at hb'
  omega

theorem no_second (hn : 6 ≤ n) (hs : L.sum = n+1)
    (h : SameFaces n L c) : n-1 ∉ L := by
  intro hi
  obtain ⟨V,hV,hv⟩ := Drop.keeping hi (by omega)
  have he : n ∉ V := by
    intro he
    have hd := hV.sum
    obtain ⟨U,T,rfl⟩ := List.mem_iff_append.mp he
    rw [List.sum_append,List.sum_cons] at hd
    rcases List.mem_append.mp hv with hv | hv
    · have := mem_le_sum hv; omega
    rcases List.mem_cons.mp hv with hv | hv
    · omega
    · have := mem_le_sum hv; omega
  obtain ⟨b,hb⟩ := h V hV
  rw [faceColor,ite_eq_right he,ite_eq_left hv] at hb
  obtain ⟨U,T,rfl⟩ := List.mem_iff_append.mp hi
  rw [List.sum_append,List.sum_cons] at hs
  have hd : Drop (U ++ (n-1) :: T) (U ++ (n-2) :: T) := by
    have hh := (Drop.head (n-2) T).left U
    rwa [show n-2+1 = n-1 by omega] at hh
  have hno : ∀ a ∈ U ++ (n-2) :: T, a < n-1 := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · have := mem_le_sum ha; omega
    rcases List.mem_cons.mp ha with ha | ha
    · omega
    · have := mem_le_sum ha; omega
  obtain ⟨b',hb'⟩ := h _ hd
  rw [faceColor,ite_eq_right (fun h => by have := hno n h; omega),
    ite_eq_right (fun h => by have := hno (n-1) h; omega)] at hb'
  have ht := tone_two (a := n-2) (l := 0) (U := U) (T := T) (by omega) (by omega)
  have hc : c.val < 2 := by rw [← hb']; exact ht
  omega

theorem faces_pure (hn : 6 ≤ n) (hs : L.sum = n+1) (hl : L.length+2 ≤ n)
    (h : SameFaces n L c) : n+1 ∈ L := by
  by_contra hm
  have hm' := no_max hn hs h
  have hm'' := no_second hn hs h
  have hb : ∀ a ∈ L, a ≤ n-2 := by
    intro a ha
    have := mem_le_sum ha
    have h1 : a ≠ n+1 := fun e => hm (e ▸ ha)
    have h2 : a ≠ n := fun e => hm' (e ▸ ha)
    have h3 : a ≠ n-1 := fun e => hm'' (e ▸ ha)
    omega
  apply tone_separates (l := 0) (c := c.val) (L := L) (by omega)
    (fun a ha => by have := hb a ha; omega) _ (by omega)
  intro V hV
  obtain ⟨b,hb'⟩ := h V hV
  have hh := hV.bound hb
  rw [faceColor,ite_eq_right (fun h => by have := hh n h; omega),
    ite_eq_right (fun h => by have := hh (n-1) h; omega)] at hb'
  exact congrArg Fin.val hb'

#print axioms no_max
#print axioms no_second
#print axioms faces_pure

end GPalette
