import ThreeColourProofs.PaletteShapes

/-!
Empty positions are not removed. "Flat" means that all fibres have size at most one. The second
exceptional form is a flat prefix, a triple, then zeros. The proofs only use the actual
deletions defined in PaletteTone.
-/
namespace GPalette.Mix
open Classical
noncomputable section
variable {L T V U : List ℕ} {a l : ℕ} {b : Fin 2}

def Flat (L : List ℕ) : Prop := ∀ a ∈ L, a ≤ 1

def LastThree (L : List ℕ) : Prop :=
  ∃ U V, L = U ++ 3 :: V ∧ Flat U ∧ V.sum = 0

def Light (L : List ℕ) : Prop := Flat L ∨ LastThree L

theorem flat_cons (ha : a ≤ 1) (h : Flat L) : Flat (a :: L) :=
  List.forall_mem_cons.mpr ⟨ha,h⟩

theorem last_cons (ha : a ≤ 1) (h : LastThree L) : LastThree (a :: L) := by
  obtain ⟨U,V,rfl,hu,hv⟩ := h
  exact ⟨a :: U,V,rfl,flat_cons ha hu,hv⟩

theorem flat_small (h : L.sum ≤ 1) : Flat L :=
  fun _ ha => (mem_le_sum ha).trans h

theorem light_mem (h : Light L) (ha : a ∈ L) : a ≤ 1 ∨ a = 3 := by
  rcases h with h | ⟨U,V,rfl,hu,hv⟩
  · exact .inl (h _ ha)
  rcases List.mem_append.mp ha with h | h
  · exact .inl (hu _ h)
  rcases List.mem_cons.mp h with h | h
  · exact .inr h
  exact .inl ((mem_le_sum h).trans (by omega))

theorem drop_hard (h : ¬Flat L) (hs : 5 ≤ L.sum) :
    ∃ V, Drop L V ∧ ¬Light V := by
  unfold Flat at h
  push Not at h
  obtain ⟨a,ha,hh⟩ := h
  by_cases hk : a ≠ 3 ∧ a < L.sum
  · obtain ⟨V,hV,hv⟩ := Drop.keeping ha hk.2
    exact ⟨V,hV,fun h => hk.1 ((light_mem h hv).resolve_left (by omega))⟩
  obtain ⟨U,T,he⟩ := List.mem_iff_append.mp ha
  have hd : Drop L (U ++ (a-1) :: T) := by
    rw [he]
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ a)] using (Drop.head (a-1) T).left U
  refine ⟨_,hd,fun h => ?_⟩
  have hx := light_mem h (a := a-1) (by simp)
  omega

theorem last_drop (h : LastThree L) (hs : 5 ≤ L.sum) :
    ∃ V, Drop L V ∧ Light V := by
  obtain ⟨U,T,rfl,hu,ht⟩ := h
  rw [List.sum_append,List.sum_cons] at hs
  obtain ⟨V,hV⟩ := Drop.exists (L := U) (by omega)
  exact ⟨_,hV.right (3 :: T),.inr ⟨V,T,rfl,hV.bound hu,ht⟩⟩

def twice (l : ℕ) (T : List ℕ) : ℕ :=
  if l = 0 then if Light T then 2 else 0
  else if T.sum = 0 then 2
  else if T.sum = 1 then 1
  else if T.sum = 2 ∧ Flat T then 0
  else 1 + l % 2

def several (l a : ℕ) (T : List ℕ) (b : Fin 2) : ℕ :=
  if l = 0 then
    if T.sum = 0 then b.val else if T.sum = 1 then 2 else (a+3)%2
  else if a = 0 ∧ T.sum = 0 then 0
  else 1 + (l + (if T.sum = 1 then 1 else 0))%2

def shade (l : ℕ) (b : Fin 2) : List ℕ → ℕ
  | [] => b.val
  | 0 :: T => shade l b T
  | 1 :: T => shade (l+1) b T
  | 2 :: T => twice l T
  | (a+3) :: T => several l a T b

theorem shade_lt (l : ℕ) (b : Fin 2) (L : List ℕ) : shade l b L < 3 := by
  induction L generalizing l with
  | nil => rw [shade]; omega
  | cons a T ih =>
    match a with
    | 0 => exact ih l
    | 1 => exact ih (l+1)
    | 2 => rw [shade]; unfold twice; split_ifs <;> omega
    | a+3 => rw [shade]; unfold several; split_ifs <;> omega

theorem shade_flat (h : Flat L) (l : ℕ) (b : Fin 2) : shade l b L = b.val := by
  induction L generalizing l with
  | nil => rfl
  | cons a T ih =>
    have hh := List.forall_mem_cons.mp h
    match a with
    | 0 => exact ih hh.2 l
    | 1 => exact ih hh.2 (l+1)
    | a+2 => omega

theorem shade_last (h : LastThree L) (hl : 0 < l) (b : Fin 2) : shade l b L = 0 := by
  obtain ⟨U,T,rfl,hu,ht⟩ := h
  induction U generalizing l with
  | nil =>
    change several l 0 T b = 0
    simp [several,ht,show l ≠ 0 by omega]
  | cons a U ih =>
    have hh := List.forall_mem_cons.mp hu
    match a with
    | 0 => exact ih hl hh.2
    | 1 => exact ih (l := l+1) (by omega) hh.2
    | a+2 => omega

theorem shade_zero (hl : 0 < l) (hf : ¬ Flat L) (hz : shade l b L = 0) :
    LastThree L ∨ ∃ V, Drop L V ∧ Flat V := by
  induction L generalizing l with
  | nil => exact False.elim (hf (by simp [Flat]))
  | cons a T ih =>
    by_cases ha : a ≤ 1
    · have hft : ¬Flat T := fun h => hf (flat_cons ha h)
      have hd : shade (l+a) b T = 0 := by
        match a with
        | 0 => exact hz
        | 1 => exact hz
        | a+2 => omega
      rcases ih (by omega : 0 < l+a) hft hd with h | ⟨V,hV,hv⟩
      · exact .inl (last_cons ha h)
      · exact .inr ⟨_,.tail a hV,flat_cons ha hv⟩
    match a with
    | 0 | 1 => omega
    | 2 =>
      change twice l T = 0 at hz
      have ht : Flat T := by
        by_contra ht
        unfold twice at hz
        split_ifs at hz <;> simp_all
      exact .inr ⟨_,.head 1 T,flat_cons le_rfl ht⟩
    | a+3 =>
      change several l a T b = 0 at hz
      have he : a = 0 ∧ T.sum = 0 := by
        unfold several at hz
        split_ifs at hz <;> omega
      rw [he.1]
      exact .inl ⟨[],T,rfl,by simp [Flat],he.2⟩

end
end GPalette.Mix
