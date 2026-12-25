import ThreeColourProofs.RamseyUpper

/-!
A cover by k cells, each small relative to its own least element.
A binary large-set obstruction plus a ban on a (k+1)-clique of
one specified colour costs at most k cells.
-/
namespace GPalette.Pair
open DescentPH GCut Finset Upper
noncomputable section
open scoped Classical

variable {q k l m n d s p x : ℕ} {S T U : Nodes} {f : Paint 2} {c : Fin 2}

def cells (k : ℕ) (S : Nodes) : Prop :=
  ∃ a : ℕ → ℕ, ∀ x ∈ S, a x < k ∧ (S.filter (fun y => a y = a x)).card ≤ ramsey 2 x 2

theorem cells.empty (k : ℕ) : cells k ∅ := ⟨fun _ => 0,by simp⟩

theorem cells.one (h : ∀ x ∈ S, S.card ≤ ramsey 2 x 2) : cells 1 S :=
  ⟨fun _ => 0,fun x hx => ⟨Nat.zero_lt_one,by simpa using h x hx⟩⟩

theorem cells.join (hS : cells k S) (hT : cells l T) : cells (k+l) (S ∪ T) := by
  obtain ⟨a,ha⟩ := hS
  obtain ⟨b,hb⟩ := hT
  let g (x : ℕ) := if x ∈ T then k+b x else a x
  refine ⟨g,fun x hx => ?_⟩
  by_cases hxT : x ∈ T
  · have eq : g x = k+b x := ite_eq_left hxT
    have := (hb _ hxT).1
    refine ⟨by omega,(card_le_card ?_).trans (hb x hxT).2⟩
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    by_cases hyT : y ∈ T
    · have eq' : g y = k+b y := ite_eq_left hyT
      exact mem_filter.mpr ⟨hyT,by omega⟩
    have eq' : g y = a y := ite_eq_right hyT
    have := (ha y ((mem_union.mp hy).resolve_right hyT)).1
    omega
  · have hxS := (mem_union.mp hx).resolve_right hxT
    have eq : g x = a x := ite_eq_right hxT
    have := (ha _ hxS).1
    refine ⟨by omega,(card_le_card ?_).trans (ha x hxS).2⟩
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    by_cases hyT : y ∈ T
    · have eq' : g y = k+b y := ite_eq_left hyT
      omega
    have eq' : g y = a y := ite_eq_right hyT
    exact mem_filter.mpr ⟨(mem_union.mp hy).resolve_right hyT,by omega⟩

theorem join_vertex (h : Mono 2 f S c) (hp : ∀ x ∈ S, x ≠ p → f {p,x} = c) :
    Mono 2 f (insert p S) c := by
  intro V hV hv
  by_cases hvp : p ∈ V
  · have he : (V.erase p).card = 1 := by rw [card_erase_of_mem hvp,hv]
    obtain ⟨x,hx⟩ := card_eq_one.mp he
    have hxp := mem_erase.mp (show x ∈ V.erase p by simp [hx])
    rw [← insert_erase hvp,hx]
    exact hp x ((mem_insert.mp (hV hxp.2)).resolve_left hxp.1) hxp.1
  exact h V (fun _ hi => (mem_insert.mp (hV hi)).resolve_left (fun e => hvp (e ▸ hi))) hv

theorem cells_of_no_clique (hlo : ∀ x ∈ S, m ≤ x) (hk : k+1 ≤ m)
    (hbad : ∀ Y ⊆ S, m ≤ Y.card → Large Y → ¬Homogeneous 2 f Y)
    (hcl : ∀ Y ⊆ S, k+1 ≤ Y.card → ¬Mono 2 f Y c) : cells k S := by
  induction k generalizing S with
  | zero =>
    suffices S = ∅ by rw [this]; exact cells.empty _
    apply eq_empty_of_forall_notMem
    intro i hi
    apply hcl {i} (singleton_subset_iff.mpr hi) (by simp)
    intro Y hY hy
    have := card_le_card hY
    rw [card_singleton] at this
    omega
  | succ k ih =>
    by_cases he : S.Nonempty
    · let p := S.min' he
      have hp : p ∈ S := S.min'_mem he
      let B := (S.erase p).filter (fun y => f {p,y} = c)
      have hB : B ⊆ S := (filter_subset _ _).trans (erase_subset ..)
      have hcc : ∀ Y ⊆ B, k+1 ≤ Y.card → ¬Mono 2 f Y c := by
        intro Y hY hy h
        have hn : p ∉ Y := fun hi => (mem_erase.mp (mem_filter.mp (hY hi)).1).1 rfl
        apply hcl _ (insert_subset hp (hY.trans hB))
        · rw [card_insert_of_notMem hn]; omega
        exact join_vertex h (fun _ hj _ => (mem_filter.mp (hY hj)).2)
      have H := ih (fun _ hi => hlo _ (hB hi)) (by omega)
        (fun Y hY => hbad Y (hY.trans hB)) hcc
      have hA : cells 1 (S \ B) := by
        apply cells.one
        intro x hx
        have hxS := (mem_sdiff.mp hx).1
        have hp' : p ≤ x := min'_le _ _ hxS
        have hmx := hlo x hxS
        by_contra! h
        obtain ⟨Y,hY,hy,j,hj⟩ := ramsey_exists (by decide : 1 ≤ 2) (by decide) f _ h.le
        have hs : Y ⊆ S := hY.trans sdiff_subset
        by_cases hjc : j = c
        · exact hcl Y hs (by omega) (hjc ▸ hj)
        apply hbad _ (insert_subset hp hs)
        · exact (hmx.trans_eq hy.symm).trans (card_le_card (subset_insert ..))
        · exact ⟨p,mem_insert_self ..,(hp'.trans_eq hy.symm).trans (card_le_card (subset_insert ..))⟩
        refine ⟨j,join_vertex hj ?_⟩
        intro z hz hzp
        have hne : f {p,z} ≠ c :=
          fun e => (mem_sdiff.mp (hY hz)).2 (mem_filter.mpr ⟨mem_erase.mpr ⟨hzp,hs hz⟩,e⟩)
        omega
      simpa only [union_sdiff_self_eq_union,union_eq_right.mpr hB] using H.join hA
    rw [not_nonempty_iff_eq_empty.mp he]
    exact cells.empty _

end
#print axioms cells_of_no_clique
end GPalette.Pair
