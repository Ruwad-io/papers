import ThreeColourProofs.PHGrantHeight
import ThreeColourProofs.PaletteReservoir

/-!
A finite obstruction is measured by a decreasing label at each point.
For a union of interleaved sets the labels add by natural sum, with an
explicit control on the norm. No disjointness assumption is necessary.
-/
namespace GPalette.Upper
open DescentPH GCut Finset
noncomputable section
open scoped Classical

variable {α : Type} [LinearOrder α] {s : α → ℕ} {a b : α}
    {g g' : ℕ → ℕ} {S T : Nodes} {x h k : ℕ}

def Trace (s : α → ℕ) (g : ℕ → ℕ) (a : α) (S : Nodes) : Prop :=
  ∃ w : ℕ → α, ∀ x ∈ S, w x < a ∧ s (w x) ≤ g x ∧ ∀ y ∈ S, y < x → w x < w y

theorem Trace.empty (s : α → ℕ) (g : ℕ → ℕ) (a : α) : Trace s g a ∅ :=
  ⟨fun _ => a,by simp⟩

theorem Trace.mono (H : Trace s g a S) (H' : ∀ x ∈ S, g x ≤ g' x) :
    Trace s g' a S := by
  obtain ⟨w,hw⟩ := H
  exact ⟨w,fun i hi => ⟨(hw i hi).1,(hw i hi).2.1.trans (H' i hi),(hw i hi).2.2⟩⟩

theorem Trace.tail (H : Trace s g a (insert x S)) (hx : ∀ y ∈ S, x < y)
    (hb : ∀ c < a, s c ≤ g x → c ≤ b) : Trace s g b S := by
  obtain ⟨w,hw⟩ := H
  have hwx := hw x (mem_insert_self ..)
  refine ⟨w,fun i hi => ?_⟩
  have hi' := hw i (mem_insert_of_mem hi)
  exact ⟨(hi'.2.2 _ (mem_insert_self ..) (hx _ hi)).trans_le (hb _ hwx.1 hwx.2.1),
    hi'.2.1,fun j hj => hi'.2.2 _ (mem_insert_of_mem hj)⟩

theorem Trace.prepend (H : Trace s g b S) (hx : ∀ y ∈ S, x < y)
    (hba : b < a) (hb : s b ≤ g x) : Trace s g a (insert x S) := by
  obtain ⟨w,hw⟩ := H
  refine ⟨fun i => if i = x then b else w i,?_⟩
  intro i hi'
  rcases mem_insert.mp hi' with rfl|hi
  · simp only [ite_true]
    refine ⟨hba,hb,?_⟩
    intro y hy hyi
    rcases mem_insert.mp hy with rfl|hy
    · exact False.elim (lt_irrefl _ hyi)
    · exact False.elim (lt_asymm hyi (hx _ hy))
  · simp only [ite_eq_right (hx _ hi).ne']
    refine ⟨(hw _ hi).1.trans hba,(hw _ hi).2.1,?_⟩
    intro y hy hyi
    rcases mem_insert.mp hy with rfl|hy
    · simp only [ite_true]; exact (hw i hi).1
    · rw [ite_eq_right (hx _ hy).ne']
      exact (hw _ hi).2.2 _ hy hyi

/-- Hold the latest value on the gaps between consecutive points. -/
theorem Trace.extend (H : Trace s g a S) (hg : Monotone g) :
    ∃ w : ℕ → α, Antitone w ∧ (∀ i, w i ≤ a) ∧
      (∀ i, s (w i) ≤ max (s a) (g i)) ∧
      ∀ i ∈ S, w i < a ∧ ∀ j < i, w i < w j := by
  obtain ⟨u,hu⟩ := H
  let V (i : ℕ) := insert a ((S.filter (· ≤ i)).image u)
  have he (i : ℕ) : (V i).Nonempty := insert_nonempty _ _
  let w (i : ℕ) := (V i).min' (he i)
  have hm (i : ℕ) : w i ∈ V i := min'_mem _ _
  have sub (j i : ℕ) (hj : j ≤ i) : V j ⊆ V i := by
    apply insert_subset_insert
    apply image_subset_image
    intro l hl
    exact mem_filter.mpr ⟨(mem_filter.mp hl).1,(mem_filter.mp hl).2.trans hj⟩
  have wu (i : ℕ) (hi : i ∈ S) : w i ≤ u i :=
    min'_le (V i) _ (mem_insert_of_mem (mem_image_of_mem u (mem_filter.mpr ⟨hi,le_rfl⟩)))
  refine ⟨w,fun {j i} hj => min'_le (V i) _ (sub j i hj (hm j)),
    fun i => min'_le (V i) _ (mem_insert_self ..),?_,?_⟩
  · intro i
    rcases mem_insert.mp (hm i) with ha|hh
    · rw [ha]; exact le_max_left ..
    obtain ⟨j,hj,h⟩ := mem_image.mp hh
    rw [← h]
    exact ((hu _ (mem_filter.mp hj).1).2.1.trans (hg (mem_filter.mp hj).2)).trans (le_max_right ..)
  · intro i hi
    have top := (wu _ hi).trans_lt (hu _ hi).1
    refine ⟨top,fun j hj => ?_⟩
    rcases mem_insert.mp (hm j) with ha|hh
    · exact top.trans_eq ha.symm
    obtain ⟨l,hl,e⟩ := mem_image.mp hh
    rw [← e]
    exact (wu _ hi).trans_lt ((hu _ hi).2.2 _ (mem_filter.mp hl).1
      ((mem_filter.mp hl).2.trans_lt hj))

variable {a₁ a₂ : family (h+1) k}

theorem Trace.union (H : Trace norm g a₁ S) (H' : Trace norm g' a₂ T)
    (hg : Monotone g) (hg' : Monotone g')
    (hn : ∀ x ∈ S ∪ T, norm a₁ ≤ g x) (hn' : ∀ x ∈ S ∪ T, norm a₂ ≤ g' x) :
    Trace norm (fun x => g x + g' x) (natural a₁ a₂) (S ∪ T) := by
  obtain ⟨u,hu,lu,nu,du⟩ := H.extend hg
  obtain ⟨v,hv,lv,nv,dv⟩ := H'.extend hg'
  have cmp {p p' q q' : family (h+1) k}
      (hp : p ≤ p') (hq : q ≤ q') (h' : p < p' ∨ q < q') : natural p q < natural p' q' := by
    rcases hp.eq_or_lt with rfl|hl
    · exact natural_right (h'.resolve_left (lt_irrefl _)) _
    rcases hq.eq_or_lt with rfl|hr
    · exact natural_left hl _
    exact (natural_left hl _).trans (natural_right hr _)
  refine ⟨fun x => natural (u x) (v x),fun i hi => ⟨?_,?_,?_⟩⟩
  · exact cmp (lu _) (lv _) ((mem_union.mp hi).imp (fun h => (du _ h).1) (fun h => (dv _ h).1))
  · exact (natural_norm ..).trans (Nat.add_le_add
      ((nu i).trans (max_le (hn i hi) le_rfl)) ((nv i).trans (max_le (hn' i hi) le_rfl)))
  · intro j _ hj
    exact cmp (hu hj.le) (hv hj.le) ((mem_union.mp hi).imp
      (fun h => (du _ h).2 j hj) (fun h => (dv _ h).2 j hj))

def charge (e : family h k) (c : ℕ) := appendTerm (nilCNF (h+1) k) e c

theorem charge_norm (e : family h k) (c n : ℕ) :
    norm (charge e (n*c)) ≤ n*norm (charge e c) := by
  induction n with
  | zero => simp [charge]
  | succ n ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    have he : charge e (n*c+c) = natural (charge e (n*c)) (charge e c) := by
      apply coeff_inj
      simp [charge,Finsupp.single_add]
    rw [he]
    exact (natural_norm ..).trans (Nat.add_le_add_right ih _)

/-- The budget of a collection of identical branches is a single monomial. -/
theorem collect {ι : Type} (I : Finset ι) (V : ι → Nodes) (e : family h k) (c : ℕ)
    (hg : Monotone g) (hn : ∀ i ∈ I, ∀ x ∈ V i, norm (appendTerm (nilCNF (h+1) k) e c) ≤ g x)
    (H : ∀ i ∈ I, Trace norm g (appendTerm (nilCNF (h+1) k) e c) (V i)) :
    Trace norm (fun x => I.card*g x) (appendTerm (nilCNF (h+1) k) e (I.card*c)) (I.biUnion V) := by
  let a := appendTerm (nilCNF (h+1) k) e c
  have cost (x : ℕ) (hx : x ∈ I.biUnion V) : norm a ≤ g x := by
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hx
    exact hn i hi x hx'
  clear hn
  induction I using Finset.induction_on with
  | empty => simpa using Trace.empty (@norm (h+1) k) (fun _ => 0) (nilCNF (h+1) k)
  | @insert i I hi ih =>
    rw [biUnion_insert,card_insert_of_notMem hi,Nat.succ_mul]
    have cost' (x : ℕ) (hx : x ∈ V i ∪ I.biUnion V) : norm a ≤ g x :=
      cost x (by rw [biUnion_insert]; exact hx)
    have hI := ih (fun j hj => H j (mem_insert_of_mem hj))
      (fun x hx => cost' x (mem_union_right _ hx))
    have ht := (H i (mem_insert_self ..)).union hI hg
      (fun _ _ h => Nat.mul_le_mul_left _ (hg h)) cost'
      (fun x hx => (charge_norm e c I.card).trans (Nat.mul_le_mul_left _ (cost' x hx)))
    have he : appendTerm (nilCNF (h+1) k) e (I.card*c+c) =
        natural a (appendTerm (nilCNF (h+1) k) e (I.card*c)) := by
      apply coeff_inj
      simp [a,Finsupp.single_add,add_comm]
    rw [he]
    simpa only [Nat.succ_mul,Nat.add_comm] using ht

end
#print axioms Trace.union
#print axioms collect
end GPalette.Upper
