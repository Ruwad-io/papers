import ThreeColourProofs.CutStream
import ThreeColourProofs.PHDepth

/-! Separate one Ramsey law into families of requests, indexed by subsets of ℕ. -/
namespace GPalette.Stream
open GCut.Syntax DescentPH
noncomputable section

abbrev Signal := Set ℕ
def gate (r : ℕ) (A : Signal) : Rule := fun x y =>
  x ≤ y ∧ ∀ i ∈ A, z r i ≤ x → z r (i+1) ≤ y

def Almost (A B : Signal) : Prop := ∃ J, ∀ j ≥ J, j ∈ A → j ∈ B

def pooled (L : List Signal) : Signal := {j | ∃ A ∈ L, j ∈ A}

variable {A B C : Signal} {L : List Signal} {r j x y N : ℕ}

theorem z_strict (hr : 8 ≤ r) : StrictMono (z r) := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact (H_ge r _).trans_lt ((H_ge r _).trans_lt (z_gap hr i))

theorem active (hj : j ∈ A) (h : gate r A (z r j) y) : z r (j+1) ≤ y :=
  h.2 j hj le_rfl

theorem gate_down (h : gate r A x y) {a b : ℕ} (ha : a ≤ x) (hb : y ≤ b) :
    gate r A a b :=
  ⟨ha.trans (h.1.trans hb),fun i hi hx => (h.2 i hi (hx.trans ha)).trans hb⟩

theorem gate_union : gate r (A ∪ B) x y ↔ gate r A x y ∧ gate r B x y := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun i hi => h.2 i (.inl hi)⟩,⟨h.1,fun i hi => h.2 i (.inr hi)⟩⟩
  · rintro ⟨ha,hb⟩
    refine ⟨ha.1,?_⟩
    rintro i (hi|hi)
    · exact ha.2 i hi
    · exact hb.2 i hi

theorem one_index {i : ℕ} (hx : x ≤ y)
    (hi : z r i ≤ x) (hi' : y < z r (i+1)) (hj : z r j ≤ x) (hj' : y < z r (j+1)) :
    i = j := by
  have hn : i+1 ≤ j → z r (i+1) ≤ z r j := fun h => z_mono r h
  have hm : j+1 ≤ i → z r (j+1) ≤ z r i := fun h => z_mono r h
  omega

theorem gate_inter : gate r (A ∩ B) x y ↔ gate r A x y ∨ gate r B x y := by
  constructor
  · intro h
    by_contra! hh
    have H := h.1
    simp only [gate,H,true_and] at hh
    push Not at hh
    obtain ⟨⟨i,hi,hu,hl⟩,⟨j,hj,hv,hk⟩⟩ := hh
    obtain rfl := one_index H hu hl hv hk
    exact hl.not_ge (h.2 i ⟨hi,hj⟩ hu)
  · rintro (h|h)
    · exact ⟨h.1,fun i hi => h.2 i hi.1⟩
    · exact ⟨h.1,fun i hi => h.2 i hi.2⟩

theorem inactive (h : j ∉ A) (hx : x < z r (j+1)) : gate r A x (max x (z r j)) := by
  refine ⟨le_max_left ..,?_⟩
  intro i hi hu
  have h₀ : i ≠ j := by rintro rfl; contradiction
  have h₁ : i < j+1 := lt_of_not_ge (fun hh => hx.not_ge ((z_mono r hh).trans hu))
  exact (z_mono r (by omega : i+1 ≤ j)).trans (le_max_right ..)

theorem gate_exists (hr : 8 ≤ r) (A : Signal) (x : ℕ) : ∃ y, gate r A x y := by
  have hz := z_growth hr (x+1)
  refine ⟨z r (x+1),by omega,?_⟩
  intro i _ hi
  have h := z_growth hr i
  exact z_mono r (by omega : i+1 ≤ x+1)

theorem index_below (h : gate r A x y) (i : ℕ) (hi : i ∈ A) (hx : z r i ≤ x) :
    PH 3 (z r i) (r+2) y := by
  obtain ⟨ph,_⟩ := z_step r i
  intro f
  obtain ⟨S,hs,hS⟩ := ph f
  exact ⟨S,hs.trans (Finset.range_mono (h.2 i hi hx)),hS⟩

theorem gate_arithmetic (hr : 8 ≤ r) :
    gate r A x y ↔ x ≤ y ∧ ∀ i ≤ x, i ∈ A → ∀ u ≤ x,
      ((i = 0 ∧ u = r+3) ∨ ∃ t ≤ i, i = t+1 ∧ question r t u) → PH 3 u (r+2) y := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    rintro i _ hi u hu (⟨rfl,rfl⟩|⟨t,_,rfl,hq⟩)
    · exact index_below h _ hi hu
    · rw [question_iff] at hq
      subst u
      exact index_below h _ hi hu
  · rintro ⟨hxy,H⟩
    refine ⟨hxy,?_⟩
    intro i hi hu
    have hz := z_growth hr i
    have p : PH 3 (z r i) (r+2) y := by
      apply H i (by omega) hi _ hu
      cases i with
      | zero => exact .inl ⟨rfl,rfl⟩
      | succ j => exact .inr ⟨j,by omega,rfl,answer _ _⟩
    exact le_of_not_gt (fun hl => (z_step r i).2 y hl p)

end
end GPalette.Stream
#print axioms GPalette.Stream.gate_union
#print axioms GPalette.Stream.gate_inter
#print axioms GPalette.Stream.gate_exists
#print axioms GPalette.Stream.gate_arithmetic
