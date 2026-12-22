import ThreeColourProofs.PaletteWindow

/-!
The gaps lie in a linear order and the gap of a union of two adjacent intervals is the maximum.
A monotone sequence without three gaps that are strictly increasing, strictly decreasing or
equal after grouping has at most five points.
-/
namespace GPalette.Fourteen
open Finset
variable {α : Type*} [LinearOrder α] {S A : Nodes} {D : ℕ → ℕ → α}

def Regular (a b c : α) : Prop :=
  (a < b ∧ b < c) ∨ (a = b ∧ b = c) ∨ (c < b ∧ b < a)

def Witness (D : ℕ → ℕ → α) (S : Nodes) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, a < b ∧ b < c ∧ c < d ∧
    Regular (D a b) (D b c) (D c d)

def MaxGap (D : ℕ → ℕ → α) (S : Nodes) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → D a c = max (D a b) (D b c)

def Down (D : ℕ → ℕ → α) (S : Nodes) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → D b c ≤ D a b

def Up (D : ℕ → ℕ → α) (S : Nodes) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → D a b ≤ D b c

theorem six (h : 6 ≤ A.card) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, ∃ e ∈ A, ∃ f ∈ A,
      a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f :=
  ⟨point A 0,point_mem (by omega),point A 1,point_mem (by omega),
    point A 2,point_mem (by omega),point A 3,point_mem (by omega),
    point A 4,point_mem (by omega),point A 5,point_mem (by omega),
    point_lt (by omega) (by omega),point_lt (by omega) (by omega),
    point_lt (by omega) (by omega),point_lt (by omega) (by omega),
    point_lt (by omega) (by omega)⟩

theorem down_bound (hg : MaxGap D S) (hw : ¬Witness D S)
    (hs : A ⊆ S) (hd : Down D A) : A.card ≤ 5 := by
  by_contra hn
  obtain ⟨a,ha,b,hb,c,hc,d,hd',e,he,f,hf,ab,bc,cd,de,ef⟩ := six (A := A) (by omega)
  have h1 := hd a ha b hb c hc ab bc
  have h2 := hd b hb c hc d hd' bc cd
  have h3 := hd c hc d hd' e he cd de
  have h4 := hd d hd' e he f hf de ef
  have hl : D c d < D a b := by
    by_contra! h
    exact hw ⟨a,hs ha,b,hs hb,c,hs hc,d,hs hd',ab,bc,cd,
      Or.inr (Or.inl ⟨le_antisymm (h.trans h2) h1,le_antisymm (h1.trans h) h2⟩)⟩
  have hr : D e f < D c d := by
    by_contra! h
    exact hw ⟨c,hs hc,d,hs hd',e,hs he,f,hs hf,cd,de,ef,
      Or.inr (Or.inl ⟨le_antisymm (h.trans h4) h3,le_antisymm (h3.trans h) h4⟩)⟩
  apply hw
  refine ⟨a,hs ha,c,hs hc,e,hs he,f,hs hf,by omega,by omega,ef,?_⟩
  rw [hg a (hs ha) b (hs hb) c (hs hc) ab bc,max_eq_left h1,
    hg c (hs hc) d (hs hd') e (hs he) cd de,max_eq_left h3]
  exact Or.inr (Or.inr ⟨hr,hl⟩)

theorem up_bound (hg : MaxGap D S) (hw : ¬Witness D S)
    (hs : A ⊆ S) (hu : Up D A) : A.card ≤ 5 := by
  by_contra hn
  obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,f,hf,ab,bc,cd,de,ef⟩ := six (A := A) (by omega)
  have h1 := hu a ha b hb c hc ab bc
  have h2 := hu b hb c hc d hd bc cd
  have h3 := hu c hc d hd e he cd de
  have h4 := hu d hd e he f hf de ef
  have hl : D a b < D c d := by
    by_contra! h
    exact hw ⟨a,hs ha,b,hs hb,c,hs hc,d,hs hd,ab,bc,cd,
      Or.inr (Or.inl ⟨le_antisymm h1 (h2.trans h),le_antisymm h2 (h.trans h1)⟩)⟩
  have hr : D c d < D e f := by
    by_contra! h
    exact hw ⟨c,hs hc,d,hs hd,e,hs he,f,hs hf,cd,de,ef,
      Or.inr (Or.inl ⟨le_antisymm h3 (h4.trans h),le_antisymm h4 (h.trans h3)⟩)⟩
  apply hw
  refine ⟨a,hs ha,b,hs hb,d,hs hd,f,hs hf,ab,by omega,by omega,?_⟩
  rw [hg b (hs hb) c (hs hc) d (hs hd) bc cd,max_eq_right h2,
    hg d (hs hd) e (hs he) f (hs hf) de ef,max_eq_right h4]
  exact Or.inl ⟨hl,hr⟩

theorem flat_bound (hw : ¬Witness D S) (hs : A ⊆ S)
    (hd : Down D A) (hu : Up D A) : A.card ≤ 3 := by
  by_contra hn
  let a := point A 0
  let b := point A 1
  let c := point A 2
  let d := point A 3
  have ha : a ∈ A := point_mem (by omega)
  have hb : b ∈ A := point_mem (by omega)
  have hc : c ∈ A := point_mem (by omega)
  have hd' : d ∈ A := point_mem (by omega)
  have ab : a < b := point_lt (by omega) (by omega)
  have bc : b < c := point_lt (by omega) (by omega)
  have cd : c < d := point_lt (by omega) (by omega)
  apply hw
  exact ⟨a,hs ha,b,hs hb,c,hs hc,d,hs hd',ab,bc,cd,Or.inr (Or.inl
    ⟨le_antisymm (hu a ha b hb c hc ab bc) (hd a ha b hb c hc ab bc),
    le_antisymm (hu b hb c hc d hd' bc cd) (hd b hb c hc d hd' bc cd)⟩)⟩

#print axioms down_bound
#print axioms up_bound
#print axioms flat_bound

end GPalette.Fourteen
