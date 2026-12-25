import ThreeStateMaxPlus.Graph

/-!
Reduction to a single target. The last arc checks exactly the step from the integer 1 to the
integer 2 and always has shape aa.
-/

namespace GMachine
open Relation

namespace UniqueTarget

variable {V : Type} [Fintype V] (E : Finset (V × Tile × V)) (T : Set V)

def doubleTile : Tile := ⟨.aa, 0, 0⟩

def allowed : Option V → Tile → Option V → Prop
  | none, _, _ => False
  | some i, a, none => i ∈ T ∧ a = doubleTile
  | some i, a, some j => (i, a, j) ∈ E

noncomputable def edges : Finset (Option V × Tile × Option V) := by
  classical
  let labels := insert doubleTile (E.image fun e => e.2.1)
  exact (Finset.univ ×ˢ (labels ×ˢ Finset.univ)).filter
    (fun e => allowed E T e.1 e.2.1 e.2.2)

theorem mem_edges {i j : Option V} {a : Tile} :
    (i, a, j) ∈ edges E T ↔ allowed E T i a j := by
  classical
  simp only [edges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    and_true]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  cases i with
  | none => exact False.elim h
  | some i =>
    cases j with
    | none => exact Finset.mem_insert.mpr (.inl h.2)
    | some j => exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨(i,a,j), h, rfl⟩))

theorem embed {s t : V} {x y : ℤ} (p : ReflTransGen (arc E) (s, x) (t, y)) :
    ReflTransGen (arc (edges E T)) (some s, x) (some t, y) := by
  refine ReflTransGen.lift (r := arc E) (p := arc (edges E T))
    (fun u => (some u.1, u.2)) ?_ _ _ p
  rintro a b ⟨l, hl, hr⟩
  exact ⟨l, (mem_edges E T).mpr hl, hr⟩

theorem at_two {x : ℤ} : line .aa 0 0 x 2 ↔ x = 1 := by
  constructor
  · rintro ⟨n, e, f⟩
    simp only [Shape.p, Shape.q] at e f
    omega
  · rintro rfl
    exact ⟨1, rfl, rfl⟩

def projected (s : V) (x : ℤ) (p : Option V × ℤ) : Prop :=
  match p.1 with
  | none => ∃ j ∈ T, ∃ y, ReflTransGen (arc E) (s, x) (j, y) ∧ line .aa 0 0 y p.2
  | some j => ReflTransGen (arc E) (s, x) (j, p.2)

theorem project {s : V} {x : ℤ} {p : Option V × ℤ}
    (path : ReflTransGen (arc (edges E T)) (some s, x) p) : projected E T s x p := by
  induction path with
  | refl => exact ReflTransGen.refl
  | @tail a b _ e ih =>
    obtain ⟨l, hl, hr⟩ := e
    have h := (mem_edges E T).mp hl
    rcases a with ⟨(_ | i), y⟩
    · exact False.elim h
    rcases b with ⟨(_ | j), z⟩
    · change i ∈ T ∧ l = doubleTile at h
      obtain ⟨hi, rfl⟩ := h
      exact ⟨i, hi, y, ih, hr⟩
    · change ReflTransGen (arc E) (s, x) (i, y) at ih
      exact ih.tail ⟨l, h, hr⟩

end UniqueTarget

open UniqueTarget

theorem targetGraph {r : Rel ℤ} (h : Gen One r) :
    ∃ (V : Type) (_ : Fintype V) (E : Finset (V × Tile × V)) (s t : V),
      s ≠ t ∧ (∀ v a, (v, a, t) ∈ E → a.d = Shape.aa) ∧
      ∀ x : ℤ, r x 1 ↔ ReflTransGen (arc E) (s, x) (t, 2) := by
  obtain ⟨V, _, E, s, T, g⟩ := graph h
  refine ⟨Option V, inferInstance, edges E T, some s, none, by simp, ?_, ?_⟩
  · intro v a m
    have k := (mem_edges E T).mp m
    cases v with
    | none => exact False.elim k
    | some v => exact congrArg Tile.d (show a = doubleTile from k.2)
  · intro x
    rw [g]
    constructor
    · rintro ⟨z, hz, p⟩
      exact (embed E T p).tail ⟨doubleTile, (mem_edges E T).mpr ⟨hz, rfl⟩, at_two.mpr rfl⟩
    · intro p
      obtain ⟨z, hz, y, q, hy⟩ := project E T p
      exact ⟨z, hz, at_two.mp hy ▸ q⟩

#print axioms GMachine.targetGraph

end GMachine
