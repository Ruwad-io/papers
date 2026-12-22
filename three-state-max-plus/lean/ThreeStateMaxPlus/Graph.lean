import ThreeStateMaxPlus.Machine
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-!
Compilation of relational programs into finite graphs. The silent transitions of the
intermediate construction are removed before the final statement. There may be several accepting
vertices.
-/

namespace GMachine
open Relation

structure Tile where
  d : Shape
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

def arc {V : Type} (E : Finset (V × Tile × V)) : Rel (V × ℤ) :=
  fun x y => ∃ a : Tile, (x.1, a, y.1) ∈ E ∧ line a.d a.a a.b x.2 y.2

namespace GraphCompilation

def read : Option Tile → Rel ℤ
  | none => Eq
  | some a => line a.d a.a a.b

structure Proto where
  V : Type
  finite : Fintype V
  start : V
  final : V → Prop
  edge : V → Option Tile → V → Prop
  labels : Finset Tile
  bounded : ∀ i j a, edge i (some a) j → a ∈ labels

attribute [instance] Proto.finite

def Proto.step (G : Proto) : Rel (G.V × ℤ) :=
  fun x y => ∃ l, G.edge x.1 l y.1 ∧ read l x.2 y.2

def Proto.accepts (G : Proto) : Rel ℤ :=
  fun x y => ∃ q, G.final q ∧ ReflTransGen G.step (G.start, x) (q, y)

/-- The local requirement at a vertex contains every accepting continuation. It gives the difficult
inclusion without cutting a path at the junctions. -/
structure Correct (G : Proto) (r : Rel ℤ) (P : G.V → Rel ℤ) : Prop where
  complete : ∀ x y, r x y → G.accepts x y
  entry : ∀ x y, P G.start x y → r x y
  stop : ∀ q, G.final q → ∀ x, P q x x
  back : ∀ i l j, G.edge i l j → ∀ x y z, read l x y → P j y z → P i x z

variable {G H : Proto} {r s : Rel ℤ} {P : G.V → Rel ℤ} {Q : H.V → Rel ℤ}

theorem Correct.sound (h : Correct G r P) (x y : ℤ) (a : G.accepts x y) : r x y := by
  obtain ⟨q, hq, path⟩ := a
  apply h.entry
  suffices ∀ u : G.V × ℤ, ReflTransGen G.step u (q, y) → P u.1 u.2 y from
    this _ path
  intro u hu
  induction hu using ReflTransGen.head_induction_on with
  | refl => exact h.stop q hq y
  | head e _ ih =>
    obtain ⟨l, hl, hr⟩ := e
    exact h.back _ l _ hl _ _ _ hr ih

theorem liftPath (f : G.V → H.V) (edge : ∀ i l j, G.edge i l j → H.edge (f i) l (f j))
    {i j : G.V} {x y : ℤ} (p : ReflTransGen G.step (i, x) (j, y)) :
    ReflTransGen H.step (f i, x) (f j, y) := by
  refine ReflTransGen.lift (r := G.step) (p := H.step)
    (fun z => (f z.1, z.2)) ?_ _ _ p
  rintro a b ⟨l, h, k⟩
  exact ⟨l, edge _ _ _ h, k⟩

def letter (o : Option Tile) : Proto where
  V := Bool
  finite := inferInstance
  start := false
  final := fun i => i = true
  edge := fun i l j => i = false ∧ l = o ∧ j = true
  labels := match o with
    | none => ∅
    | some a => {a}
  bounded := by
    rintro i j a ⟨_, h, _⟩
    subst o
    exact Finset.mem_singleton_self _

def letterPost (o : Option Tile) : (letter o).V → Rel ℤ
  | false => read o
  | true => Eq

theorem letter_correct (o : Option Tile) : Correct (letter o) (read o) (letterPost o) where
  complete := fun _ _ h => ⟨true, rfl, .single ⟨o, ⟨rfl, rfl, rfl⟩, h⟩⟩
  entry := fun _ _ h => h
  stop := by
    intro i hi
    change i = true at hi
    subst i
    exact fun _ => rfl
  back := by
    rintro i l j ⟨rfl, rfl, rfl⟩ x y z hx hy
    change y = z at hy
    exact hy ▸ hx

def empty : Proto where
  V := Unit
  finite := inferInstance
  start := ()
  final := fun _ => False
  edge := fun _ _ _ => False
  labels := ∅
  bounded := fun _ _ _ h => h.elim

theorem empty_correct : Correct empty (fun _ _ => False) (fun _ _ _ => False) where
  complete := fun _ _ h => h.elim
  entry := fun _ _ h => h
  stop := fun _ h => h.elim
  back := fun _ _ _ h => h.elim

/- The sum uses a new entry with no return to it. -/
inductive ChoiceEdge (G H : Proto) :
    Option (G.V ⊕ H.V) → Option Tile → Option (G.V ⊕ H.V) → Prop
  | left : ChoiceEdge G H none none (some (.inl G.start))
  | right : ChoiceEdge G H none none (some (.inr H.start))
  | inl {i l j} (h : G.edge i l j) : ChoiceEdge G H (some (.inl i)) l (some (.inl j))
  | inr {i l j} (h : H.edge i l j) : ChoiceEdge G H (some (.inr i)) l (some (.inr j))

def choice (G H : Proto) : Proto where
  V := Option (G.V ⊕ H.V)
  finite := inferInstance
  start := none
  final
    | none => False
    | some (.inl i) => G.final i
    | some (.inr i) => H.final i
  edge := ChoiceEdge G H
  labels := G.labels ∪ H.labels
  bounded := by
    intro i j a e
    cases e with
    | inl h => exact Finset.mem_union_left _ (G.bounded _ _ _ h)
    | inr h => exact Finset.mem_union_right _ (H.bounded _ _ _ h)

def choicePost (P : G.V → Rel ℤ) (Q : H.V → Rel ℤ) : (choice G H).V → Rel ℤ
  | none => fun x y => P G.start x y ∨ Q H.start x y
  | some (.inl i) => P i
  | some (.inr i) => Q i

theorem choice_correct (g : Correct G r P) (h : Correct H s Q) :
    Correct (choice G H) (fun x y => r x y ∨ s x y) (choicePost P Q) where
  complete := by
    rintro x y (hr | hs)
    · obtain ⟨i, hi, p⟩ := g.complete x y hr
      have a := liftPath (H := choice G H) (fun i => some (.inl i)) (fun _ _ _ e => .inl e) p
      have e : (choice G H).step (none, x) (some (.inl G.start), x) :=
        ⟨none, ChoiceEdge.left (G := G) (H := H), rfl⟩
      exact ⟨some (.inl i), hi, a.head e⟩
    · obtain ⟨i, hi, p⟩ := h.complete x y hs
      have a := liftPath (H := choice G H) (fun i => some (.inr i)) (fun _ _ _ e => .inr e) p
      have e : (choice G H).step (none, x) (some (.inr H.start), x) :=
        ⟨none, ChoiceEdge.right (G := G) (H := H), rfl⟩
      exact ⟨some (.inr i), hi, a.head e⟩
  entry := fun x y e => Or.imp (g.entry x y) (h.entry x y) e
  stop := by
    rintro (_ | (i | j)) e x
    · exact False.elim e
    · exact g.stop i e x
    · exact h.stop j e x
  back := by
    intro i l j e x y z u v
    cases e with
    | left =>
      change x = y at u
      subst y
      exact Or.inl v
    | right =>
      change x = y at u
      subst y
      exact Or.inr v
    | inl e => exact g.back _ _ _ e x y z u v
    | inr e => exact h.back _ _ _ e x y z u v

/- The composition links each exit on the left to the entry on the right. -/
inductive ChainEdge (G H : Proto) : G.V ⊕ H.V → Option Tile → G.V ⊕ H.V → Prop
  | inl {i l j} (h : G.edge i l j) : ChainEdge G H (.inl i) l (.inl j)
  | inr {i l j} (h : H.edge i l j) : ChainEdge G H (.inr i) l (.inr j)
  | next {i} (h : G.final i) : ChainEdge G H (.inl i) none (.inr H.start)

def chain (G H : Proto) : Proto where
  V := G.V ⊕ H.V
  finite := inferInstance
  start := .inl G.start
  final
    | .inl _ => False
    | .inr i => H.final i
  edge := ChainEdge G H
  labels := G.labels ∪ H.labels
  bounded := by
    intro i j a e
    cases e with
    | inl h => exact Finset.mem_union_left _ (G.bounded _ _ _ h)
    | inr h => exact Finset.mem_union_right _ (H.bounded _ _ _ h)

def chainPost (P : G.V → Rel ℤ) (Q : H.V → Rel ℤ) : (chain G H).V → Rel ℤ
  | .inl i => fun x z => ∃ y, P i x y ∧ Q H.start y z
  | .inr i => Q i

theorem chain_correct (g : Correct G r P) (h : Correct H s Q) :
    Correct (chain G H) (fun x z => ∃ y, r x y ∧ s y z) (chainPost P Q) where
  complete := by
    rintro x z ⟨y, hr, hs⟩
    obtain ⟨i, hi, p⟩ := g.complete x y hr
    obtain ⟨j, hj, q⟩ := h.complete y z hs
    have a := liftPath (H := chain G H) Sum.inl (fun _ _ _ e => .inl e) p
    have b := liftPath (H := chain G H) Sum.inr (fun _ _ _ e => .inr e) q
    exact ⟨.inr j, hj, a.trans (b.head (a := (Sum.inl i, y)) (b := (Sum.inr H.start, y))
      ⟨none, ChainEdge.next hi, rfl⟩)⟩
  entry := by
    rintro x z ⟨y, a, b⟩
    exact ⟨y, g.entry _ _ a, h.entry _ _ b⟩
  stop := by
    rintro (i | j) e x
    · exact False.elim e
    · exact h.stop j e x
  back := by
    intro i l j e x y z u v
    cases e with
    | inl e =>
      obtain ⟨w, a, b⟩ := v
      exact ⟨w, g.back _ _ _ e x y w u a, b⟩
    | inr e => exact h.back _ _ _ e x y z u v
    | next e =>
      change x = y at u
      subst y
      exact ⟨x, g.stop _ e x, v⟩

/- For the star, a single new entry also serves as an exit. -/
inductive LoopEdge (G : Proto) : Option G.V → Option Tile → Option G.V → Prop
  | enter : LoopEdge G none none (some G.start)
  | inside {i l j} (h : G.edge i l j) : LoopEdge G (some i) l (some j)
  | leave {i} (h : G.final i) : LoopEdge G (some i) none none

def loop (G : Proto) : Proto where
  V := Option G.V
  finite := inferInstance
  start := none
  final := fun i => i = none
  edge := LoopEdge G
  labels := G.labels
  bounded := by
    intro i j a e
    cases e with
    | inside h => exact G.bounded _ _ _ h

def loopPost (P : G.V → Rel ℤ) (r : Rel ℤ) : (loop G).V → Rel ℤ
  | none => ReflTransGen r
  | some i => fun x z => ∃ y, P i x y ∧ ReflTransGen r y z

theorem loop_correct (g : Correct G r P) :
    Correct (loop G) (ReflTransGen r) (loopPost P r) where
  complete := by
    intro x z hx
    refine ⟨none, rfl, ?_⟩
    induction hx with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨i, hi, p⟩ := g.complete _ _ h
      have a := liftPath (H := loop G) some (fun _ _ _ e => .inside e) p
      exact ih.trans ((a.head ⟨none, LoopEdge.enter, rfl⟩).tail ⟨none, LoopEdge.leave hi, rfl⟩)
  entry := fun _ _ e => e
  stop := by
    rintro i e x
    change i = none at e
    subst i
    exact .refl
  back := by
    intro i l j e x y z u v
    cases e with
    | enter =>
      change x = y at u
      subst y
      obtain ⟨w, a, b⟩ := v
      exact b.head (g.entry _ _ a)
    | inside e =>
      obtain ⟨w, a, b⟩ := v
      exact ⟨w, g.back _ _ _ e x y w u a, b⟩
    | leave e =>
      change x = y at u
      subst y
      exact ⟨x, g.stop _ e x, v⟩

theorem compile {r : Rel ℤ} (h : Gen One r) :
    ∃ (G : Proto) (P : G.V → Rel ℤ), Correct G r P := by
  induction h with
  | atom a =>
    cases a with
    | basic d x y => exact ⟨_, _, letter_correct (some ⟨d, x, y⟩)⟩
  | skip => exact ⟨_, _, letter_correct none⟩
  | zero => exact ⟨_, _, empty_correct⟩
  | plus _ _ hr hs =>
    obtain ⟨_, _, g⟩ := hr
    obtain ⟨_, _, k⟩ := hs
    exact ⟨_, _, choice_correct g k⟩
  | seq _ _ hr hs =>
    obtain ⟨_, _, g⟩ := hr
    obtain ⟨_, _, k⟩ := hs
    exact ⟨_, _, chain_correct g k⟩
  | star _ hr =>
    obtain ⟨_, _, g⟩ := hr
    exact ⟨_, _, loop_correct g⟩

/- The ε-transitions before each letter are grouped into this letter. Those of the last segment are
absorbed by the exit test. -/
def Proto.silent (G : Proto) : Rel G.V := fun i j => G.edge i none j

noncomputable def Proto.edges (G : Proto) : Finset (G.V × Tile × G.V) := by
  classical
  exact (Finset.univ ×ˢ (G.labels ×ˢ Finset.univ)).filter
    (fun u => ∃ j, ReflTransGen G.silent u.1 j ∧ G.edge j (some u.2.1) u.2.2)

theorem mem_edges {i j : G.V} {a : Tile} :
    (i, a, j) ∈ G.edges ↔ ∃ k, ReflTransGen G.silent i k ∧ G.edge k (some a) j := by
  classical
  simp only [Proto.edges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    and_true]
  exact ⟨And.right, fun h => ⟨by obtain ⟨k, _, e⟩ := h; exact G.bounded k j a e, h⟩⟩

def Proto.finals (G : Proto) : Set G.V :=
  {i | ∃ j, ReflTransGen G.silent i j ∧ G.final j}

theorem silent_path {i j : G.V} (h : ReflTransGen G.silent i j) (x : ℤ) :
    ReflTransGen G.step (i, x) (j, x) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ⟨none, e, rfl⟩

theorem restore {u v : G.V × ℤ} (h : ReflTransGen (arc G.edges) u v) :
    ReflTransGen G.step u v := by
  induction h with
  | refl => exact .refl
  | @tail a b _ e ih =>
    obtain ⟨l, hl, hr⟩ := e
    obtain ⟨k, hk, ek⟩ := mem_edges.mp hl
    exact (ih.trans (silent_path hk a.2)).tail ⟨some l, ek, hr⟩

theorem erase {u v : G.V × ℤ} (h : ReflTransGen G.step u v) :
    ∃ k, ReflTransGen (arc G.edges) u (k, v.2) ∧ ReflTransGen G.silent k v.1 := by
  induction h with
  | refl => exact ⟨u.1, .refl, .refl⟩
  | @tail a b _ e ih =>
    obtain ⟨k, p, q⟩ := ih
    obtain ⟨l, hl, hr⟩ := e
    cases l with
    | none =>
      change a.2 = b.2 at hr
      exact ⟨k, hr ▸ p, q.tail hl⟩
    | some l =>
      exact ⟨b.1, p.tail ⟨l, mem_edges.mpr ⟨a.1, q, hl⟩, hr⟩, .refl⟩

end GraphCompilation

open GraphCompilation

/-- The finite control reads only tiles of the base One. The same graph works for all inputs and all
outputs. -/
theorem graph {r : Rel ℤ} (h : Gen One r) :
    ∃ (V : Type) (_ : Fintype V) (E : Finset (V × Tile × V)) (s : V) (T : Set V),
    ∀ x y, r x y ↔ ∃ z, z ∈ T ∧ ReflTransGen (arc E) (s, x) (z, y) := by
  obtain ⟨G, _, g⟩ := compile h
  refine ⟨G.V, G.finite, G.edges, G.start, G.finals, ?_⟩
  intro x y
  constructor
  · intro a
    obtain ⟨q, hq, path⟩ := g.complete x y a
    obtain ⟨k, p, q'⟩ := erase path
    exact ⟨k, ⟨q, q', hq⟩, p⟩
  · rintro ⟨k, ⟨q, q', hq⟩, p⟩
    exact g.sound x y ⟨q, hq, (restore p).trans (silent_path q' y)⟩

#print axioms GMachine.graph

end GMachine
