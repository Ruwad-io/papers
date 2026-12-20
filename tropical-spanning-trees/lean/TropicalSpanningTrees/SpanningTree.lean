/-
Formal statement of the main theorem of paper A
("Undirected spanning trees are hard for tropical circuits with scalar multiplication gates").

Status: this file holds the MODEL. The statement `TropicalSpanningTrees.Model.main_theorem` is proved, without `sorry`,
at the end of `TropicalSpanningTrees/A_STBridge.lean` (18 Dec 2026).
-/
import Mathlib

namespace TropicalSpanningTrees.Model

/-- Gates of a scalar tropical circuit, written as a straight-line program.
Gate number `k` reads the values of earlier gates by their index; an index that is not
earlier reads the value `0`, which is the constant-zero input gate of the model. -/
inductive Gate (I : Type) : Type
  | var (i : I)
  | zero
  | max (j : ℕ) (js : List ℕ)
  | add (j k : ℕ)
  | smul (c : ℝ) (j : ℕ)

variable {I : Type}

/-- Addition gates are the only gates that are counted. -/
def Gate.isAdd : Gate I → Bool
  | .add _ _ => true
  | _ => false

/-- Scalar gates multiply by a positive real number. -/
def Gate.PosScalar : Gate I → Prop
  | .smul c _ => 0 < c
  | _ => True

/-- Value of a gate, given the input `w` and the values `vals` of the earlier gates. -/
noncomputable def Gate.eval (w : I → ℝ) (vals : List ℝ) : Gate I → ℝ
  | .var i => w i
  | .zero => 0
  | .max j js => (js.map fun k => vals.getD k 0).foldl Max.max (vals.getD j 0)
  | .add j k => vals.getD j 0 + vals.getD k 0
  | .smul c j => c * vals.getD j 0

/-- Values of all gates of a program, in order. -/
noncomputable def evalGates (w : I → ℝ) (gs : List (Gate I)) : List ℝ :=
  gs.foldl (fun vals g => vals ++ [g.eval w vals]) []

/-- A scalar tropical circuit: a straight-line program whose scalars are positive.
The output gate is the last gate. -/
structure STC (I : Type) where
  gates : List (Gate I)
  pos : ∀ g ∈ gates, g.PosScalar

/-- The function computed by the circuit. -/
noncomputable def STC.eval (Φ : STC I) (w : I → ℝ) : ℝ :=
  (evalGates w Φ.gates).getLastD 0

/-- Number of addition gates. -/
def STC.sizePlus (Φ : STC I) : ℕ := (Φ.gates.filter Gate.isAdd).length

/-- Edges of the complete graph on `Fin n`. -/
abbrev Edge (n : ℕ) : Type := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- Indicator vector of a set of edges. -/
noncomputable def ind {n : ℕ} (F : Set (Edge n)) : Edge n → ℝ :=
  F.indicator (fun _ => 1)

/-- Edges with both ends in `S`. -/
def edgesIn {n : ℕ} (S : Finset (Fin n)) : Set (Edge n) := {e | ∀ v ∈ e.1, v ∈ S}

/-- Edges of the Hamiltonian path `σ 0, σ 1, …, σ (n-1)`. -/
def pathEdges {n : ℕ} (σ : Equiv.Perm (Fin n)) : Set (Edge n) :=
  {e | ∃ (i : Fin n) (h : i.val + 1 < n), e.1 = s(σ i, σ ⟨i.val + 1, h⟩)}

/-- The four families of 0/1 tests of Theorem 1.2. Every circuit computing the maximum
weight of a spanning tree of `K_n` passes them. -/
structure PassesTests {n : ℕ} (Φ : STC (Edge n)) : Prop where
  hEdge : ∀ e : Edge n, Φ.eval (ind {e}) ≤ 1
  hTriangle : ∀ S : Finset (Fin n), S.card = 3 → Φ.eval (ind (edgesIn S)) ≤ 2
  hAll : Φ.eval (ind Set.univ) ≤ (n : ℝ) - 1
  hPath : ∀ σ : Equiv.Perm (Fin n), (n : ℝ) - 1 ≤ Φ.eval (ind (pathEdges σ))

-- Theorem 1.2 of the paper: `TropicalSpanningTrees.Model.main_theorem`, proved in `TropicalSpanningTrees/A_STBridge.lean`.

end TropicalSpanningTrees.Model
