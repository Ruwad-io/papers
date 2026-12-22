import ThreeColourProofs.CutLibraryDom
import Mathlib.Computability.Ackermann

/-!
The graphs of the finite Ackermann levels are proved by iterating a law, with one induction of
rank one and one cut of rank two per level. The transfer by bounded search gives the primitive
recursive majorants without increasing the depth of terms.
-/
namespace GCut.Syntax

variable {d n r l : ℕ} {f g p : ℕ → ℕ} {Q : ℕ → ℕ → Prop}

def graph (f : ℕ → ℕ) (x y : ℕ) : Prop := y = f x

namespace Iteration

def owe (n : ℕ) (f : ℕ → ℕ) : Formula n :=
  .ex (.all (.atom (fun ρ => ρ 0 ≠ f (ρ 1))))

def state (g : ℕ → ℕ) : Formula 2 :=
  .ex (.atom (fun ρ => ρ 0 = g (ρ 1)))

def halt (g : ℕ → ℕ) : Formula 1 :=
  .ex (.atom (fun ρ => ρ 0 = g (ρ 1)))

theorem base (r : ℕ) (h : g 0 = f 1) :
    Z r 1 3 [(state g).inst .zero,owe 1 f] := by
  let A : Formula 2 := .all (.atom (fun ρ => ρ 0 ≠ f (ρ 1)))
  let B : Formula 1 := .ex (.atom (fun ρ => ρ 0 = g 0))
  let C : Formula 1 := .all (.atom (fun ρ => ρ 0 ≠ f 1))
  apply Z.ex (A := A) (u := .succ .zero) (b := 2) (Δ := [C,B])
    (.tail _ (.head _)) (by decide) (by decide)
  · apply List.cons_subset_cons
    intro D hD
    rw [List.mem_singleton.mp hD]
    exact .head _
  let no : Env 2 → Prop := fun ρ => ρ 0 ≠ f 1
  let eq : Env 3 → Prop := fun ρ => ρ 0 = g 0
  apply Z.all (A := .atom no) (b := 1) (Δ := [.atom no,.ex (.atom eq)])
    (.head _) (by decide)
  · apply List.cons_subset_cons
    intro D hD
    rw [List.mem_singleton.mp hD]
    exact .tail _ (.head _)
  apply Z.ex (A := .atom eq) (u := .var 0) (b := 0)
    (Δ := [.atom (fun ρ => ρ 0 = g 0),.atom no]) (.tail _ (.head _)) (by decide) (by decide)
  · apply List.cons_subset_cons
    simp [List.cons_subset]
  apply Z.ax
  intro ρ
  by_cases he : ρ 0 = f 1
  · exact ⟨_,.head _,he.trans h.symm⟩
  · exact ⟨_,.tail _ (.head _),he⟩

theorem step (r : ℕ) (h : ∀ i, g (i+1) = f (g i)) :
    Z r 1 4 [(state g).dual,(state g).inc,owe 2 f] := by
  let no : Env 3 → Prop := fun ρ => ρ 0 ≠ g (ρ 1)
  let next : Formula 3 := .ex (.atom (fun ρ => ρ 0 = g (ρ 2+1)))
  apply Z.all (A := .atom no) (b := 3) (Δ := [.atom no,next,owe 3 f])
    (.head _) (by decide)
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  let A : Formula 4 := .all (.atom (fun ρ => ρ 0 ≠ f (ρ 1)))
  let B : Formula 3 := .all (.atom (fun ρ => ρ 0 ≠ f (ρ 1)))
  apply Z.ex (A := A) (u := .var 0) (b := 2) (Δ := [B,.atom no,next])
    (.tail _ (.tail _ (.head _))) (by decide) (by decide)
  · apply List.cons_subset_cons
    simp [List.cons_subset]
  let no' : Env 4 → Prop := fun ρ => ρ 1 ≠ g (ρ 2)
  let bad : Env 4 → Prop := fun ρ => ρ 0 ≠ f (ρ 1)
  let goal : Env 5 → Prop := fun ρ => ρ 0 = g (ρ 3+1)
  apply Z.all (A := .atom bad) (b := 1) (Δ := [.atom bad,.atom no',.ex (.atom goal)])
    (.head _) (by decide)
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  let yes : Env 4 → Prop := fun ρ => ρ 0 = g (ρ 2+1)
  apply Z.ex (A := .atom goal) (u := .var 0) (b := 0)
    (Δ := [.atom yes,.atom bad,.atom no']) (.tail _ (.tail _ (.head _))) (by decide) (by decide)
  · apply List.cons_subset_cons
    simp [List.cons_subset]
  apply Z.ax
  intro ρ
  by_cases a : ρ 1 = g (ρ 2)
  · by_cases b : ρ 0 = f (ρ 1)
    · exact ⟨yes,.head _,by unfold yes; rw [b,a,h]⟩
    · exact ⟨bad,.tail _ (.head _),b⟩
  · exact ⟨no',.tail _ (.tail _ (.head _)),a⟩

theorem supply (hr : 1 ≤ r) (ha : g 0 = f 1) (hb : ∀ i, g (i+1) = f (g i)) :
    Z r 1 6 [law (graph g),(law (graph f)).dual] := by
  apply Z.all (A := halt g) (b := 5) (Δ := [halt g,owe 1 f]) (.head _) (by decide)
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  apply Z.ind (A := state g) (u := .var 0) hr (.ex (.atom _)) (by decide) (.head _)
    (by decide : 3 < 5) (by decide : 4 < 5) _ _ (base r ha) (step r hb)
  · apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)
  · apply List.cons_subset_cons
    apply List.cons_subset_cons
    exact List.subset_cons_of_subset _ (List.Subset.refl _)

end Iteration

theorem Z.grow (hr : 2 ≤ r) (p : Z r 1 l [law (graph f)])
    (ha : g 0 = f 1) (hb : ∀ i, g (i+1) = f (g i)) :
    Z r 1 (max l 6+1) [law (graph g)] := by
  apply Z.cut hr (dual_law_rank (graph f)) (b := 6) (c := l) (by omega) (by omega)
    _ _ (Iteration.supply (by omega) ha hb) p
  · simp [List.cons_subset]
  · simp [List.cons_subset]

theorem Z.successor (r : ℕ) : Z r 1 2 [law (graph Nat.succ)] := by
  let R : Env 2 → Prop := fun ρ => ρ 0 = Nat.succ (ρ 1)
  apply Z.all (A := .ex (.atom R)) (b := 1) (Δ := [.ex (.atom R)]) (.head _) (by decide)
  · simp [List.cons_subset]
  apply Z.ex (A := .atom R) (u := .succ (.var 0)) (b := 0)
    (Δ := [.atom (fun ρ => ρ 0+1 = Nat.succ (ρ 0))]) (.head _) (by decide) (by decide)
  · apply List.cons_subset_cons
    simp
  exact Z.ax (fun _ => ⟨_,.head _,rfl⟩)

theorem Z.ackermann (hr : 2 ≤ r) (i : ℕ) : ∃ l, Z r 1 l [law (graph (ack i))] := by
  induction i with
  | zero =>
    rw [show ack 0 = Nat.succ from funext ack_zero]
    exact ⟨_,Z.successor _⟩
  | succ i ih =>
    obtain ⟨l,h⟩ := ih
    exact ⟨_,Z.grow hr h (ack_succ_zero i) (ack_succ_succ i)⟩

theorem Z.primitive_bound (hr : 2 ≤ r) (hp : Nat.Primrec p)
    (h : ∀ x, ∃ y ≤ p x, Q x y) : ∃ l, Z r 1 l [law Q] := by
  obtain ⟨i,hi⟩ := exists_lt_ack_of_nat_primrec hp
  obtain ⟨l,hl⟩ := Z.ackermann hr i
  refine ⟨_,Z.dominate_single hr hl ?_⟩
  intro x b hb
  obtain ⟨y,hy,hQ⟩ := h x
  exact ⟨y,hy.trans ((hi x).le.trans (le_of_eq hb.symm)),hQ⟩

#print axioms Z.grow
#print axioms Z.ackermann
#print axioms Z.primitive_bound

end GCut.Syntax
