import BoundedCoefficients.L_Bool

/-!
# Part I — `prop:rigid` (first claim: translation rigidity)

Article statement (prop:rigid): *In a graded circuit, `g(1_{G ∪ row i}) = g(1_G) + (r_g)_i` whenever
row `i` of `G` is empty, and similarly for columns. Consequently, if the output is a sum of gates with
values in `{0,1}` on `{0,1}^E`, then `Δ ≥ n + 4⌊n/2⌋`.*

Formalised here: the first claim (rows and columns), exactly as stated, as a corollary of covariance.
The "consequently" part is NOT formalised (gap noted in `L-ETAT.md`).
-/

open Finset

namespace BoundedCoefficients

variable {n : ℕ}

/-- Row `i` as an edge set. -/
def rowSet (i : Fin n) : Finset (Fin n × Fin n) := univ.filter (fun e => e.1 = i)
/-- Column `j` as an edge set. -/
def colSet (j : Fin n) : Finset (Fin n × Fin n) := univ.filter (fun e => e.2 = j)

theorem ind_union_row (G : Finset (Fin n × Fin n)) (i : Fin n) (hG : ∀ e ∈ G, e.1 ≠ i) :
    ind (G ∪ rowSet i) = ind G + oplus (Pi.single i 1) 0 := by
  funext e
  simp only [ind, Pi.add_apply, oplus, rowSet, mem_union, mem_filter, mem_univ, true_and,
    Pi.zero_apply, add_zero, Pi.single_apply]
  by_cases h1 : e.1 = i
  · have : e ∉ G := fun h => hG e h h1
    simp [h1, this]
  · simp [h1]

theorem ind_union_col (G : Finset (Fin n × Fin n)) (j : Fin n) (hG : ∀ e ∈ G, e.2 ≠ j) :
    ind (G ∪ colSet j) = ind G + oplus 0 (Pi.single j 1) := by
  funext e
  simp only [ind, Pi.add_apply, oplus, colSet, mem_union, mem_filter, mem_univ, true_and,
    Pi.zero_apply, zero_add, Pi.single_apply]
  by_cases h1 : e.2 = j
  · have : e ∉ G := fun h => hG e h h1
    simp [h1, this]
  · simp [h1]

namespace Circ

/-- **`prop:rigid`**, first claim (rows and columns). -/
theorem prop_rigid (C : Circ (Fin n × Fin n)) (hC : Graded C) (G : Finset (Fin n × Fin n)) :
    (∀ i, (∀ e ∈ G, e.1 ≠ i) → eval (ind (G ∪ rowSet i)) C = eval (ind G) C + ((bideg C).1 i : ℝ)) ∧
    (∀ j, (∀ e ∈ G, e.2 ≠ j) → eval (ind (G ∪ colSet j)) C = eval (ind G) C + ((bideg C).2 j : ℝ)) := by
  constructor
  · intro i hi
    rw [ind_union_row G i hi, covariant C hC]
    simp [Pi.single_apply]
  · intro j hj
    rw [ind_union_col G j hj, covariant C hC]
    simp [Pi.single_apply]

end Circ

end BoundedCoefficients

#print axioms BoundedCoefficients.Circ.prop_rigid
