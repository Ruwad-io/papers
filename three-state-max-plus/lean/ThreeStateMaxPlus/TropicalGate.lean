import ThreeStateMaxPlus.Graph
import ThreeStateMaxPlus.TropicalReset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.EquivFin

/-!
The weight of a head measures exactly the failure of an equality among three coordinates. Odd
codes make the equality unambiguous. The same unary letter serves the six progressions of the
module Machine.
-/
namespace GMachine.Tropical

abbrev I := Fin 3

def B : Shape → I
  | .aa => 0
  | .bb => 2
  | .ab => 1
  | .ba => 0
  | .ac => 1
  | .ca => 2

def C : Shape → I
  | .aa => 2
  | .bb => 0
  | .ab => 0
  | .ba => 1
  | .ac => 2
  | .ca => 1

theorem BC (d : Shape) : B d ≠ C d := by cases d <;> decide

def tone (a : I) (y : ℤ) : Scores := fun i => if i = a then 2*y else -y
def pair (d : Shape) (k y : ℤ) : Scores := fun i => tone (B d) k i + tone (C d) y i
def slope (j : I) : ℤ := if j = 0 then -4 else if j = 1 then -1 else 5
def L (a : I) : I := if a = 0 then 1 else 0
def R (a : I) : I := if a = 2 then 1 else 2
def mass (x : Scores) : ℤ := x 0 + x 1 + x 2
def tie (a : I) (x : Scores) := x (L a) = x (R a)

theorem l_ne (a : I) : L a ≠ a := by fin_cases a <;> decide
theorem r_ne (a : I) : R a ≠ a := by fin_cases a <;> decide
theorem others (a i : I) (h : i ≠ a) : i = L a ∨ i = R a := by
  fin_cases a <;> fin_cases i <;> simp_all [L,R]

theorem mass_tone (a : I) (y : ℤ) : mass (tone a y) = 0 := by
  fin_cases a <;> simp [mass,tone] <;> omega

theorem mass_split (x : Scores) (a : I) : mass x = x a + x (L a) + x (R a) := by
  fin_cases a <;> simp [mass,L,R] <;> ring

theorem mass_pair (d : Shape) (k y : ℤ) : mass (pair d k y) = 0 := by
  have h := mass_tone (B d) k
  have h' := mass_tone (C d) y
  unfold mass pair at *
  omega

theorem tie_tone (a : I) (y : ℤ) : tie a (tone a y) := by
  simp [tie,tone,l_ne,r_ne]

theorem tone_inj {a : I} {x y : ℤ} (h : tone a x = tone a y) : x = y := by
  have := congrFun h a
  simp [tone] at this
  omega

/-- One slope for the six shapes of tests. -/
theorem six (d : Shape) (j : I) :
    slope j = tone (C d) d.q j - tone (B d) d.p j := by
  cases d <;> fin_cases j <;> decide

theorem tie_pair (d : Shape) (a : I) (u v : ℤ)
    (h : tie a (pair d (2*u) (2*v+1))) : a = C d ∧ 2*u = 0 := by
  cases d <;> fin_cases a <;> simp [tie,pair,tone,L,R,B,C] at * <;> omega

def unary (D : ℤ) : Op := fun x j => x j + D * slope j

def gate (a : I) (d : Shape) (p q : ℤ) : Op := fun x j =>
  (if j = B d then x a else max (x (L a)) (x (R a))) +
  (tone (C d) q j - tone (B d) p j)

theorem unary_matrix (D : ℤ) : MatrixLetter (unary D) := by
  refine ⟨fun i j => if i = j then some (D*slope j) else none,fun x j =>
    ⟨⟨j,_,by simp,rfl⟩,?_⟩⟩
  intro i e h
  dsimp only at h
  split at h
  · rename_i h'
    cases h'
    cases h
    exact le_rfl
  · contradiction

theorem gate_matrix (a : I) (d : Shape) (p q : ℤ) :
    MatrixLetter (gate a d p q) := by
  let f := fun j => tone (C d) q j - tone (B d) p j
  refine ⟨fun i j => if j = B d then (if i = a then some (f j) else none)
    else (if i = a then none else some (f j)),fun x j => ?_⟩
  by_cases h : j = B d
  · refine ⟨⟨a,f j,by simp [h],by simp [gate,h,f]⟩,?_⟩
    intro i e he
    simp [h] at he
    obtain ⟨rfl,rfl⟩ := he
    simp [gate,h,f]
  · constructor
    · rcases le_total (x (L a)) (x (R a)) with hle | hle
      · exact ⟨R a,f j,by simp [h,r_ne],by simp [gate,h,f,max_eq_right hle]⟩
      · exact ⟨L a,f j,by simp [h,l_ne],by simp [gate,h,f,max_eq_left hle]⟩
    · intro i e he
      simp [h] at he
      obtain ⟨hi,rfl⟩ := he
      rw [gate,ite_eq_right h]
      rcases others _ _ hi with rfl | rfl
      · exact add_le_add_left (le_max_left _ _) _
      · exact add_le_add_left (le_max_right _ _) _

theorem unary_mass (D : ℤ) (x : Scores) : mass (unary D x) = mass x := by
  simp [mass,unary,slope]
  ring

theorem gate_mass (a : I) (d : Shape) (p q : ℤ) (x : Scores) :
    mass x ≤ mass (gate a d p q x) ∧ (mass (gate a d p q x) = mass x → tie a x) := by
  have h := mass_tone (C d) q
  have h' := mass_tone (B d) p
  rw [mass_split _ (B d)] at h h'
  rw [mass_split x a, mass_split _ (B d)]
  simp only [gate,ite_true,ite_eq_right (l_ne _),ite_eq_right (r_ne _),tie]
  omega

theorem gate_pure (a : I) (d : Shape) (p q y : ℤ) :
    gate a d p q (tone a y) = pair d (y-p) q := by
  funext j
  by_cases hj : j = B d <;> simp [gate,pair,tone,hj,l_ne,r_ne] <;> ring

theorem unary_pair (D : ℤ) (d : Shape) (k y : ℤ) :
    unary D (pair d k y) = pair d (k-D*d.p) (y+D*d.q) := by
  funext j
  unfold unary pair
  rw [six d j]
  unfold tone
  split_ifs <;> ring

/-- When the sum is zero again, each coordinate returns exactly to the value required by the
terminal reading. -/
theorem end_test (x : Scores) (y : ℤ) (hx : 0 ≤ mass x)
    (ht : ¬∃ j, 1 ≤ x j + (-tone 2 y j)) : x = tone 2 y := by
  push Not at ht
  have h := mass_tone 2 y
  unfold mass at h hx
  funext j
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  have hcase : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
  rcases hcase with rfl | rfl | rfl <;> omega

#print axioms GMachine.Tropical.tie_pair
#print axioms GMachine.Tropical.gate_mass
#print axioms GMachine.Tropical.six
#print axioms GMachine.Tropical.gate_matrix
#print axioms GMachine.Tropical.unary_pair
#print axioms GMachine.Tropical.end_test

end GMachine.Tropical
