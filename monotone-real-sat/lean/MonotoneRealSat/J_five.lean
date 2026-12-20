import Mathlib

/-!
# Article J — `lem:five` (cinq occurrences) : le gadget à sept ancres ; `thm:sparse` : remplissage

* `seven_anchor_unique` : les clauses `¬a_i ∨ a_{i+1} ∨ a_{i+2}` (`i mod 7`) et les clauses négatives
  sur `{0,2,4}, {1,3,5}, {1,4,6}, {2,3,5}` n'ont que la solution nulle (vérification exhaustive,
  `decide`, 128 affectations).
* `seven_anchor_occ` : dans le gadget, `a₀` et `a₆` apparaissent 4 fois, les autres 5 fois.
* `extra_var` : avec la clause `(¬u ∨ a₀ ∨ a₆)`, `u` est forcé à `0`.
* `sum_sevens_eights` : tout entier `≥ 42` est somme de 7 et de 8 (remplissage de `thm:sparse`).
La transformation générale de `lem:five` (copies, implications cycliques, comptes `8t`, `13t`,
bijection des modèles) n'est pas formalisée.
-/

namespace MonotoneRealSat

/-- A literal on the seven anchors: variable and sign (`true` = positive). -/
abbrev Lit7 := Fin 7 × Bool

/-- The eleven clauses of the seven-anchor gadget. -/
def gadget : List (List Lit7) :=
  (List.finRange 7).map (fun i => [(i, false), (i + 1, true), (i + 2, true)]) ++
  [[(0, false), (2, false), (4, false)], [(1, false), (3, false), (5, false)],
   [(1, false), (4, false), (6, false)], [(2, false), (3, false), (5, false)]]

def satLit (a : Fin 7 → Bool) (l : Lit7) : Bool := a l.1 == l.2

def satCNF (a : Fin 7 → Bool) (F : List (List Lit7)) : Bool := F.all (fun C => C.any (satLit a))

/-- The all-zero word is the only solution of the seven-anchor gadget. -/
theorem seven_anchor_unique (a : Fin 7 → Bool) :
    satCNF a gadget = true ↔ a = fun _ => false := by
  constructor
  · intro h
    have key : ∀ a : Fin 7 → Bool, satCNF a gadget = true → ∀ i, a i = false := by
      set_option maxRecDepth 20000 in decide
    funext i; exact key a h i
  · rintro rfl; decide

/-- Occurrences inside the gadget: `a₀, a₆` four times, the others five times. -/
theorem seven_anchor_occ :
    (List.finRange 7).map (fun v => (gadget.map (fun C => (C.filter (fun l => l.1 == v)).length)).sum)
      = [4, 5, 5, 5, 5, 5, 4] := by decide

/-- An extra variable `u` with the clause `(¬u ∨ a₀ ∨ a₆)` is forced to `0` when the anchors are. -/
theorem extra_var (u : Bool) (a : Fin 7 → Bool) (ha : satCNF a gadget = true)
    (hc : (!u || a 0 || a 6) = true) : u = false := by
  have := (seven_anchor_unique a).mp ha
  subst this; simpa using hc

/-- Every integer `≥ 42` is a sum of `7`s and `8`s. -/
theorem sum_sevens_eights (n : ℕ) (hn : 42 ≤ n) : ∃ a b : ℕ, n = 7 * a + 8 * b :=
  ⟨6 + (n - 42) / 7 - (n - 42) % 7, (n - 42) % 7, by
    have h1 := Nat.div_add_mod (n - 42) 7
    have h2 := Nat.mod_lt (n - 42) (by norm_num : 7 > 0)
    omega⟩

end MonotoneRealSat

#print axioms MonotoneRealSat.seven_anchor_unique
#print axioms MonotoneRealSat.seven_anchor_occ
#print axioms MonotoneRealSat.extra_var
#print axioms MonotoneRealSat.sum_sevens_eights
