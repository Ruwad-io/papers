/-
# Part I — `thm:maxmin` (`(max,min,+)` circuits)
-/
import BoundedCoefficients.L_Red

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace BoundedCoefficients

variable {n : ℕ}

/-- A matching extends to a permutation. -/
theorem exists_perm_extending (M : Finset (Fin n × Fin n)) (hm : IsMatching M) :
    ∃ σ : Equiv.Perm (Fin n), ∀ p ∈ M, σ p.1 = p.2 := by
  classical
  let A := M.image Prod.fst
  let f : Fin n → Fin n := fun i => if h : ∃ j, (i, j) ∈ M then Classical.choose h else i
  have hf : ∀ p ∈ M, f p.1 = p.2 := by
    intro p hp
    have h : ∃ j, (p.1, j) ∈ M := ⟨p.2, hp⟩
    simp only [f, dif_pos h]
    exact congrArg Prod.snd (hm _ (Classical.choose_spec h) p hp (Or.inl rfl))
  have hinj : Set.InjOn f A := by
    intro i hi j hj hij
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hi
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hj
    rw [hf p hp, hf q hq] at hij
    exact congrArg Prod.fst (hm p hp q hq (Or.inr hij))
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset (Fin n)))
    (by simp) (s := A) (f := f) (subset_univ _) hinj
  refine ⟨g.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x)), fun p hp => ?_⟩
  simp only [Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply]
  rw [hg p.1 (mem_image_of_mem _ hp), hf p hp]

theorem HasPM_of_nu (G : Finset (Fin n × Fin n)) (h : n ≤ nu G) : HasPM G := by
  obtain ⟨M, hMG, hm, hc⟩ := exists_nu G
  obtain ⟨σ, hσ⟩ := exists_perm_extending M hm
  have hA : M.image Prod.fst = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn (fun p hp q hq h => hm p hp q hq (Or.inl h)), hc, card_univ, Fintype.card_fin]
    exact h
  refine ⟨σ, fun i => ?_⟩
  have : i ∈ M.image Prod.fst := by rw [hA]; exact mem_univ i
  obtain ⟨p, hp, rfl⟩ := mem_image.1 this
  rw [hσ p hp]
  exact hMG hp

/-- `(max,min,+)` circuits (no constants). -/
inductive MCirc (E : Type) : Type
  | var : E → MCirc E
  | max : MCirc E → MCirc E → MCirc E
  | min : MCirc E → MCirc E → MCirc E
  | add : MCirc E → MCirc E → MCirc E
  deriving DecidableEq

namespace MCirc

variable {E : Type} [DecidableEq E]

def eval (w : E → ℝ) : MCirc E → ℝ
  | var e => w e
  | max a b => Max.max (eval w a) (eval w b)
  | min a b => Min.min (eval w a) (eval w b)
  | add a b => eval w a + eval w b

def subs : MCirc E → Finset (MCirc E)
  | var e => {var e}
  | max a b => insert (max a b) (subs a ∪ subs b)
  | min a b => insert (min a b) (subs a ∪ subs b)
  | add a b => insert (add a b) (subs a ∪ subs b)

/-- Size (number of gates). -/
def size (C : MCirc E) : ℕ := (subs C).card

/-- `min(a,b) = -max(-a,-b)`. -/
def toCirc : MCirc E → Circ E
  | var e => Circ.var e
  | max a b => Circ.max (toCirc a) (toCirc b)
  | min a b => Circ.neg (Circ.max (Circ.neg (toCirc a)) (Circ.neg (toCirc b)))
  | add a b => Circ.add (toCirc a) (toCirc b)

theorem eval_toCirc (w : E → ℝ) (C : MCirc E) : Circ.eval w (toCirc C) = eval w C := by
  induction C with
  | var e => rfl
  | max a b ha hb => simp [toCirc, Circ.eval, eval, ha, hb]
  | min a b ha hb => simp [toCirc, Circ.eval, eval, ha, hb, max_neg_neg]
  | add a b ha hb => simp [toCirc, Circ.eval, eval, ha, hb]

theorem negDeg_toCirc (C : MCirc E) : Circ.negDeg (toCirc C) = 0 := by
  unfold Circ.negDeg
  induction C with
  | var e => rfl
  | max a b ha hb => simp [toCirc, Circ.pn, ha, hb]
  | min a b ha hb => simp [toCirc, Circ.pn, ha, hb]
  | add a b ha hb => simp [toCirc, Circ.pn, ha, hb]

/-- New gates of the translation. -/
def newT : MCirc E → Finset (Circ E)
  | min a b => {toCirc (min a b), Circ.max (Circ.neg (toCirc a)) (Circ.neg (toCirc b)),
      Circ.neg (toCirc a), Circ.neg (toCirc b)}
  | u => {toCirc u}

theorem subs_toCirc (C : MCirc E) : Circ.subs (toCirc C) ⊆ (subs C).biUnion newT := by
  have hmem : ∀ u : MCirc E, newT u ⊆ (subs u).biUnion newT := fun u x hx =>
    mem_biUnion.2 ⟨u, by cases u <;> simp [subs], hx⟩
  have hmono : ∀ {a C : MCirc E}, subs a ⊆ subs C → (subs a).biUnion newT ⊆ (subs C).biUnion newT :=
    fun h x hx => by
      obtain ⟨u, hu, hx⟩ := mem_biUnion.1 hx; exact mem_biUnion.2 ⟨u, h hu, hx⟩
  induction C with
  | var e => simp [toCirc, Circ.subs, subs, newT]
  | max a b ha hb =>
    simp only [toCirc, Circ.subs]
    refine insert_subset (hmem _ (by simp [newT, toCirc])) (union_subset ?_ ?_)
    · exact ha.trans (hmono (by intro x hx; simp [subs, hx]))
    · exact hb.trans (hmono (by intro x hx; simp [subs, hx]))
  | add a b ha hb =>
    simp only [toCirc, Circ.subs]
    refine insert_subset (hmem _ (by simp [newT, toCirc])) (union_subset ?_ ?_)
    · exact ha.trans (hmono (by intro x hx; simp [subs, hx]))
    · exact hb.trans (hmono (by intro x hx; simp [subs, hx]))
  | min a b ha hb =>
    simp only [toCirc, Circ.subs]
    have sa := ha.trans (hmono (C := min a b) (by intro x hx; simp [subs, hx]))
    have sb := hb.trans (hmono (C := min a b) (by intro x hx; simp [subs, hx]))
    refine insert_subset (hmem _ (by simp [newT, toCirc])) (insert_subset (hmem _ (by simp [newT])) (union_subset ?_ ?_))
    · exact insert_subset (hmem _ (by simp [newT])) sa
    · exact insert_subset (hmem _ (by simp [newT])) sb

theorem size_toCirc (C : MCirc E) : Circ.size (toCirc C) ≤ 4 * size C := by
  unfold Circ.size size
  refine (card_le_card (subs_toCirc C)).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ 4 fun u _ => ?_).trans (by rw [smul_eq_mul, mul_comm])
  cases u <;> simp only [newT] <;> first | exact card_le_four | simp

theorem wires_le (C : Circ E) : Circ.wires C ≤ 2 * Circ.size C := by
  unfold Circ.wires Circ.size
  calc ∑ t ∈ Circ.subs C, Circ.arity t ≤ ∑ _t ∈ Circ.subs C, 2 := sum_le_sum fun t _ => Circ.arity_le_two t
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

end MCirc

/-- The monotone circuit complexity `M(n)` of bipartite perfect matching (number of gates). -/
noncomputable def Mmono (n : ℕ) : ℕ :=
  sInf {s | ∃ B : BCirc (Fin n × Fin n), (∀ G, B.eval G = true ↔ HasPM G) ∧ BCirc.gates B = s}

/-- **`thm:maxmin`**.  Every `(max,min,+)` circuit of size `s` that agrees with `f_n` on `{0,1}^{n×n}`
satisfies `M(n) ≤ 4(n+1)²(8s+1)`, i.e. `s ≥ M(n)/O(n²)`.  (The lower bound `M(n) ≥ 2^{n^{1/3-o(1)}}`
of Cavalar–Göös–Riazanov–Sofronova–Sokolov is cited, not used.) -/
theorem thm_maxmin (C : MCirc (Fin n × Fin n)) (hC : ∀ G, C.eval (ind G) = nu G) :
    Mmono n ≤ 4 * (n + 1) ^ 2 * (8 * C.size + 1) := by
  set D := MCirc.toCirc C
  have hD : ∀ G, Circ.eval (ind G) D = nu G := fun G => by rw [MCirc.eval_toCirc, hC]
  obtain ⟨-, hsep, B, hB, hsize⟩ := prop_red01 D hD
  rw [MCirc.negDeg_toCirc] at hsep
  simp only [Nat.zero_min, add_zero] at hsep
  have hBpm : ∀ G, B.eval G = true ↔ HasPM G := by
    intro G
    rw [hB G, decide_eq_true_iff]
    constructor
    · intro h
      by_contra hno
      exact hsep.2 G (by
        by_contra hge; push Not at hge; exact hno (HasPM_of_nu G hge)) h
    · exact hsep.1 G
  have hmem : BCirc.gates B ∈ {s | ∃ B : BCirc (Fin n × Fin n), (∀ G, B.eval G = true ↔ HasPM G) ∧ BCirc.gates B = s} :=
    ⟨B, hBpm, rfl⟩
  calc Mmono n ≤ BCirc.gates B := Nat.sInf_le hmem
    _ ≤ B.size := BCirc.gates_le_size B
    _ ≤ 4 * (n + 1) ^ 2 * (Circ.wires D + 1) := hsize
    _ ≤ 4 * (n + 1) ^ 2 * (8 * C.size + 1) := by
        have h1 := MCirc.wires_le D
        have h2 : Circ.size D ≤ 4 * C.size := MCirc.size_toCirc C
        gcongr; omega

end BoundedCoefficients

#print axioms BoundedCoefficients.thm_maxmin
