/-
# Part I — monotone Boolean circuits, matchings, `prop:red01`, `prop:redR`
-/
import BoundedCoefficients.L_GradedNF

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace BoundedCoefficients

/-! ### Monotone Boolean circuits -/

/-- Monotone Boolean circuits (fan-in two, constants allowed); sharing = distinct sub-terms. -/
inductive BCirc (E : Type) : Type
  | var : E → BCirc E
  | tt : BCirc E
  | ff : BCirc E
  | or : BCirc E → BCirc E → BCirc E
  | and : BCirc E → BCirc E → BCirc E
  deriving DecidableEq

namespace BCirc

variable {E : Type} [DecidableEq E]

/-- Value on the graph (edge set) `G`. -/
def eval (G : Finset E) : BCirc E → Bool
  | var e => decide (e ∈ G)
  | tt => true
  | ff => false
  | or a b => eval G a || eval G b
  | and a b => eval G a && eval G b

/-- Monotone circuits compute monotone functions. -/
theorem eval_mono {G H : Finset E} (h : G ⊆ H) (B : BCirc E) : eval G B = true → eval H B = true := by
  induction B with
  | var e => simp only [eval, decide_eq_true_eq]; exact fun he => h he
  | tt => simp [eval]
  | ff => simp [eval]
  | or a b ha hb => simp only [eval, Bool.or_eq_true]; rintro (h1 | h1) <;> simp [ha, hb, h1]
  | and a b ha hb => simp only [eval, Bool.and_eq_true]; rintro ⟨h1, h2⟩; exact ⟨ha h1, hb h2⟩

/-- Distinct sub-terms. -/
def subs : BCirc E → Finset (BCirc E)
  | var e => {var e}
  | tt => {tt}
  | ff => {ff}
  | or a b => insert (or a b) (subs a ∪ subs b)
  | and a b => insert (and a b) (subs a ∪ subs b)

/-- `or`/`and` gates. -/
def IsGate : BCirc E → Prop
  | or _ _ => True
  | and _ _ => True
  | _ => False

instance : DecidablePred (IsGate (E := E)) := fun B => by
  cases B <;> simp only [IsGate] <;> infer_instance

/-- Number of (`or`/`and`) gates. -/
def gates (B : BCirc E) : ℕ := ((subs B).filter IsGate).card

/-- Total number of nodes (gates, inputs and constants). -/
def size (B : BCirc E) : ℕ := (subs B).card

theorem gates_le_size (B : BCirc E) : gates B ≤ size B := card_filter_le _ _

theorem mem_subs_self (B : BCirc E) : B ∈ subs B := by cases B <;> simp [subs]

end BCirc

/-! ### Graphs, matchings, the matching number -/

section Matching

variable {n : ℕ}

/-- `𝟙_G`. -/
def ind (G : Finset (Fin n × Fin n)) : Fin n × Fin n → ℝ := fun e => if e ∈ G then 1 else 0

/-- A matching: no two distinct edges share an endpoint. -/
def IsMatching (M : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ M, ∀ q ∈ M, (p.1 = q.1 ∨ p.2 = q.2) → p = q

instance (M : Finset (Fin n × Fin n)) : Decidable (IsMatching M) := by
  unfold IsMatching; infer_instance

/-- The matching number `ν(G)`. -/
def nu (G : Finset (Fin n × Fin n)) : ℕ := ((G.powerset.filter IsMatching)).sup card

/-- `G` has a perfect matching. -/
def HasPM (G : Finset (Fin n × Fin n)) : Prop := ∃ σ : Equiv.Perm (Fin n), ∀ i, (i, σ i) ∈ G

theorem le_nu {G M : Finset (Fin n × Fin n)} (hM : M ⊆ G) (hm : IsMatching M) : M.card ≤ nu G :=
  le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hM, hm⟩)

theorem exists_nu (G : Finset (Fin n × Fin n)) : ∃ M ⊆ G, IsMatching M ∧ M.card = nu G := by
  obtain ⟨M, hM, h⟩ := exists_mem_eq_sup (G.powerset.filter IsMatching)
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp [IsMatching]⟩⟩ card
  simp only [mem_filter, mem_powerset] at hM
  exact ⟨M, hM.1, hM.2, h.symm⟩

theorem IsMatching.card_le {M : Finset (Fin n × Fin n)} (hm : IsMatching M) : M.card ≤ n := by
  have : Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) := fun p hp q hq h => hm p hp q hq (Or.inl h)
  calc M.card = (M.image Prod.fst).card := (card_image_of_injOn this).symm
    _ ≤ (univ : Finset (Fin n)).card := card_le_univ _
    _ = n := by simp

theorem nu_le (G : Finset (Fin n × Fin n)) : nu G ≤ n := by
  obtain ⟨M, -, hm, h⟩ := exists_nu G; rw [← h]; exact hm.card_le

theorem IsMatching.subset {M M' : Finset (Fin n × Fin n)} (hm : IsMatching M) (h : M' ⊆ M) :
    IsMatching M' := fun p hp q hq hpq => hm p (h hp) q (h hq) hpq

/-- The graph of a permutation. -/
def permGraph (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) := univ.image (fun i => (i, σ i))

theorem mem_permGraph {σ : Equiv.Perm (Fin n)} {p : Fin n × Fin n} : p ∈ permGraph σ ↔ σ p.1 = p.2 := by
  simp only [permGraph, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; rfl
  · intro h; exact ⟨p.1, by rw [h]⟩

theorem permGraph_matching (σ : Equiv.Perm (Fin n)) : IsMatching (permGraph σ) := by
  intro p hp q hq h
  rw [mem_permGraph] at hp hq
  rcases h with h | h
  · exact Prod.ext h (by rw [← hp, ← hq, h])
  · have : p.1 = q.1 := σ.injective (by rw [hp, hq, h])
    exact Prod.ext this h

theorem card_permGraph (σ : Equiv.Perm (Fin n)) : (permGraph σ).card = n := by
  rw [permGraph, card_image_of_injective _ (fun i j h => by simpa using congrArg Prod.fst h)]; simp

theorem nu_of_HasPM {G : Finset (Fin n × Fin n)} (h : HasPM G) : nu G = n := by
  obtain ⟨σ, hσ⟩ := h
  refine le_antisymm (nu_le G) ?_
  calc n = (permGraph σ).card := (card_permGraph σ).symm
    _ ≤ nu G := ?_
  refine le_nu (fun p hp => ?_) (permGraph_matching σ)
  rw [mem_permGraph] at hp
  have : p = (p.1, σ p.1) := Prod.ext rfl hp.symm
  rw [this]; exact hσ _

/-- **`f_n(𝟙_G) = ν(G)`.** -/
theorem assign_ind (G : Finset (Fin n × Fin n)) : assign n (ind G) = nu G := by
  classical
  apply le_antisymm
  · refine sup'_le _ _ fun σ _ => ?_
    have : ∑ i, ind G (i, σ i) = ((permGraph σ).filter (· ∈ G)).card := by
      simp only [ind, sum_boole]
      rw [permGraph, filter_image, card_image_of_injective _ (fun i j h => by simpa using congrArg Prod.fst h)]
    rw [this]
    exact_mod_cast le_nu (fun p hp => (mem_filter.1 hp).2) ((permGraph_matching σ).subset (filter_subset _ _))
  · obtain ⟨M, hMG, hm, hcard⟩ := exists_nu G
    -- partner function
    let A := M.image Prod.fst
    let f : Fin n → Fin n := fun i => if h : ∃ j, (i, j) ∈ M then Classical.choose h else i
    have hf : ∀ p ∈ M, f p.1 = p.2 := by
      intro p hp
      have h : ∃ j, (p.1, j) ∈ M := ⟨p.2, hp⟩
      simp only [f, dif_pos h]
      have := Classical.choose_spec h
      exact congrArg Prod.snd (hm _ this p hp (Or.inl rfl))
    have hinj : Set.InjOn f A := by
      intro i hi j hj hij
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hi
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hj
      rw [hf p hp, hf q hq] at hij
      exact congrArg Prod.fst (hm p hp q hq (Or.inr hij))
    obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset (Fin n)))
      (by simp) (s := A) (f := f) (subset_univ _) hinj
    let σ : Equiv.Perm (Fin n) := g.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x))
    have hσ : ∀ p ∈ M, σ p.1 = p.2 := by
      intro p hp
      have := hg p.1 (mem_image_of_mem _ hp)
      simp only [σ, Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply]
      rw [this, hf p hp]
    have hle : (nu G : ℝ) ≤ ∑ i, ind G (i, σ i) := by
      rw [← hcard]
      have : ∑ i, ind G (i, σ i) ≥ ∑ i ∈ A, ind G (i, σ i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by unfold ind; split_ifs <;> norm_num)
      have hA : ∑ i ∈ A, ind G (i, σ i) = A.card := by
        rw [card_eq_sum_ones]; push_cast
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hi
        simp [ind, hσ p hp, hMG hp]
      have hcA : A.card = M.card := card_image_of_injOn (fun p hp q hq h => hm p hp q hq (Or.inl h))
      rw [hA, hcA] at this; exact this
    exact hle.trans (le_sup' (fun σ : Equiv.Perm (Fin n) => ∑ i, ind G (i, σ i)) (mem_univ σ))

theorem ind_inCube (G : Finset (Fin n × Fin n)) : Circ.InCube (ind G) := fun e => by
  unfold ind; split_ifs <;> norm_num

theorem ind_isBool (G : Finset (Fin n × Fin n)) : Circ.IsBool (ind G) := fun e => by
  unfold ind; split_ifs <;> simp

end Matching

end BoundedCoefficients

#print axioms BoundedCoefficients.assign_ind
