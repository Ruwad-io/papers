/-
# Article D — counting solutions with Pajor's inequality (`prop:csp`(a), `lem:pivot`, `rem:complete`)
-/
import CompleteInstances.D

open Finset

set_option linter.unusedSectionVars false

namespace CompleteInstances

variable {α : Type*} [DecidableEq α] [Fintype α]

/-! ## `prop:csp`(a): Boolean 3-CSP with missing triples -/

/-- A Boolean 3-CSP instance with missing triples: `csp t = some F_t` (a non-empty set of forbidden
words, words on `t` being represented by full words, only their restriction to `t` mattering)
for a present triple `t`, `none` for a missing one. -/
def CspSat (csp : Finset α → Option (Finset (α → Bool))) (x : α → Bool) : Prop :=
  ∀ t F, csp t = some F → ∀ w ∈ F, ¬ ∀ i ∈ t, x i = w i

/-- `cl_3(𝓜)`: the number of sets all of whose 3-subsets are missing. -/
def cl3 (csp : Finset α → Option (Finset (α → Bool))) : ℕ :=
  (univ.filter fun Y : Finset α => ∀ t ⊆ Y, t.card = 3 → csp t = none).card

/-- `prop:csp`(a), counting part: an instance whose present triples carry non-empty sets of forbidden
words has at most `cl_3(𝓜)` satisfying assignments. -/
theorem csp_count (csp : Finset α → Option (Finset (α → Bool)))
    (hne : ∀ t F, csp t = some F → F.Nonempty) [DecidablePred (CspSat csp)] :
    (univ.filter (CspSat csp)).card ≤ cl3 csp := by
  refine (pajor _).trans (card_le_card fun Y hY => ?_)
  rw [mem_filter] at hY ⊢
  refine ⟨mem_univ _, fun t ht h3 => ?_⟩
  cases h : csp t with
  | none => rfl
  | some F =>
    obtain ⟨w, hw⟩ := hne t F h
    obtain ⟨x, hx, hxw⟩ := hY.2 w
    exact absurd (fun i hi => hxw i (ht hi)) ((mem_filter.1 hx).2 t F h w hw)

/-! ## `lem:pivot` and `rem:complete`: `|𝓕| ≤ 2 cl(M_p)` for NAE-3-SAT -/

/-- The number of cliques of `M_p`: sets `Y ∌ p` such that `{p,i,j}` is missing for all `i ≠ j` in
`Y`. -/
def clM (inst : Finset α → Option (α → Bool)) (p : α) : ℕ :=
  (univ.filter fun Y : Finset α => p ∉ Y ∧ ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → inst {p, i, j} = none).card

lemma violates_compl {t : Finset α} {s x : α → Bool} :
    Violates t s (fun i => !x i) ↔ Violates t s x := by
  unfold Violates
  constructor
  · rintro (h | h)
    · right; intro i hi; have := h i hi; cases hx : x i <;> simp_all
    · left; intro i hi; have := h i hi; cases hx : x i <;> simp_all
  · rintro (h | h)
    · right; intro i hi; show (!x i) = !s i; rw [h i hi]
    · left; intro i hi; show (!x i) = s i; rw [h i hi]; simp

/-- `lem:pivot` (bound on `|A_{n-1}|`) and `rem:complete` (last sentence): the satisfying assignments
of a NAE-3-SAT instance number
at most `2 cl(M_p)` for every variable `p`. -/
theorem nae_count_le (inst : Finset α → Option (α → Bool)) [DecidablePred (Sat inst)] (p : α) :
    (univ.filter (Sat inst)).card ≤ 2 * clM inst p := by
  classical
  set F := univ.filter (Sat inst)
  set F0 := F.filter fun x => x p = false
  set F1 := F.filter fun x => x p = true
  -- complementation maps `F1` into `F0`
  have h10 : F1.card ≤ F0.card := by
    refine card_le_card_of_injOn (fun x i => !x i) (fun x hx => ?_) (fun x _ y _ h => ?_)
    · simp only [F1, F0, F, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and] at hx ⊢
      refine ⟨fun t s hs => ?_, by simp [hx.2]⟩
      rw [violates_compl]; exact hx.1 t s hs
    · funext i; have := congrFun h i; simpa using this
  have hsplit : F.card = F0.card + F1.card := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun x _ h0 h1 => by simp_all)]
    congr 1; ext x; simp only [F0, F1, mem_union, mem_filter]
    cases x p <;> simp
  -- Pajor for `F0`: its shattered sets are cliques of `M_p`
  have hF0 : F0.card ≤ clM inst p := by
    refine (pajor F0).trans (card_le_card fun Y hY => ?_)
    rw [mem_filter] at hY ⊢
    have hpY : p ∉ Y := fun hp => by
      obtain ⟨x, hx, hxa⟩ := hY.2 fun _ => true
      have := hxa p hp
      simp [F0] at hx; rw [hx.2] at this; simp at this
    refine ⟨mem_univ _, hpY, fun i hi j hj hij => ?_⟩
    · cases h : inst {p, i, j} with
      | none => rfl
      | some s =>
        exfalso
        -- the word on `{i,j}` agreeing with whichever of `s, s̄` is `0` at `p`
        let a : α → Bool := fun k => if s p then !s k else s k
        obtain ⟨x, hx, hxa⟩ := hY.2 a
        simp only [F0, F, mem_filter, mem_univ, true_and] at hx
        apply hx.1 _ _ h
        cases hsp : s p
        · left; intro k hk
          simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          · rw [hx.2, hsp]
          · rw [hxa k hi]; simp [a, hsp]
          · rw [hxa k hj]; simp [a, hsp]
        · right; intro k hk
          simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          · rw [hx.2, hsp]; rfl
          · rw [hxa k hi]; simp [a, hsp]
          · rw [hxa k hj]; simp [a, hsp]
  omega

end CompleteInstances

#print axioms CompleteInstances.csp_count
#print axioms CompleteInstances.nae_count_le
