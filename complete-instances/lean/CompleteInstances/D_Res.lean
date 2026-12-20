/-
# Article D — resolution width, restrictions and unit propagation (`sec:width`)

Clauses are finite sets of literals `(x, b)`; the literal `(x, b)` is true under an assignment `v`
iff `v x = b`. `RDer F w C` is the standard notion (`sec:width`): `C` has a resolution derivation
from `F` all of whose clauses have at most `w` literals (resolvent `C ∨ D` of `C ∨ x` and `D ∨ ¬x`).
`wid F` is the smallest width of a refutation (derivation of the empty clause).
-/
import Mathlib

open Finset

set_option linter.unusedSectionVars false

namespace CompleteInstances

section Res

variable {α : Type*} [DecidableEq α]

/-- A clause: a finite set of literals; `(x, b)` stands for `v_x` if `b = true`, `¬v_x` otherwise. -/
abbrev Clause (α : Type*) := Finset (α × Bool)

/-- A total assignment satisfies a CNF. -/
def CSat (F : Finset (Clause α)) (v : α → Bool) : Prop := ∀ C ∈ F, ∃ l ∈ C, v l.1 = l.2

/-- Resolution derivations of width `≤ w` (`sec:width`): every clause is a clause of `F` or the
resolvent `C ∪ D` of `C ∪ {x}` and `D ∪ {¬x}` (with `x ∉ C`, `¬x ∉ D`); every clause has at most `w`
literals. -/
inductive RDer (F : Finset (Clause α)) (w : ℕ) : Clause α → Prop
  | ax {C : Clause α} : C ∈ F → C.card ≤ w → RDer F w C
  | res {C D : Clause α} (x : α) (b : Bool) : (x, b) ∉ C → (x, !b) ∉ D →
      RDer F w (insert (x, b) C) → RDer F w (insert (x, !b) D) → (C ∪ D).card ≤ w → RDer F w (C ∪ D)

/-- `w(F)`: the smallest width of a resolution refutation of `F` (`0` if there is none, which by
completeness happens only for satisfiable `F`). -/
noncomputable def wid (F : Finset (Clause α)) : ℕ := sInf {w | RDer F w ∅}

/-- An auxiliary, more permissive calculus (resolution without side conditions, plus weakening);
it derives a superset of a clause derivable in `RDer` with the same width (`Der.toRDer`). -/
inductive Der (F : Finset (Clause α)) (w : ℕ) : Clause α → Prop
  | ax {C : Clause α} : C ∈ F → C.card ≤ w → Der F w C
  | res {C D : Clause α} (x : α) (b : Bool) :
      Der F w (insert (x, b) C) → Der F w (insert (x, !b) D) → (C ∪ D).card ≤ w → Der F w (C ∪ D)
  | weak {C D : Clause α} : Der F w C → C ⊆ D → D.card ≤ w → Der F w D

variable {F F' : Finset (Clause α)} {w : ℕ}

lemma Der.card_le {C : Clause α} (h : Der F w C) : C.card ≤ w := by
  cases h <;> assumption

lemma RDer.card_le {C : Clause α} (h : RDer F w C) : C.card ≤ w := by
  cases h <;> assumption

lemma RDer.toDer {C : Clause α} (h : RDer F w C) : Der F w C := by
  induction h with
  | ax h1 h2 => exact Der.ax h1 h2
  | res x b _ _ _ _ h ih1 ih2 => exact Der.res x b ih1 ih2 h

lemma Der.mono {C : Clause α} (h : Der F w C) {w' : ℕ} (hw : w ≤ w') : Der F w' C := by
  induction h with
  | ax h1 h2 => exact Der.ax h1 (h2.trans hw)
  | res x b _ _ h ih1 ih2 => exact Der.res x b ih1 ih2 (h.trans hw)
  | weak _ hs h ih => exact Der.weak ih hs (h.trans hw)

lemma Der.trans (hF : ∀ C ∈ F', Der F w C) {D : Clause α} (h : Der F' w D) : Der F w D := by
  induction h with
  | ax h1 _ => exact hF _ h1
  | res x b _ _ h ih1 ih2 => exact Der.res x b ih1 ih2 h
  | weak _ hs h ih => exact Der.weak ih hs h

lemma Der.toRDer {C : Clause α} (h : Der F w C) : ∃ C' ⊆ C, RDer F w C' := by
  induction h with
  | ax h1 h2 => exact ⟨_, subset_rfl, RDer.ax h1 h2⟩
  | @res C D x b _ _ h ih1 ih2 =>
    obtain ⟨C1, hC1, r1⟩ := ih1
    obtain ⟨D1, hD1, r2⟩ := ih2
    by_cases hx : (x, b) ∈ C1
    · by_cases hy : (x, !b) ∈ D1
      · have e1 : insert (x, b) (C1.erase (x, b)) = C1 := insert_erase hx
        have e2 : insert (x, !b) (D1.erase (x, !b)) = D1 := insert_erase hy
        have s1 : C1.erase (x, b) ⊆ C := by
          intro l hl; have := hC1 (mem_of_mem_erase hl)
          rcases mem_insert.1 this with h' | h'
          · exact absurd h' (ne_of_mem_erase hl)
          · exact h'
        have s2 : D1.erase (x, !b) ⊆ D := by
          intro l hl; have := hD1 (mem_of_mem_erase hl)
          rcases mem_insert.1 this with h' | h'
          · exact absurd h' (ne_of_mem_erase hl)
          · exact h'
        refine ⟨_, union_subset_union s1 s2, RDer.res x b (notMem_erase _ _) (notMem_erase _ _)
          (by rwa [e1]) (by rwa [e2]) ((card_le_card (union_subset_union s1 s2)).trans h)⟩
      · refine ⟨D1, ?_, r2⟩
        intro l hl; have := hD1 hl
        rcases mem_insert.1 this with h' | h'
        · exact absurd (h' ▸ hl) hy
        · exact subset_union_right h'
    · refine ⟨C1, ?_, r1⟩
      intro l hl; have := hC1 hl
      rcases mem_insert.1 this with h' | h'
      · exact absurd (h' ▸ hl) hx
      · exact subset_union_left h'
  | weak _ hs _ ih =>
    obtain ⟨C1, hC1, r1⟩ := ih
    exact ⟨C1, hC1.trans hs, r1⟩

lemma wid_le {w : ℕ} (h : Der F w ∅) : wid F ≤ w := by
  obtain ⟨C', hC', r⟩ := h.toRDer
  rw [subset_empty] at hC'; subst hC'
  exact Nat.sInf_le r

/-- In a CNF whose clauses have at most two literals, every derived clause has at most two
literals: resolution never leaves width `2`. -/
lemma RDer.two (hF : ∀ C ∈ F, C.card ≤ 2) {C : Clause α} (h : RDer F w C) : RDer F 2 C := by
  induction h with
  | ax h1 _ => exact RDer.ax h1 (hF _ h1)
  | @res C D x b hC hD _ _ _ ih1 ih2 =>
    have a1 := ih1.card_le; have a2 := ih2.card_le
    rw [card_insert_of_notMem hC] at a1; rw [card_insert_of_notMem hD] at a2
    exact RDer.res x b hC hD ih1 ih2 ((card_union_le _ _).trans (by omega))

lemma Der.cap [Fintype α] {C : Clause α} (h : Der F w C) :
    Der F (min w (Fintype.card (α × Bool))) C := by
  induction h with
  | ax h1 h2 => exact Der.ax h1 (le_min h2 (card_le_univ _))
  | res x b _ _ h ih1 ih2 => exact Der.res x b ih1 ih2 (le_min h (card_le_univ _))
  | weak _ hs h ih => exact Der.weak ih hs (le_min h (card_le_univ _))

/-! ### Restrictions -/

/-- `F|_ρ`: the residual clauses (free literals) of the clauses of `F` not satisfied by `ρ`. -/
def restr (F : Finset (Clause α)) (ρ : α → Option Bool) : Finset (Clause α) :=
  (F.filter (fun C => ∀ l ∈ C, ρ l.1 ≠ some l.2)).image (fun C => C.filter (fun l => ρ l.1 = none))

lemma mem_restr {ρ : α → Option Bool} {C' : Clause α} :
    C' ∈ restr F ρ ↔ ∃ C ∈ F, (∀ l ∈ C, ρ l.1 ≠ some l.2) ∧ C.filter (fun l => ρ l.1 = none) = C' := by
  simp [restr, and_assoc]

lemma restr_none : restr F (fun _ => none) = F := by
  ext C; simp [restr]

lemma restr_card_le {ρ : α → Option Bool} {c : ℕ} (hF : ∀ C ∈ F, C.card ≤ c) :
    ∀ C ∈ restr F ρ, C.card ≤ c := by
  intro C hC
  obtain ⟨D, hD, -, rfl⟩ := mem_restr.1 hC
  exact (card_filter_le _ _).trans (hF D hD)

lemma free_of_mem_restr {ρ : α → Option Bool} {C : Clause α} (hC : C ∈ restr F ρ) {l : α × Bool}
    (hl : l ∈ C) : ρ l.1 = none := by
  obtain ⟨D, -, -, rfl⟩ := mem_restr.1 hC
  exact (mem_filter.1 hl).2

/-- Assigning the value `b` to `x`. -/
def upd (ρ : α → Option Bool) (x : α) (b : Bool) : α → Option Bool := Function.update ρ x (some b)

/-- A partial assignment `ρ'` extends `ρ`. -/
def Ext (ρ ρ' : α → Option Bool) : Prop := ∀ x b, ρ x = some b → ρ' x = some b

lemma Ext.refl (ρ : α → Option Bool) : Ext ρ ρ := fun _ _ h => h

lemma Ext.trans {ρ ρ' ρ'' : α → Option Bool} (h1 : Ext ρ ρ') (h2 : Ext ρ' ρ'') : Ext ρ ρ'' :=
  fun x b h => h2 x b (h1 x b h)

lemma ext_upd {ρ : α → Option Bool} {x : α} (hx : ρ x = none) (b : Bool) : Ext ρ (upd ρ x b) := by
  intro y c hy
  have : y ≠ x := by rintro rfl; rw [hx] at hy; cases hy
  simp [upd, Function.update_of_ne this, hy]

lemma Ext.free {ρ ρ' : α → Option Bool} (h : Ext ρ ρ') {x : α} (hx : ρ' x = none) : ρ x = none := by
  cases e : ρ x with
  | none => rfl
  | some b => rw [h x b e] at hx; cases hx

/-- A clause of `F|_{ρ[x ↦ b]}` comes from a clause `D` of `F|_ρ` with `C' ⊆ D ⊆ C' ∪ {(x, ¬b)}`. -/
lemma restr_upd {ρ : α → Option Bool} {x : α} (hx : ρ x = none) {b : Bool} {C' : Clause α}
    (hC : C' ∈ restr F (upd ρ x b)) :
    ∃ D ∈ restr F ρ, C' ⊆ D ∧ D ⊆ insert (x, !b) C' := by
  obtain ⟨C, hCF, hns, rfl⟩ := mem_restr.1 hC
  have hns' : ∀ l ∈ C, ρ l.1 ≠ some l.2 := by
    intro l hl h; exact hns l hl (ext_upd hx b _ _ h)
  refine ⟨_, mem_restr.2 ⟨C, hCF, hns', rfl⟩, ?_, ?_⟩
  · intro l hl
    simp only [mem_filter] at hl ⊢
    refine ⟨hl.1, ?_⟩
    have := hl.2
    by_cases h : l.1 = x
    · simp [upd, h] at this
    · simpa [upd, Function.update_of_ne h] using this
  · intro l hl
    simp only [mem_filter] at hl
    by_cases h : l.1 = x
    · have hb : l.2 ≠ b := by
        intro e; apply hns l hl.1; simp [upd, h, e]
      have : l = (x, !b) := by
        ext
        · exact h
        · simp only; cases hl2 : l.2 <;> cases b <;> simp_all
      rw [this]; exact mem_insert_self _ _
    · apply mem_insert_of_mem
      simp only [mem_filter]
      exact ⟨hl.1, by simpa [upd, Function.update_of_ne h] using hl.2⟩

/-- Lifting a derivation from `F|_{ρ[x ↦ b]}` to `F|_ρ`, adding the literal `(x, ¬b)`
(the second half of the "two children" step of `lem:width`). -/
lemma Der.lift {ρ : α → Option Bool} {x : α} (hx : ρ x = none) {b : Bool}
    (hF : ∀ D ∈ restr F ρ, D.card ≤ w + 1) {C : Clause α} (h : Der (restr F (upd ρ x b)) w C) :
    Der (restr F ρ) (w + 1) (insert (x, !b) C) := by
  induction h with
  | ax h1 h2 =>
    obtain ⟨D, hD, s1, s2⟩ := restr_upd hx h1
    exact Der.weak (Der.ax hD (hF D hD)) s2 ((card_insert_le _ _).trans (by omega))
  | @res C D y c _ _ h ih1 ih2 =>
    rw [insert_comm] at ih1 ih2
    have := Der.res y c ih1 ih2 (by
      rw [← insert_union_distrib]
      exact (card_insert_le _ _).trans (by omega))
    rwa [← insert_union_distrib] at this
  | weak _ hs h ih =>
    exact Der.weak ih (insert_subset_insert _ hs) ((card_insert_le _ _).trans (by omega))

/-- Resolving with a derived unit clause `(x, b)`: every derivation from `F|_{ρ[x ↦ b]}` of width
`W ≥ 3` gives one from `F|_ρ` (clauses of `F` have at most three literals). -/
lemma Der.unit {ρ : α → Option Bool} {x : α} (hx : ρ x = none) {b : Bool} {W : ℕ} (hW : 3 ≤ W)
    (hF : ∀ C ∈ F, C.card ≤ 3) (hu : Der (restr F ρ) W {(x, b)}) {C : Clause α}
    (h : Der (restr F (upd ρ x b)) W C) : Der (restr F ρ) W C := by
  refine Der.trans (fun C' hC' => ?_) h
  obtain ⟨D, hD, s1, s2⟩ := restr_upd hx hC'
  have hD3 := restr_card_le hF D hD
  by_cases hm : (x, !b) ∈ D
  · have e : D = insert (x, !b) C' :=
      Subset.antisymm s2 (insert_subset hm s1)
    have hc : C'.card ≤ 3 := (card_le_card s1).trans hD3
    have := Der.res (C := C') (D := ∅) x (!b) (e ▸ Der.ax hD (hD3.trans hW))
      (by simpa using hu) (by simpa using hc.trans hW)
    simpa using this
  · have e : D = C' := by
      refine Subset.antisymm (fun l hl => ?_) s1
      rcases mem_insert.1 (s2 hl) with h' | h'
      · exact absurd (h' ▸ hl) hm
      · exact h'
    exact e ▸ Der.ax hD (hD3.trans hW)

/-- The "two children" step of `lem:width`: refutations of the costly child `ρ[x ↦ ¬b]` in width
`W - 1` and of the ordinary child `ρ[x ↦ b]` in width `W ≥ 3` give a refutation of `F|_ρ` of width `W`. -/
lemma Der.branch {ρ : α → Option Bool} {x : α} (hx : ρ x = none) {b : Bool} {W : ℕ} (hW : 3 ≤ W)
    (hF : ∀ C ∈ F, C.card ≤ 3) (h0 : Der (restr F (upd ρ x (!b))) (W - 1) ∅)
    (h1 : Der (restr F (upd ρ x b)) W ∅) : Der (restr F ρ) W ∅ := by
  have hl := Der.lift hx (w := W - 1) (fun D hD => (restr_card_le hF D hD).trans (by omega)) h0
  rw [Nat.sub_add_cancel (by omega : 1 ≤ W)] at hl
  simp only [Bool.not_not, insert_empty] at hl
  exact Der.unit hx hW hF hl h1

/-- `F|_ρ` has no clause with fewer than two literals (the result of unit propagation). -/
def Closed (F : Finset (Clause α)) (ρ : α → Option Bool) : Prop := ∀ C ∈ restr F ρ, 2 ≤ C.card

variable [Fintype α]

/-- Number of free variables. -/
def nfree (ρ : α → Option Bool) : ℕ := (univ.filter (fun x => ρ x = none)).card

lemma nfree_upd_lt {ρ : α → Option Bool} {x : α} (hx : ρ x = none) (b : Bool) :
    nfree (upd ρ x b) < nfree ρ := by
  unfold nfree
  apply card_lt_card
  refine ⟨fun y hy => ?_, fun h => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hy ⊢
    by_cases e : y = x
    · subst e; simp [upd] at hy
    · simpa [upd, Function.update_of_ne e] using hy
  · have := (mem_filter.1 (h (by simp [hx] : x ∈ univ.filter (fun x => ρ x = none)))).2
    simp [upd] at this

lemma nfree_le_of_ext {ρ ρ' : α → Option Bool} (h : Ext ρ ρ') : nfree ρ' ≤ nfree ρ := by
  unfold nfree
  exact card_le_card (fun y hy => by
    simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact h.free hy)

/-- Unit propagation (`sec:residual`, part (a), (b) of the proof of `lem:width`): either `F|_ρ` has
a refutation of width `3`, or there is an extension `ρ'` of `ρ` such that `F|_{ρ'}` has no clause
of width `≤ 1` and every refutation of `F|_{ρ'}` of width `W ≥ 3` gives one of `F|_ρ`. -/
theorem up_exists (hF : ∀ C ∈ F, C.card ≤ 3) (ρ : α → Option Bool) :
    Der (restr F ρ) 3 ∅ ∨ ∃ ρ', Ext ρ ρ' ∧ Closed F ρ' ∧
      ∀ W, 3 ≤ W → Der (restr F ρ') W ∅ → Der (restr F ρ) W ∅ := by
  induction' hn : nfree ρ using Nat.strong_induction_on with n ih generalizing ρ
  by_cases h : ∃ C ∈ restr F ρ, C.card ≤ 1
  · obtain ⟨C, hC, hc⟩ := h
    rcases Nat.lt_or_ge C.card 1 with h0 | h1
    · left
      have : C = ∅ := card_eq_zero.1 (by omega)
      subst this
      exact Der.ax hC (by simp)
    · obtain ⟨l, rfl⟩ := card_eq_one.1 (le_antisymm hc h1)
      have hx : ρ l.1 = none := free_of_mem_restr hC (mem_singleton_self l)
      have hu : Der (restr F ρ) 3 {(l.1, l.2)} := Der.ax (by simpa using hC) (by simp)
      rcases ih _ (hn ▸ nfree_upd_lt hx l.2) (upd ρ l.1 l.2) rfl with h' | ⟨ρ', he, hcl, hl⟩
      · exact Or.inl (Der.unit hx le_rfl hF hu h')
      · refine Or.inr ⟨ρ', (ext_upd hx l.2).trans he, hcl, fun W hW hd => ?_⟩
        exact Der.unit hx hW hF (hu.mono hW) (hl W hW hd)
  · push Not at h
    exact Or.inr ⟨ρ, Ext.refl ρ, fun C hC => h C hC, fun _ _ hd => hd⟩

/-- Completeness of resolution: an unsatisfiable CNF has a refutation (here of every restriction,
in the trivial width `|α × Bool|`). -/
theorem complete (hF : ∀ v, ¬ CSat F v) (ρ : α → Option Bool) :
    Der (restr F ρ) (Fintype.card (α × Bool)) ∅ := by
  induction' hn : nfree ρ using Nat.strong_induction_on with n ih generalizing ρ
  by_cases hfree : ∃ x, ρ x = none
  · obtain ⟨x, hx⟩ := hfree
    have hb : ∀ b, Der (restr F ρ) (Fintype.card (α × Bool) + 1) {(x, !b)} := by
      intro b
      have := ih _ (hn ▸ nfree_upd_lt hx b) (upd ρ x b) rfl
      have := Der.lift hx (fun D _ => (card_le_univ D).trans (Nat.le_succ _)) this
      simpa using this
    have := Der.res (C := ∅) (D := ∅) x true (by simpa using hb false) (by simpa using hb true)
      (by simp)
    simpa using this.cap
  · push Not at hfree
    let v : α → Bool := fun x => (ρ x).getD false
    have hv : ∀ x, ρ x = some (v x) := by
      intro x; cases e : ρ x with
      | none => exact absurd e (hfree x)
      | some b => simp [v, e]
    have := hF v
    simp only [CSat, not_forall, not_exists, not_and] at this
    obtain ⟨C, hC, hCv⟩ := this
    have hmem : (∅ : Clause α) ∈ restr F ρ := by
      refine mem_restr.2 ⟨C, hC, fun l hl e => hCv l hl ?_, ?_⟩
      · rw [hv] at e; exact Option.some_injective _ e
      · ext l; simp [hfree]
    exact Der.ax hmem (by simp)

/-- An unsatisfiable CNF all of whose residual clauses under `ρ` have at most two literals has a
refutation of `F|_ρ` of width `2` (resolvents of such clauses have at most two literals). -/
theorem complete_two (hF : ∀ v, ¬ CSat F v) (ρ : α → Option Bool)
    (h2 : ∀ C ∈ restr F ρ, C.card ≤ 2) : Der (restr F ρ) 2 ∅ := by
  obtain ⟨C', hC', r⟩ := (complete hF ρ).toRDer
  rw [subset_empty] at hC'; subst hC'
  exact (r.two h2).toDer

end Res

end CompleteInstances

#print axioms CompleteInstances.up_exists
#print axioms CompleteInstances.complete_two
#print axioms CompleteInstances.Der.branch
