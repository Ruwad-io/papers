import XorUnionCircuits.C

set_option linter.style.longLine false

open Finset

namespace XorUnionCircuits

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]

/-- A node of a `(∪,⊕)`-circuit (`def:circuit`). -/
inductive Gate (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] : Type _
  | leaf (L : Finset V) (hL : ∃ A : AffineSubspace (ZMod 2) V, (A : Set V) = L)
  | union (i j : ℕ)
  | sum (i j : ℕ)

/-- Semantics of a gate list (nodes are natural numbers, inputs have smaller indices). -/
def sem (gate : ℕ → Gate V) (k : ℕ) : Finset V :=
  match gate k with
    | .leaf L _ => L
    | .union i j => (if _hi : i < k then sem gate i else ∅) ∪ (if _hj : j < k then sem gate j else ∅)
    | .sum i j => image₂ (· + ·) (if _hi : i < k then sem gate i else ∅)
        (if _hj : j < k then sem gate j else ∅)
termination_by k

theorem sem_leaf {gate : ℕ → Gate V} {k : ℕ} {L hL} (h : gate k = .leaf L hL) : sem gate k = L := by
  rw [sem]; simp only [h]

theorem sem_union {gate : ℕ → Gate V} {k i j : ℕ} (h : gate k = .union i j) (hi : i < k) (hj : j < k) :
    sem gate k = sem gate i ∪ sem gate j := by
  rw [sem]; simp only [h]; simp [hi, hj]

theorem sem_sum {gate : ℕ → Gate V} {k i j : ℕ} (h : gate k = .sum i j) (hi : i < k) (hj : j < k) :
    sem gate k = image₂ (· + ·) (sem gate i) (sem gate j) := by
  rw [sem]; simp only [h]; simp [hi, hj]


/-- A `(∪,⊕)`-circuit over `V` (`def:circuit`). Its nodes are `0, …, size - 1`; node `k` is a leaf labelled
by a finite set that is an affine subspace (`∅` and single words allowed), or a `∪`- or `⊕`-node whose two
inputs `i, j` (possibly equal) are nodes with smaller indices (a topological numbering of the DAG; nodes may
be reused any number of times). `out` is the output node. The size is the number of nodes, leaves
included. (`gate k` for `k ≥ size` is irrelevant.) -/
structure Circuit (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] where
  size : ℕ
  gate : ℕ → Gate V
  out : ℕ
  out_lt : out < size
  acyc : ∀ k < size, ∀ i j, (gate k = .union i j ∨ gate k = .sum i j) → i < k ∧ j < k

namespace Circuit

/-- The set `S_k` produced by node `k`. -/
def S (C : Circuit V) (k : ℕ) : Finset V := sem C.gate k

/-- The set produced by the circuit (by its output node). -/
def produces (C : Circuit V) : Finset V := C.S C.out

theorem S_union (C : Circuit V) {k i j : ℕ} (hk : k < C.size) (h : C.gate k = .union i j) :
    C.S k = C.S i ∪ C.S j := by
  obtain ⟨hi, hj⟩ := C.acyc k hk i j (Or.inl h)
  exact sem_union h hi hj

theorem S_sum (C : Circuit V) {k i j : ℕ} (hk : k < C.size) (h : C.gate k = .sum i j) :
    C.S k = image₂ (· + ·) (C.S i) (C.S j) := by
  obtain ⟨hi, hj⟩ := C.acyc k hk i j (Or.inr h)
  exact sem_sum h hi hj

theorem S_leaf (C : Circuit V) {k : ℕ} {L hL} (h : C.gate k = .leaf L hL) : C.S k = L := sem_leaf h

/-- Contexts (`def:context`), as an inductive predicate: `InCtx C f c` says that `c` is the word
contributed by the rest of a derivation of the output around one occurrence of `f`, i.e. `c ∈ C_f`.
It is generated top-down from the output (`0 ∈ C_out`): through a `∪`-node into a nonempty input, and
through a `⊕`-node into a nonempty input, adding a word of the other input. -/
inductive InCtx (C : Circuit V) : ℕ → V → Prop
  | out : InCtx C C.out 0
  | unionL {k i j : ℕ} {c : V} : k < C.size → C.gate k = .union i j → InCtx C k c →
      (C.S i).Nonempty → InCtx C i c
  | unionR {k i j : ℕ} {c : V} : k < C.size → C.gate k = .union i j → InCtx C k c →
      (C.S j).Nonempty → InCtx C j c
  | sumL {k i j : ℕ} {c y : V} : k < C.size → C.gate k = .sum i j → InCtx C k c → y ∈ C.S j →
      (C.S i).Nonempty → InCtx C i (c + y)
  | sumR {k i j : ℕ} {c y : V} : k < C.size → C.gate k = .sum i j → InCtx C k c → y ∈ C.S i →
      (C.S j).Nonempty → InCtx C j (c + y)

theorem InCtx.lt {C : Circuit V} {f : ℕ} {c : V} (h : C.InCtx f c) : f < C.size := by
  induction h with
  | out => exact C.out_lt
  | unionL hk hg _ _ _ => exact lt_trans (C.acyc _ hk _ _ (Or.inl hg)).1 hk
  | unionR hk hg _ _ _ => exact lt_trans (C.acyc _ hk _ _ (Or.inl hg)).2 hk
  | sumL hk hg _ _ _ _ => exact lt_trans (C.acyc _ hk _ _ (Or.inr hg)).1 hk
  | sumR hk hg _ _ _ _ => exact lt_trans (C.acyc _ hk _ _ (Or.inr hg)).2 hk

/-- `lem:context`(a): `S_f ⊕ C_f ⊆ S_out`. -/
theorem InCtx.sound {C : Circuit V} {f : ℕ} {c : V} (h : C.InCtx f c) :
    ∀ x ∈ C.S f, x + c ∈ C.produces := by
  induction h with
  | out => intro x hx; simpa [produces] using hx
  | unionL hk hg _ _ ih =>
      intro x hx; exact ih x (by rw [C.S_union hk hg]; exact mem_union_left _ hx)
  | unionR hk hg _ _ ih =>
      intro x hx; exact ih x (by rw [C.S_union hk hg]; exact mem_union_right _ hx)
  | @sumL k i j c y hk hg _ hy _ ih =>
      intro x hx
      have := ih (x + y) (by rw [C.S_sum hk hg]; exact mem_image₂_of_mem hx hy)
      rwa [show x + (c + y) = x + y + c by abel]
  | @sumR k i j c y hk hg _ hy _ ih =>
      intro x hx
      have := ih (y + x) (by rw [C.S_sum hk hg]; exact mem_image₂_of_mem hy hx)
      rwa [show x + (c + y) = y + x + c by abel]

/-- A context word through a parent: if `f ≠ out` has a context word, `f` is an input of a node `k`
which itself has a context word. -/
theorem InCtx.parent {C : Circuit V} {f : ℕ} {c : V} (h : C.InCtx f c) (hf : f ≠ C.out) :
    ∃ k c', k < C.size ∧ C.InCtx k c' ∧
      ((∃ j, C.gate k = .union f j ∨ C.gate k = .union j f) ∨
        (∃ j, ∃ y ∈ C.S j, C.gate k = .sum f j ∨ C.gate k = .sum j f)) := by
  cases h with
  | out => exact absurd rfl hf
  | unionL hk hg hc _ => exact ⟨_, _, hk, hc, Or.inl ⟨_, Or.inl hg⟩⟩
  | unionR hk hg hc _ => exact ⟨_, _, hk, hc, Or.inl ⟨_, Or.inr hg⟩⟩
  | sumL hk hg hc hy _ => exact ⟨_, _, hk, hc, Or.inr ⟨_, _, hy, Or.inl hg⟩⟩
  | sumR hk hg hc hy _ => exact ⟨_, _, hk, hc, Or.inr ⟨_, _, hy, Or.inr hg⟩⟩


/-! ### Live nodes on a Sidon output (`lem:sidon-live`) -/

omit [DecidableEq V] in
theorem eq_of_add_eq_zero' {u v : V} (h : u + v = 0) : u = v := by
  calc u = u + (v + v) := by rw [zmod2_add_self, add_zero]
    _ = (u + v) + v := by abel
    _ = v := by rw [h, zero_add]

variable {C : Circuit V} (hT : IsSidon (C.produces : Set V))
include hT

/-- `lem:sidon-live`(a), first half: a node producing at least three words has a single context word. -/
theorem ctx_unique_big {g : ℕ} {c c' : V} (hc : C.InCtx g c) (hc' : C.InCtx g c')
    (h3 : 3 ≤ (C.S g).card) : c = c' := by
  by_contra hne
  obtain ⟨a₁, h₁, a₂, h₂, a₃, h₃, h12, h13, h23⟩ := two_lt_card.1 (by omega : 2 < (C.S g).card)
  have hXY : ∀ a ∈ C.S g, ∀ b ∈ ({c, c'} : Finset V), a + b + 0 ∈ (C.produces : Set V) := by
    intro a ha b hb
    simp only [mem_insert, mem_singleton] at hb
    rw [add_zero]
    rcases hb with rfl | rfl
    · exact hc.sound a ha
    · exact hc'.sound a ha
  have e1 := sidon_rigid_key zmod2_add_self hT hXY h₁ h₂ (by simp) (by simp) h12 hne
  have e2 := sidon_rigid_key zmod2_add_self hT hXY h₁ h₃ (by simp) (by simp) h13 hne
  exact h23 (add_left_cancel (e1.trans e2.symm))

/-- `lem:sidon-live`(a), second half: a node producing two words has `|I_g| = 2`: all its context words
give the same translate. -/
theorem ctx_pair {g : ℕ} {c c' : V} (hc : C.InCtx g c) (hc' : C.InCtx g c')
    (h2 : (C.S g).card = 2) : (C.S g).image (· + c) = (C.S g).image (· + c') := by
  by_cases hcc : c = c'
  · rw [hcc]
  obtain ⟨a, a', haa, hS⟩ := card_eq_two.1 h2
  have hXY : ∀ x ∈ C.S g, ∀ b ∈ ({c, c'} : Finset V), x + b + 0 ∈ (C.produces : Set V) := by
    intro x hx b hb
    simp only [mem_insert, mem_singleton] at hb
    rw [add_zero]
    rcases hb with rfl | rfl
    · exact hc.sound x hx
    · exact hc'.sound x hx
  have e := sidon_rigid_key zmod2_add_self hT hXY (by rw [hS]; simp) (by rw [hS]; simp)
    (by simp) (by simp) haa hcc
  have f1 : a + c = a' + c' := eq_of_add_eq_zero' (by
    rw [show a + c + (a' + c') = (a + a') + (c + c') by abel, e, zmod2_add_self])
  have f2 : a' + c = a + c' := eq_of_add_eq_zero' (by
    rw [show a' + c + (a + c') = (a + a') + (c + c') by abel, e, zmod2_add_self])
  rw [hS, image_insert, image_insert, image_singleton, image_singleton, f1, f2, pair_comm]

/-- `lem:sidon-live`(b): a live leaf produces at most two words. -/
theorem leaf_card_le {g : ℕ} {c : V} (hc : C.InCtx g c) {L hL} (hg : C.gate g = .leaf L hL) :
    (C.S g).card ≤ 2 := by
  obtain ⟨A, hA⟩ := hL
  rw [C.S_leaf hg]
  have hS : ∀ s ∈ A, s + c ∈ (C.produces : Set V) := fun s hs =>
    hc.sound s (by rw [C.S_leaf hg, ← Finset.mem_coe, ← hA]; exact hs)
  have h := sidon_affine hT A c hS
  rw [hA, Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

/-- Big `⊕`-nodes (proof of `thm:sidon`(a)): one input is a singleton, the other produces at least three
words. -/
theorem big_sum {g i j : ℕ} {c : V} (hg : g < C.size) (hc : C.InCtx g c) (hgs : C.gate g = .sum i j)
    (h3 : 3 ≤ (C.S g).card) :
    ((C.S i).card = 1 ∧ 3 ≤ (C.S j).card) ∨ ((C.S j).card = 1 ∧ 3 ≤ (C.S i).card) := by
  have hS := C.S_sum hg hgs
  have hne : (C.S g).Nonempty := card_pos.1 (by omega)
  rw [hS] at hne h3
  have hi : (C.S i).Nonempty := (image₂_nonempty_iff.1 hne).1
  have hj : (C.S j).Nonempty := (image₂_nonempty_iff.1 hne).2
  have hXY : ∀ a ∈ C.S i, ∀ b ∈ C.S j, a + b + c ∈ (C.produces : Set V) := fun a ha b hb =>
    hc.sound _ (by rw [hS]; exact mem_image₂_of_mem ha hb)
  have hle := card_image₂_le (· + ·) (C.S i) (C.S j)
  rcases sidon_rigid zmod2_add_self hT hi hj hXY with h1 | h1 | ⟨a, b, z, -, hX, hY⟩
  · left; refine ⟨h1, ?_⟩; rw [h1] at hle; omega
  · right; refine ⟨h1, ?_⟩; rw [h1] at hle; omega
  · exfalso
    have hsub : image₂ (· + ·) (C.S i) (C.S j) ⊆ {a + b, a + b + z} := by
      intro x hx
      rw [hX, hY] at hx
      simp only [mem_image₂, mem_insert, mem_singleton] at hx ⊢
      obtain ⟨u, hu, v, hv, rfl⟩ := hx
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · left; rfl
      · right; abel
      · right; abel
      · left
        rw [show a + z + (b + z) = a + b + (z + z) by abel, zmod2_add_self, add_zero]
    have := card_le_card hsub
    have := card_insert_le (a + b) ({a + b + z} : Finset V)
    simp at this
    omega


omit hT

/-! ### The counting argument of the proof of `thm:sidon`(a) -/

set_option linter.unusedSectionVars false

section count
open Classical

variable (C)

/-- A live node: it has an occurrence in a derivation of the output. -/
def live (g : ℕ) : Prop := g < C.size ∧ (C.S g).Nonempty ∧ ∃ c, C.InCtx g c
/-- Big node: live, producing at least three words. -/
def big (g : ℕ) : Prop := C.live g ∧ 3 ≤ (C.S g).card
/-- Pair node: live, producing exactly two words. -/
def pairN (g : ℕ) : Prop := C.live g ∧ (C.S g).card = 2
/-- A chosen context word. -/
noncomputable def ctxB (g : ℕ) : V := if h : ∃ c, C.InCtx g c then h.choose else 0
/-- Input number `b` of node `k`. -/
def inp (k : ℕ) (b : Fin 2) : ℕ := match C.gate k with
  | .leaf _ _ => 0
  | .union i j => if b = 0 then i else j
  | .sum i j => if b = 0 then i else j
def isU (k : ℕ) : Prop := ∃ i j, C.gate k = .union i j
def isX (k : ℕ) : Prop := ∃ i j, C.gate k = .sum i j
/-- The big nodes (they are exactly the set `H` of the article: every big node is reached from the output
through big nodes). -/
noncomputable def H : Finset ℕ := (range C.size).filter C.big
noncomputable def Hu : Finset ℕ := C.H.filter C.isU
noncomputable def Hx : Finset ℕ := C.H.filter C.isX
/-- The main input of a big `⊕`-node. -/
noncomputable def main (k : ℕ) : Fin 2 := if 3 ≤ (C.S (C.inp k 0)).card then 0 else 1
/-- Wires: both input wires of each big `∪`-node, the main wire of each big `⊕`-node. -/
noncomputable def Wu : Finset (ℕ × Fin 2) := C.Hu ×ˢ univ
noncomputable def Wx : Finset (ℕ × Fin 2) := C.Hx.image (fun h => (h, C.main h))
noncomputable def W : Finset (ℕ × Fin 2) := C.Wu ∪ C.Wx
/-- The origin of a wire. -/
def org (w : ℕ × Fin 2) : ℕ := C.inp w.1 w.2
noncomputable def Wb : Finset (ℕ × Fin 2) := C.W.filter (fun w => C.big (C.org w))
noncomputable def Wp : Finset (ℕ × Fin 2) := C.Wu.filter (fun w => C.pairN (C.org w))
noncomputable def Ws : Finset (ℕ × Fin 2) := C.Wu.filter (fun w => (C.S (C.org w)).card = 1)
/-- The pair nodes feeding big `∪`-nodes. -/
noncomputable def P : Finset ℕ := C.Wp.image C.org
/-- The covering set `U`. -/
noncomputable def U : Finset V :=
  C.P.biUnion (fun p => (C.S p).image (· + C.ctxB p)) ∪
    C.Ws.biUnion (fun w => (C.S (C.org w)).image (· + C.ctxB w.1))

variable {C}

theorem ctxB_spec {g : ℕ} {c : V} (h : C.InCtx g c) : C.InCtx g (C.ctxB g) := by
  have hex : ∃ c, C.InCtx g c := ⟨c, h⟩
  simpa [ctxB, hex] using hex.choose_spec

theorem inp_union {k i j : ℕ} (h : C.gate k = .union i j) : C.inp k 0 = i ∧ C.inp k 1 = j := by
  simp [inp, h]

theorem inp_sum {k i j : ℕ} (h : C.gate k = .sum i j) : C.inp k 0 = i ∧ C.inp k 1 = j := by
  simp [inp, h]

theorem inp_lt {k : ℕ} (hk : k < C.size) (h : C.isU k ∨ C.isX k) (b : Fin 2) : C.inp k b < k := by
  rcases h with ⟨i, j, h⟩ | ⟨i, j, h⟩
  · have := C.acyc k hk i j (Or.inl h)
    fin_cases b <;> simp [inp, h, this.1, this.2]
  · have := C.acyc k hk i j (Or.inr h)
    fin_cases b <;> simp [inp, h, this.1, this.2]

theorem mem_H {h : ℕ} : h ∈ C.H ↔ C.big h := by
  simp only [H, mem_filter, mem_range, and_iff_right_iff_imp]
  exact fun hb => hb.1.1

theorem mem_Wu {w : ℕ × Fin 2} : w ∈ C.Wu ↔ w.1 ∈ C.H ∧ C.isU w.1 := by
  simp [Wu, Hu, mem_filter]

theorem org_lt_of_Wu {w : ℕ × Fin 2} (hw : w ∈ C.Wu) : C.org w < C.size := by
  rw [mem_Wu, mem_H] at hw
  exact lt_trans (inp_lt hw.1.1.1 (Or.inl hw.2) w.2) hw.1.1.1

include hT

theorem big_ctx {g : ℕ} {c : V} (hb : 3 ≤ (C.S g).card) (hc : C.InCtx g c) : c = C.ctxB g :=
  ctx_unique_big hT hc (ctxB_spec hc) hb

theorem not_leaf_of_big {g : ℕ} (hg : C.big g) : C.isU g ∨ C.isX g := by
  obtain ⟨⟨-, -, c, hc⟩, h3⟩ := hg
  rcases hgate : C.gate g with ⟨L, hL⟩ | ⟨i, j⟩ | ⟨i, j⟩
  · have := leaf_card_le hT hc hgate; omega
  · exact Or.inl ⟨i, j, hgate⟩
  · exact Or.inr ⟨i, j, hgate⟩

theorem union_step {h : ℕ} (ih : ∀ m < h, m ∈ C.H → (C.S m).image (· + C.ctxB m) ⊆ C.U)
    (hH : h ∈ C.H) (hU : C.isU h) (b : Fin 2) (hco : C.InCtx (C.inp h b) (C.ctxB h)) {x : V}
    (hx : x ∈ C.S (C.inp h b)) : x + C.ctxB h ∈ C.U := by
  have hw : (h, b) ∈ C.Wu := mem_Wu.2 ⟨hH, hU⟩
  have hlt : C.inp h b < h := inp_lt (mem_H.1 hH).1.1 (Or.inl hU) b
  have hsz : C.inp h b < C.size := lt_trans hlt (mem_H.1 hH).1.1
  have hpos : 0 < (C.S (C.inp h b)).card := card_pos.2 ⟨x, hx⟩
  have hlive : C.live (C.inp h b) := ⟨hsz, ⟨x, hx⟩, _, hco⟩
  rcases (by omega : (C.S (C.inp h b)).card = 1 ∨ (C.S (C.inp h b)).card = 2 ∨
      3 ≤ (C.S (C.inp h b)).card) with h1 | h2 | h3
  · apply mem_union_right
    exact mem_biUnion.2 ⟨(h, b), mem_filter.2 ⟨hw, h1⟩, mem_image_of_mem _ hx⟩
  · apply mem_union_left
    have hwp : (h, b) ∈ C.Wp := mem_filter.2 ⟨hw, hlive, h2⟩
    refine mem_biUnion.2 ⟨C.inp h b, mem_image.2 ⟨(h, b), hwp, rfl⟩, ?_⟩
    rw [← ctx_pair hT hco (ctxB_spec hco) h2]
    exact mem_image_of_mem _ hx
  · have hm : C.inp h b ∈ C.H := mem_H.2 ⟨hlive, h3⟩
    have := ih _ hlt hm (mem_image_of_mem (· + C.ctxB (C.inp h b)) hx)
    rwa [← big_ctx hT h3 hco] at this

/-- Every big node `h` has `I_h ⊆ U` (first inequality of `(eq:sidon-count)`, by induction). -/
theorem big_sub_U : ∀ h, h ∈ C.H → (C.S h).image (· + C.ctxB h) ⊆ C.U := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
  intro hH
  have hb := mem_H.1 hH
  obtain ⟨⟨hsz, hne, c, hc⟩, h3⟩ := id hb
  have hcB := ctxB_spec hc
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  rcases not_leaf_of_big hT hb with ⟨i, j, hg⟩ | ⟨i, j, hg⟩
  · rw [C.S_union hsz hg] at hx
    obtain ⟨e0, e1⟩ := inp_union hg
    rcases mem_union.1 hx with hx | hx
    · exact union_step hT ih hH ⟨i, j, hg⟩ 0 (by rw [e0]; exact .unionL hsz hg hcB ⟨x, hx⟩)
        (by rw [e0]; exact hx)
    · exact union_step hT ih hH ⟨i, j, hg⟩ 1 (by rw [e1]; exact .unionR hsz hg hcB ⟨x, hx⟩)
        (by rw [e1]; exact hx)
  · have hS := C.S_sum hsz hg
    have hij := C.acyc h hsz i j (Or.inr hg)
    rw [hS] at hx
    obtain ⟨a, ha, b', hb', rfl⟩ := mem_image₂.1 hx
    rcases big_sum hT hsz hcB hg h3 with ⟨h1, h3'⟩ | ⟨h1, h3'⟩
    · have hcj : C.InCtx j (C.ctxB h + a) := .sumR hsz hg hcB ha ⟨b', hb'⟩
      have hj : j ∈ C.H := mem_H.2 ⟨⟨lt_trans hij.2 hsz, ⟨b', hb'⟩, _, hcj⟩, h3'⟩
      have := ih j hij.2 hj (mem_image_of_mem (· + C.ctxB j) hb')
      rw [← big_ctx hT h3' hcj] at this
      rwa [show a + b' + C.ctxB h = b' + (C.ctxB h + a) by abel]
    · have hci : C.InCtx i (C.ctxB h + b') := .sumL hsz hg hcB hb' ⟨a, ha⟩
      have hi : i ∈ C.H := mem_H.2 ⟨⟨lt_trans hij.1 hsz, ⟨a, ha⟩, _, hci⟩, h3'⟩
      have := ih i hij.1 hi (mem_image_of_mem (· + C.ctxB i) ha)
      rw [← big_ctx hT h3' hci] at this
      rwa [show a + b' + C.ctxB h = a + (C.ctxB h + b') by abel]


/-- Every big node other than the output is the origin of a wire into a big node. -/
theorem H_sub : C.H ⊆ insert C.out (C.Wb.image C.org) := by
  intro h hH
  rw [mem_insert]
  by_cases ho : h = C.out
  · exact Or.inl ho
  right
  obtain ⟨⟨hsz, hne, c, hc⟩, h3⟩ := mem_H.1 hH
  obtain ⟨k, c', hk, hck, hpar⟩ := hc.parent ho
  rcases hpar with ⟨j, hg | hg⟩ | ⟨j, y, hy, hg | hg⟩
  · have hsub : C.S h ⊆ C.S k := by rw [C.S_union hk hg]; exact subset_union_left
    have hkb : C.big k := ⟨⟨hk, hne.mono hsub, _, hck⟩, h3.trans (card_le_card hsub)⟩
    have hw : (k, 0) ∈ C.Wu := mem_Wu.2 ⟨mem_H.2 hkb, ⟨_, _, hg⟩⟩
    have e : C.org (k, 0) = h := (inp_union hg).1
    refine mem_image.2 ⟨(k, 0), mem_filter.2 ⟨mem_union_left _ hw, ?_⟩, e⟩
    rw [e]; exact mem_H.1 hH
  · have hsub : C.S h ⊆ C.S k := by rw [C.S_union hk hg]; exact subset_union_right
    have hkb : C.big k := ⟨⟨hk, hne.mono hsub, _, hck⟩, h3.trans (card_le_card hsub)⟩
    have hw : (k, 1) ∈ C.Wu := mem_Wu.2 ⟨mem_H.2 hkb, ⟨_, _, hg⟩⟩
    have e : C.org (k, 1) = h := (inp_union hg).2
    refine mem_image.2 ⟨(k, 1), mem_filter.2 ⟨mem_union_left _ hw, ?_⟩, e⟩
    rw [e]; exact mem_H.1 hH
  · have hsub : (C.S h).image (· + y) ⊆ C.S k := by
      rw [C.S_sum hk hg]; intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact mem_image₂_of_mem hx hy
    have hcard : ((C.S h).image (· + y)).card = (C.S h).card :=
      card_image_of_injective _ (add_left_injective y)
    have hkb : C.big k := ⟨⟨hk, (hne.image _).mono hsub, _, hck⟩,
      h3.trans (hcard ▸ card_le_card hsub)⟩
    have e : C.org (k, 0) = h := (inp_sum hg).1
    have hm : C.main k = 0 := by
      unfold main; simp [(inp_sum hg).1, h3]
    have hw : (k, 0) ∈ C.Wx := mem_image.2 ⟨k, mem_filter.2 ⟨mem_H.2 hkb, ⟨_, _, hg⟩⟩, by rw [hm]⟩
    refine mem_image.2 ⟨(k, 0), mem_filter.2 ⟨mem_union_right _ hw, ?_⟩, e⟩
    rw [e]; exact mem_H.1 hH
  · have hsub : (C.S h).image (y + ·) ⊆ C.S k := by
      rw [C.S_sum hk hg]; intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact mem_image₂_of_mem hy hx
    have hcard : ((C.S h).image (y + ·)).card = (C.S h).card :=
      card_image_of_injective _ (add_right_injective y)
    have hk3 : 3 ≤ (C.S k).card := h3.trans (hcard ▸ card_le_card hsub)
    have hkb : C.big k := ⟨⟨hk, (hne.image _).mono hsub, _, hck⟩, hk3⟩
    have e : C.org (k, 1) = h := (inp_sum hg).2
    have hj1 : (C.S j).card = 1 := by
      rcases big_sum hT hk hck hg hk3 with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · omega
    have hm : C.main k = 1 := by
      unfold main; simp [(inp_sum hg).1, hj1]
    have hw : (k, 1) ∈ C.Wx := mem_image.2 ⟨k, mem_filter.2 ⟨mem_H.2 hkb, ⟨_, _, hg⟩⟩, by rw [hm]⟩
    refine mem_image.2 ⟨(k, 1), mem_filter.2 ⟨mem_union_right _ hw, ?_⟩, e⟩
    rw [e]; exact mem_H.1 hH

omit hT in
theorem card_W : C.W.card = 2 * C.Hu.card + C.Hx.card := by
  have hdisj : Disjoint C.Wu C.Wx := by
    rw [disjoint_left]
    intro w hw hw'
    obtain ⟨-, i, j, hu⟩ := mem_Wu.1 hw
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hw'
    obtain ⟨-, i', j', hx⟩ := mem_filter.1 hh
    rw [hu] at hx; cases hx
  rw [W, card_union_of_disjoint hdisj, Wu, card_product, Wx,
    card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
  simp; ring

theorem card_H : C.H.card = C.Hu.card + C.Hx.card := by
  have : C.Hx = C.H.filter (fun h => ¬ C.isU h) := by
    ext h
    simp only [Hx, mem_filter]
    constructor
    · rintro ⟨hH, i, j, hg⟩
      refine ⟨hH, ?_⟩
      rintro ⟨i', j', hg'⟩; rw [hg] at hg'; cases hg'
    · rintro ⟨hH, hn⟩
      refine ⟨hH, ?_⟩
      rcases not_leaf_of_big hT (mem_H.1 hH) with h' | h'
      · exact absurd h' hn
      · exact h'
  rw [this, Hu]
  exact (card_filter_add_card_filter_not _).symm

omit hT in
theorem card_wires : C.Wb.card + C.Wp.card + C.Ws.card ≤ C.W.card := by
  have d1 : Disjoint C.Wb C.Wp := by
    rw [disjoint_left]; intro w h1 h2
    have := (mem_filter.1 h1).2.2; have := (mem_filter.1 h2).2.2; omega
  have d2 : Disjoint (C.Wb ∪ C.Wp) C.Ws := by
    rw [disjoint_left]; intro w h1 h2
    have := (mem_filter.1 h2).2
    rcases mem_union.1 h1 with h1 | h1
    · have := (mem_filter.1 h1).2.2; omega
    · have := (mem_filter.1 h1).2.2; omega
  have hsub : C.Wb ∪ C.Wp ∪ C.Ws ⊆ C.W := by
    intro w hw
    rcases mem_union.1 hw with hw | hw
    · rcases mem_union.1 hw with hw | hw
      · exact (mem_filter.1 hw).1
      · exact mem_union_left _ (mem_filter.1 hw).1
    · exact mem_union_left _ (mem_filter.1 hw).1
  have := card_le_card hsub
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1] at this
  exact this

omit hT in
theorem card_nodes : C.H.card + C.P.card + (if C.Ws.Nonempty then 1 else 0) ≤ C.size := by
  have hH : C.H ⊆ range C.size := filter_subset _ _
  have hP : C.P ⊆ range C.size := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hp
    exact mem_range.2 (org_lt_of_Wu (mem_filter.1 hw).1)
  have dHP : Disjoint C.H C.P := by
    rw [disjoint_left]; intro p h1 h2
    obtain ⟨w, hw, rfl⟩ := mem_image.1 h2
    have := (mem_filter.1 hw).2.2; have := (mem_H.1 h1).2; omega
  have hHP := card_le_card (union_subset hH hP)
  rw [card_union_of_disjoint dHP, card_range] at hHP
  split_ifs with hW
  · obtain ⟨w, hw⟩ := hW
    have h1 := (mem_filter.1 hw).2
    have hnot : C.org w ∉ C.H ∪ C.P := by
      rw [mem_union]; rintro (h | h)
      · have := (mem_H.1 h).2; omega
      · obtain ⟨w', hw', e⟩ := mem_image.1 h
        have := (mem_filter.1 hw').2.2; rw [e] at this; omega
    have := card_le_card (insert_subset (mem_range.2 (org_lt_of_Wu (mem_filter.1 hw).1))
      (union_subset hH hP))
    rw [card_insert_of_notMem hnot, card_union_of_disjoint dHP, card_range] at this
    omega
  · omega

omit hT in
theorem card_U : C.U.card ≤ 2 * C.P.card + C.Ws.card := by
  refine (card_union_le _ _).trans (add_le_add ?_ ?_)
  · refine card_biUnion_le.trans ?_
    rw [mul_comm]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hp
    exact card_image_le.trans (mem_filter.1 hw).2.2.le
  · refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul _ _ 1 fun w hw => ?_).trans (by simp)
    exact card_image_le.trans (mem_filter.1 hw).2.le

omit hT in
theorem card_P : C.P.card ≤ C.Wp.card := card_image_le

end count

/-- **`thm:sidon`(a), lower bound, for circuits with sharing.** A `(∪,⊕)`-circuit whose output is a Sidon
set `T` has at least `2⌈|T|/2⌉ - 1` nodes. -/
theorem sidon_lower (C : Circuit V) (hT : IsSidon (C.produces : Set V)) :
    2 * ((C.produces.card + 1) / 2) - 1 ≤ C.size := by
  classical
  have hs := C.out_lt
  by_cases h3 : 3 ≤ C.produces.card
  swap
  · omega
  have hout : C.out ∈ C.H := mem_H.2 ⟨⟨C.out_lt, card_pos.1 (show 0 < C.produces.card by omega), _, .out⟩, h3⟩
  have h0 : C.ctxB C.out = 0 := (big_ctx hT h3 .out).symm
  have hTU : C.produces ⊆ C.U := by
    have := big_sub_U hT C.out hout
    rw [h0] at this
    simpa [produces] using this
  have e1 := card_le_card hTU
  have e2 := card_U (C := C)
  have e3 := card_le_card (H_sub hT (C := C))
  have e3' := card_insert_le C.out (C.Wb.image C.org)
  have e3'' := card_image_le (s := C.Wb) (f := C.org)
  have e4 := card_wires (C := C)
  have e5 := card_W (C := C)
  have e6 := card_H hT (C := C)
  have e7 := card_P (C := C)
  have e8 := card_nodes (C := C)
  by_cases hW : C.Ws.Nonempty
  · simp only [hW, ite_true] at e8; omega
  · simp only [hW, ite_false] at e8
    rw [not_nonempty_iff_eq_empty] at hW
    rw [hW, card_empty] at e2
    omega


/-! ### Upper bound and exact value -/

theorem sem_congr {g g' : ℕ → Gate V} {n : ℕ} (h : ∀ k < n, g k = g' k) :
    ∀ k < n, sem g k = sem g' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  rw [sem, sem, h k hk]
  cases g' k with
  | leaf L hL => rfl
  | union i j =>
      simp only
      congr 1 <;> split_ifs with h1 <;> first | rfl | exact ih _ h1 (by omega)
  | sum i j =>
      simp only
      congr 1 <;> split_ifs with h1 <;> first | rfl | exact ih _ h1 (by omega)

/-- The one-leaf circuit. -/
def single (L : Finset V) (hL : ∃ A : AffineSubspace (ZMod 2) V, (A : Set V) = L) : Circuit V where
  size := 1
  gate := fun _ => .leaf L hL
  out := 0
  out_lt := Nat.one_pos
  acyc := fun _ _ i j h => by rcases h with h | h <;> cases h

theorem single_produces (L : Finset V) (hL) : (single L hL).produces = L := by
  simp [produces, S, single, sem]

/-- Add a leaf `{a, b}` and a `∪`-node with the old output. -/
def addPair (C : Circuit V) (a b : V) : Circuit V where
  size := C.size + 2
  gate := fun k => if k < C.size then C.gate k else
    if k = C.size then .leaf {a, b} (pair_affine a b) else .union C.out C.size
  out := C.size + 1
  out_lt := by omega
  acyc := by
    intro k hk i j h
    by_cases h1 : k < C.size
    · simp only [h1, ite_true] at h; exact C.acyc k h1 i j h
    · by_cases h2 : k = C.size
      · subst h2; simp at h
      · simp only [h1, h2, ite_false] at h
        have hk' : k = C.size + 1 := by omega
        rcases h with h | h
        · cases h; have := C.out_lt; omega
        · cases h

theorem addPair_produces (C : Circuit V) (a b : V) :
    (C.addPair a b).produces = C.produces ∪ {a, b} := by
  have hc : ∀ k < C.size, (C.addPair a b).gate k = C.gate k := fun k hk => by
    simp [addPair, hk]
  have e1 : (C.addPair a b).S C.out = C.S C.out :=
    sem_congr hc C.out C.out_lt
  have e2 : (C.addPair a b).S C.size = {a, b} := by
    simp [S, sem, addPair]
  have hg : (C.addPair a b).gate (C.size + 1) = .union C.out C.size := by
    simp [addPair]
  have := (C.addPair a b).S_union (by simp [addPair]) hg
  simp only [produces, addPair] at this ⊢
  rw [this]
  exact congrArg₂ _ e1 e2

/-- **`thm:sidon`(a), upper bound.** Every nonempty finite set `T` (Sidon or not) is produced by a
`(∪,⊕)`-circuit with exactly `2⌈|T|/2⌉ - 1` nodes (`⌈|T|/2⌉` leaves of at most two words, and unions). -/
theorem circuit_upper : ∀ (m : ℕ) (T : Finset V), T.card = m → T.Nonempty →
    ∃ C : Circuit V, C.produces = T ∧ C.size = 2 * ((T.card + 1) / 2) - 1
  | m, T, _hm, hT => by
    by_cases h3 : T.card ≤ 2
    · obtain ⟨a, ha⟩ := hT
      have : ∃ b, T = {a, b} := by
        by_cases h1 : T.card = 1
        · obtain ⟨x, rfl⟩ := card_eq_one.1 h1
          exact ⟨a, by simp at ha; subst ha; simp⟩
        · have h2 : T.card = 2 := by have := card_pos.2 ⟨a, ha⟩; omega
          obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
          simp at ha
          rcases ha with rfl | rfl
          · exact ⟨y, rfl⟩
          · exact ⟨x, pair_comm _ _⟩
      obtain ⟨b, hb⟩ := this
      refine ⟨single T (hb ▸ pair_affine a b), single_produces _ _, ?_⟩
      simp only [single]
      have := card_pos.2 ⟨a, ha⟩
      omega
    · push Not at h3
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < T.card)
      set T' := T \ {a, b} with hT'
      have hsub : ({a, b} : Finset V) ⊆ T := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have hcard : T'.card = T.card - 2 := by
        rw [hT', card_sdiff_of_subset hsub, card_pair hab]
      have hne : T'.Nonempty := by rw [← card_pos]; omega
      obtain ⟨C', hC', hs'⟩ := circuit_upper (T.card - 2) T' hcard hne
      refine ⟨C'.addPair a b, ?_, ?_⟩
      · rw [addPair_produces, hC', hT', union_comm]
        exact union_sdiff_of_subset hsub
      · simp only [addPair, hs', hcard]
        omega
  termination_by m _ _ _ => m
  decreasing_by omega

omit [DecidableEq V] in
theorem sidon_mono {T T' : Set V} (h : IsSidon T) (hsub : T' ⊆ T) : IsSidon T' :=
  fun t₁ h₁ t₂ h₂ t₃ h₃ t₄ h₄ => h t₁ (hsub h₁) t₂ (hsub h₂) t₃ (hsub h₃) t₄ (hsub h₄)

/-- **`thm:sidon`(a), « equivalently » form.** A `(∪,⊕)`-circuit with `s` nodes producing a subset `S` of a
Sidon set satisfies `|S| ≤ s + 1`, and `|S| ≤ s` if `|S|` is odd. -/
theorem sidon_subset_card (C : Circuit V) {T : Set V} (hT : IsSidon T) (hS : (C.produces : Set V) ⊆ T) :
    C.produces.card ≤ C.size + 1 ∧ (Odd C.produces.card → C.produces.card ≤ C.size) := by
  have h := sidon_lower C (sidon_mono hT hS)
  refine ⟨?_, fun ho => ?_⟩
  · rcases Nat.even_or_odd C.produces.card with ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega
  · obtain ⟨k, hk⟩ := ho; omega

/-- **`thm:sidon`(a).** If `T` is a nonempty Sidon set, the least number of nodes of a `(∪,⊕)`-circuit
producing `T` is exactly `2⌈|T|/2⌉ - 1`. -/
theorem sidon_exact (T : Finset V) (hT : IsSidon (T : Set V)) (hne : T.Nonempty) :
    IsLeast {s | ∃ C : Circuit V, C.produces = T ∧ C.size = s} (2 * ((T.card + 1) / 2) - 1) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, h1, h2⟩ := circuit_upper T.card T rfl hne
    exact ⟨C, h1, h2⟩
  · rintro s ⟨C, rfl, rfl⟩
    exact sidon_lower C hT

end Circuit

end XorUnionCircuits

#print axioms XorUnionCircuits.Circuit.InCtx.sound
#print axioms XorUnionCircuits.Circuit.ctx_unique_big
#print axioms XorUnionCircuits.Circuit.ctx_pair
#print axioms XorUnionCircuits.Circuit.leaf_card_le
#print axioms XorUnionCircuits.Circuit.sidon_lower
#print axioms XorUnionCircuits.Circuit.circuit_upper
#print axioms XorUnionCircuits.Circuit.sidon_subset_card
#print axioms XorUnionCircuits.Circuit.sidon_exact
