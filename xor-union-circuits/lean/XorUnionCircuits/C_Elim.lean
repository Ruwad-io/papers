import XorUnionCircuits.C_Circuit

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open Finset

namespace XorUnionCircuits

namespace Elim

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]

/-- Nodes of the circuits of `sec:elim`: leaves labelled by arbitrary finite sets, `∪`- and `⊕`-nodes of
fan-in two, and unary nodes labelled by affine maps `x ↦ A x + b`. -/
inductive GateA (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] : Type _
  | leaf (L : Finset V)
  | union (i j : ℕ)
  | sum (i j : ℕ)
  | aff (A : V →ₗ[ZMod 2] V) (b : V) (i : ℕ)

/-- Inputs of a node. -/
def GateA.inputs : GateA V → List ℕ
  | .leaf _ => []
  | .union i j => [i, j]
  | .sum i j => [i, j]
  | .aff _ _ i => [i]

/-- Semantics. -/
def semA (gate : ℕ → GateA V) (k : ℕ) : Finset V :=
  match gate k with
  | .leaf L => L
  | .union i j => (if _hi : i < k then semA gate i else ∅) ∪ (if _hj : j < k then semA gate j else ∅)
  | .sum i j => image₂ (· + ·) (if _hi : i < k then semA gate i else ∅)
      (if _hj : j < k then semA gate j else ∅)
  | .aff A b i => (if _hi : i < k then semA gate i else ∅).image (fun x => A x + b)
termination_by k

/-- A circuit of `sec:elim` (nodes `0, …, size-1`, inputs have smaller indices). -/
structure CircA (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] where
  size : ℕ
  gate : ℕ → GateA V
  out : ℕ
  out_lt : out < size
  acyc : ∀ k < size, ∀ i ∈ (gate k).inputs, i < k

namespace CircA

def S (C : CircA V) (k : ℕ) : Finset V := semA C.gate k

def produces (C : CircA V) : Finset V := C.S C.out

variable (C : CircA V)

theorem S_leaf {k : ℕ} {L : Finset V} (h : C.gate k = .leaf L) : C.S k = L := by
  rw [S, semA]; simp only [h]

theorem S_union {k i j : ℕ} (hk : k < C.size) (h : C.gate k = .union i j) : C.S k = C.S i ∪ C.S j := by
  have hi := C.acyc k hk i (by simp [h, GateA.inputs])
  have hj := C.acyc k hk j (by simp [h, GateA.inputs])
  rw [S, semA]; simp only [h, hi, hj, dite_true]; rfl

theorem S_sum {k i j : ℕ} (hk : k < C.size) (h : C.gate k = .sum i j) :
    C.S k = image₂ (· + ·) (C.S i) (C.S j) := by
  have hi := C.acyc k hk i (by simp [h, GateA.inputs])
  have hj := C.acyc k hk j (by simp [h, GateA.inputs])
  rw [S, semA]; simp only [h, hi, hj, dite_true]; rfl

theorem S_aff {k i : ℕ} {A : V →ₗ[ZMod 2] V} {b : V} (hk : k < C.size) (h : C.gate k = .aff A b i) :
    C.S k = (C.S i).image (fun x => A x + b) := by
  have hi := C.acyc k hk i (by simp [h, GateA.inputs])
  rw [S, semA]; simp only [h, hi, dite_true]; rfl

/-- Linear contexts (`lem:linctx`, `lem:children`): `LCtx g Λ c` says that `Λ ∈ 𝓛_g`, with the word `c` of
`(eq:ctx)` for the occurrence; generated top-down from `(out, id, 0)`. -/
inductive LCtx : ℕ → (V →ₗ[ZMod 2] V) → V → Prop
  | out : LCtx C.out LinearMap.id 0
  | unionL {k i j Λ c} : k < C.size → C.gate k = .union i j → LCtx k Λ c → (C.S i).Nonempty → LCtx i Λ c
  | unionR {k i j Λ c} : k < C.size → C.gate k = .union i j → LCtx k Λ c → (C.S j).Nonempty → LCtx j Λ c
  | sumL {k i j Λ c y} : k < C.size → C.gate k = .sum i j → LCtx k Λ c → y ∈ C.S j → (C.S i).Nonempty →
      LCtx i Λ (c + Λ y)
  | sumR {k i j Λ c y} : k < C.size → C.gate k = .sum i j → LCtx k Λ c → y ∈ C.S i → (C.S j).Nonempty →
      LCtx j Λ (c + Λ y)
  | aff {k i A b Λ c} : k < C.size → C.gate k = .aff A b i → LCtx k Λ c → (C.S i).Nonempty →
      LCtx i (Λ ∘ₗ A) (c + Λ b)

/-- `(eq:ctx)`: `Λ(S_g) ⊕ c ⊆ S_out`. -/
theorem LCtx.sound {C : CircA V} {g : ℕ} {Λ : V →ₗ[ZMod 2] V} {c : V} (h : C.LCtx g Λ c) :
    ∀ x ∈ C.S g, Λ x + c ∈ C.produces := by
  induction h with
  | out => intro x hx; simpa [produces] using hx
  | unionL hk hg _ _ ih => intro x hx; exact ih x (by rw [C.S_union hk hg]; exact mem_union_left _ hx)
  | unionR hk hg _ _ ih => intro x hx; exact ih x (by rw [C.S_union hk hg]; exact mem_union_right _ hx)
  | @sumL k i j Λ c y hk hg _ hy _ ih =>
      intro x hx
      have := ih (x + y) (by rw [C.S_sum hk hg]; exact mem_image₂_of_mem hx hy)
      rwa [map_add, show Λ x + Λ y + c = Λ x + (c + Λ y) by abel] at this
  | @sumR k i j Λ c y hk hg _ hy _ ih =>
      intro x hx
      have := ih (y + x) (by rw [C.S_sum hk hg]; exact mem_image₂_of_mem hy hx)
      rwa [map_add, show Λ y + Λ x + c = Λ x + (c + Λ y) by abel] at this
  | @aff k i A b Λ c hk hg _ _ ih =>
      intro x hx
      have := ih (A x + b) (by rw [C.S_aff hk hg]; exact mem_image_of_mem _ hx)
      rw [map_add] at this
      rw [LinearMap.comp_apply, show Λ (A x) + (c + Λ b) = Λ (A x) + Λ b + c by abel]
      exact this

/-- The new gates of `thm:elim`: original node `g` becomes node `3g+2`; nodes `3g`, `3g+1` are the two
translations of a replaced `⊕`-node (dummy empty leaves otherwise). `wch g = (w₁, w₂)` is the fixed choice
`w₁ ∈ S_{g₁}`, `w₂ ∈ S_{g₂}`. -/
def elimGate (wch : ℕ → V × V) (g r : ℕ) : GateA V :=
  match C.gate g with
  | .leaf L => if r = 2 then .leaf L else .leaf ∅
  | .union i j => if r = 2 then .union (3 * i + 2) (3 * j + 2) else .leaf ∅
  | .aff A b i => if r = 2 then .aff A b (3 * i + 2) else .leaf ∅
  | .sum i j =>
      if (C.S i).Nonempty ∧ (C.S j).Nonempty then
        (if r = 2 then .union (3 * g) (3 * g + 1)
         else if r = 0 then .aff LinearMap.id (wch g).2 (3 * i + 2)
         else .aff LinearMap.id (wch g).1 (3 * j + 2))
      else .leaf ∅

/-- **`thm:elim`, construction.** -/
def elim (wch : ℕ → V × V) : CircA V where
  size := 3 * C.size
  gate n := C.elimGate wch (n / 3) (n % 3)
  out := 3 * C.out + 2
  out_lt := by have := C.out_lt; omega
  acyc := by
    intro n hn i hi
    have hg : n / 3 < C.size := by omega
    have hr : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hn' : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
    unfold elimGate at hi
    rcases hgate : C.gate (n / 3) with ⟨L⟩ | ⟨i', j'⟩ | ⟨i', j'⟩ | ⟨A, b, i'⟩ <;> rw [hgate] at hi
    · split_ifs at hi <;> simp [GateA.inputs] at hi
    · have h1 := C.acyc _ hg i' (by simp [hgate, GateA.inputs])
      have h2 := C.acyc _ hg j' (by simp [hgate, GateA.inputs])
      split_ifs at hi with h <;> simp [GateA.inputs] at hi <;> omega
    · have h1 := C.acyc _ hg i' (by simp [hgate, GateA.inputs])
      have h2 := C.acyc _ hg j' (by simp [hgate, GateA.inputs])
      dsimp only at hi
      by_cases hne : (C.S i').Nonempty ∧ (C.S j').Nonempty
      · rw [if_pos hne] at hi
        split_ifs at hi <;> simp [GateA.inputs] at hi <;> omega
      · rw [if_neg hne] at hi; simp [GateA.inputs] at hi
    · have h1 := C.acyc _ hg i' (by simp [hgate, GateA.inputs])
      split_ifs at hi with h <;> simp [GateA.inputs] at hi <;> omega

theorem elim_gate (wch : ℕ → V × V) (g r : ℕ) (hr : r < 3) : (C.elim wch).gate (3 * g + r) = C.elimGate wch g r := by
  simp only [elim]
  congr 1 <;> omega

/-- Every gate of the new circuit is a leaf, a `∪`-node or a unary node: no `⊕`-node is left. -/
theorem elim_no_sum (wch : ℕ → V × V) (n i j : ℕ) : (C.elim wch).gate n ≠ .sum i j := by
  simp only [elim, elimGate]
  rcases C.gate (n / 3) with ⟨L⟩ | ⟨i', j'⟩ | ⟨i', j'⟩ | ⟨A, b, i'⟩ <;> simp only <;> split_ifs <;> simp

variable (wch : ℕ → V × V)

theorem g_leaf {g : ℕ} {L : Finset V} (h : C.gate g = .leaf L) : (C.elim wch).gate (3 * g + 2) = .leaf L := by
  rw [elim_gate C wch g 2 (by norm_num), elimGate, h]; simp

theorem g_union {g i j : ℕ} (h : C.gate g = .union i j) :
    (C.elim wch).gate (3 * g + 2) = .union (3 * i + 2) (3 * j + 2) := by
  rw [elim_gate C wch g 2 (by norm_num), elimGate, h]; simp

theorem g_aff {g i : ℕ} {A : V →ₗ[ZMod 2] V} {b : V} (h : C.gate g = .aff A b i) :
    (C.elim wch).gate (3 * g + 2) = .aff A b (3 * i + 2) := by
  rw [elim_gate C wch g 2 (by norm_num), elimGate, h]; simp

theorem g_sum_empty {g i j : ℕ} (h : C.gate g = .sum i j) (hne : ¬ ((C.S i).Nonempty ∧ (C.S j).Nonempty)) :
    (C.elim wch).gate (3 * g + 2) = .leaf ∅ := by
  rw [elim_gate C wch g 2 (by norm_num), elimGate, h]; simp only; rw [if_neg hne]

theorem g_sum {g i j : ℕ} (h : C.gate g = .sum i j) (hne : (C.S i).Nonempty ∧ (C.S j).Nonempty) :
    (C.elim wch).gate (3 * g + 2) = .union (3 * g) (3 * g + 1) ∧
    (C.elim wch).gate (3 * g) = .aff LinearMap.id (wch g).2 (3 * i + 2) ∧
    (C.elim wch).gate (3 * g + 1) = .aff LinearMap.id (wch g).1 (3 * j + 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [elim_gate C wch g 2 (by norm_num), elimGate, h]; simp only; rw [if_pos hne]; simp
  · have := elim_gate C wch g 0 (by norm_num); rw [add_zero] at this
    rw [this, elimGate, h]; simp only; rw [if_pos hne]; simp
  · rw [elim_gate C wch g 1 (by norm_num), elimGate, h]; simp only; rw [if_pos hne]; simp

/-- In the sum case, `S'_g = (S'_{g₁} ⊕ w₂) ∪ (S'_{g₂} ⊕ w₁)`. -/
theorem S_sum_new {g i j : ℕ} (hg : g < C.size) (h : C.gate g = .sum i j)
    (hne : (C.S i).Nonempty ∧ (C.S j).Nonempty) :
    (C.elim wch).S (3 * g + 2) = ((C.elim wch).S (3 * i + 2)).image (· + (wch g).2) ∪
      ((C.elim wch).S (3 * j + 2)).image (· + (wch g).1) := by
  obtain ⟨e2, e0, e1⟩ := C.g_sum wch h hne
  have hs : ∀ r < 3, 3 * g + r < (C.elim wch).size := fun r hr => by simp [elim]; omega
  rw [(C.elim wch).S_union (hs 2 (by norm_num)) e2, (C.elim wch).S_aff (by simpa using hs 0 (by norm_num)) e0,
    (C.elim wch).S_aff (hs 1 (by norm_num)) e1]
  simp

/-- The choice `wch g = (w₁, w₂)` is admissible: `w₁ ∈ S_{g₁}` and `w₂ ∈ S_{g₂}` for every `⊕`-node `g` with
nonempty inputs. -/
def Admissible : Prop := ∀ g < C.size, ∀ i j, C.gate g = .sum i j → (C.S i).Nonempty → (C.S j).Nonempty →
  (wch g).1 ∈ C.S i ∧ (wch g).2 ∈ C.S j

variable {C wch}

theorem elim_sub (hw : C.Admissible wch) : ∀ g < C.size, (C.elim wch).S (3 * g + 2) ⊆ C.S g := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro hg
  have hn : 3 * g + 2 < (C.elim wch).size := by simp [elim]; omega
  rcases hgate : C.gate g with ⟨L⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨A, b, i⟩
  · rw [(C.elim wch).S_leaf (C.g_leaf wch hgate), C.S_leaf hgate]
  · have hi := C.acyc g hg i (by simp [hgate, GateA.inputs])
    have hj := C.acyc g hg j (by simp [hgate, GateA.inputs])
    rw [(C.elim wch).S_union hn (C.g_union wch hgate), C.S_union hg hgate]
    exact union_subset_union (ih i hi (by omega)) (ih j hj (by omega))
  · have hi := C.acyc g hg i (by simp [hgate, GateA.inputs])
    have hj := C.acyc g hg j (by simp [hgate, GateA.inputs])
    by_cases hne : (C.S i).Nonempty ∧ (C.S j).Nonempty
    · obtain ⟨hw1, hw2⟩ := hw g hg i j hgate hne.1 hne.2
      rw [C.S_sum_new wch hg hgate hne, C.S_sum hg hgate]
      apply union_subset
      · intro x hx
        obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
        exact mem_image₂_of_mem (ih i hi (by omega) hx') hw2
      · intro x hx
        obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
        rw [add_comm]
        exact mem_image₂_of_mem hw1 (ih j hj (by omega) hx')
    · rw [(C.elim wch).S_leaf (C.g_sum_empty wch hgate hne)]
      exact empty_subset _
  · have hi := C.acyc g hg i (by simp [hgate, GateA.inputs])
    rw [(C.elim wch).S_aff hn (C.g_aff wch hgate), C.S_aff hg hgate]
    exact image_subset_image (ih i hi (by omega))

theorem elim_main (lam : V →ₗ[ZMod 2] W) (hT : IsSidon ((C.produces.image lam : Finset W) : Set W))
    (hw : C.Admissible wch) : ∀ g < C.size, ∀ Λ c, C.LCtx g Λ c →
      ((C.elim wch).S (3 * g + 2)).image (fun x => lam (Λ x)) = (C.S g).image (fun x => lam (Λ x)) := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro hg Λ c hc
  have hn : 3 * g + 2 < (C.elim wch).size := by simp [elim]; omega
  rcases hgate : C.gate g with ⟨L⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨A, b, i⟩
  · rw [(C.elim wch).S_leaf (C.g_leaf wch hgate), C.S_leaf hgate]
  · have hi := C.acyc g hg i (by simp [hgate, GateA.inputs])
    have hj := C.acyc g hg j (by simp [hgate, GateA.inputs])
    rw [(C.elim wch).S_union hn (C.g_union wch hgate), C.S_union hg hgate, image_union, image_union]
    have side : ∀ k < g, (C.gate g = .union i j) → (k = i ∨ k = j) →
        ((C.elim wch).S (3 * k + 2)).image (fun x => lam (Λ x)) = (C.S k).image (fun x => lam (Λ x)) := by
      intro k hk _ hkij
      by_cases hne : (C.S k).Nonempty
      · rcases hkij with rfl | rfl
        · exact ih k hk (by omega) Λ c (.unionL hg hgate hc hne)
        · exact ih k hk (by omega) Λ c (.unionR hg hgate hc hne)
      · rw [not_nonempty_iff_eq_empty] at hne
        have := elim_sub hw k (by omega)
        rw [hne, subset_empty] at this
        rw [this, hne]
    rw [side i hi hgate (Or.inl rfl), side j hj hgate (Or.inr rfl)]
  · have hi := C.acyc g hg i (by simp [hgate, GateA.inputs])
    have hj := C.acyc g hg j (by simp [hgate, GateA.inputs])
    by_cases hne : (C.S i).Nonempty ∧ (C.S j).Nonempty
    · obtain ⟨hw1, hw2⟩ := hw g hg i j hgate hne.1 hne.2
      have hci : C.LCtx i Λ (c + Λ (wch g).2) := .sumL hg hgate hc hw2 hne.1
      have hcj : C.LCtx j Λ (c + Λ (wch g).1) := .sumR hg hgate hc hw1 hne.2
      have IHi := ih i hi (by omega) Λ _ hci
      have IHj := ih j hj (by omega) Λ _ hcj
      set f : V → W := fun x => lam (Λ x) with hf
      set X := (C.S i).image f
      set Y := (C.S j).image f
      have hfadd : ∀ x y, f (x + y) = f x + f y := fun x y => by simp [hf]
      rw [C.S_sum_new wch hg hgate hne, C.S_sum hg hgate, image_union, image_image, image_image,
        image_image₂_distrib hfadd]
      have e1 : ((C.elim wch).S (3 * i + 2)).image (f ∘ (· + (wch g).2)) = X.image (· + f (wch g).2) := by
        rw [← IHi, image_image]; congr 1; funext x; simp [hfadd]
      have e2 : ((C.elim wch).S (3 * j + 2)).image (f ∘ (· + (wch g).1)) = Y.image (· + f (wch g).1) := by
        rw [← IHj, image_image]; congr 1; funext x; simp [hfadd]
      rw [e1, e2]
      have hX : X.Nonempty := hne.1.image _
      have hY : Y.Nonempty := hne.2.image _
      have hXY : ∀ a ∈ X, ∀ b ∈ Y, a + b + lam c ∈ ((C.produces.image lam : Finset W) : Set W) := by
        intro a ha b hb
        obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
        have := hc.sound (x + y) (by rw [C.S_sum hg hgate]; exact mem_image₂_of_mem hx hy)
        rw [coe_image]
        refine ⟨_, this, ?_⟩
        simp [hf, map_add]
      have hw1X : f (wch g).1 ∈ X := mem_image_of_mem _ hw1
      have hw2Y : f (wch g).2 ∈ Y := mem_image_of_mem _ hw2
      have sub1 : X.image (· + f (wch g).2) ⊆ image₂ (· + ·) X Y := by
        intro z hz; obtain ⟨a, ha, rfl⟩ := mem_image.1 hz; exact mem_image₂_of_mem ha hw2Y
      have sub2 : Y.image (· + f (wch g).1) ⊆ image₂ (· + ·) X Y := by
        intro z hz; obtain ⟨b, hb, rfl⟩ := mem_image.1 hz; rw [add_comm]; exact mem_image₂_of_mem hw1X hb
      apply Subset.antisymm (union_subset sub1 sub2)
      rcases sidon_rigid_sum (zmod2_add_self (V := W)) hT hX hY hXY with h | h
      · rw [h _ hw2Y, image₂_singleton_right]; exact subset_union_left
      · rw [h _ hw1X, image₂_singleton_left]
        intro z hz
        apply mem_union_right
        obtain ⟨b, hb, rfl⟩ := mem_image.1 hz
        exact mem_image.2 ⟨b, hb, add_comm _ _⟩
    · have h1 := elim_sub hw g hg
      rw [(C.elim wch).S_leaf (C.g_sum_empty wch hgate hne)]
      have : C.S g = ∅ := by
        rw [C.S_sum hg hgate]
        rcases not_and_or.1 hne with h | h <;> rw [not_nonempty_iff_eq_empty] at h <;> simp [h]
      rw [this]
  · have hi := C.acyc g hg i (by simp [hgate, GateA.inputs])
    rw [(C.elim wch).S_aff hn (C.g_aff wch hgate), C.S_aff hg hgate, image_image, image_image]
    by_cases hne : (C.S i).Nonempty
    · have IH := ih i hi (by omega) _ _ (.aff hg hgate hc hne)
      have e : ∀ X : Finset V, X.image ((fun x => lam (Λ x)) ∘ fun x => A x + b) =
          (X.image (fun x => lam ((Λ ∘ₗ A) x))).image (· + lam (Λ b)) := fun X => by
        rw [image_image]; congr 1; funext x; simp [map_add]
      rw [e, e, IH]
    · rw [not_nonempty_iff_eq_empty] at hne
      have := elim_sub hw i (by omega)
      rw [hne, subset_empty] at this
      rw [this, hne]

/-- **`thm:elim` (sum elimination).** Let `Φ` be a circuit with arbitrary leaves, `∪`, `⊕` and unary affine
nodes, producing `S`, and `λ` linear with `λ(S)` a Sidon set. Replace every `⊕`-node `g` with nonempty inputs
by a `∪`-node whose inputs are new unary nodes producing `S'_{g₁} ⊕ {w₂}` and `S'_{g₂} ⊕ {w₁}` (for any
fixed `w₁ ∈ S_{g₁}`, `w₂ ∈ S_{g₂}`), and a `⊕`-node with an empty input by an empty leaf. The new circuit
produces `S' ⊆ S` with `λ(S') = λ(S)`; it has no `⊕`-node, and at most `3s` nodes. -/
theorem sum_elimination (lam : V →ₗ[ZMod 2] W) (hT : IsSidon ((C.produces.image lam : Finset W) : Set W))
    (hw : C.Admissible wch) :
    (C.elim wch).produces ⊆ C.produces ∧ (C.elim wch).produces.image lam = C.produces.image lam ∧
      (C.elim wch).size = 3 * C.size ∧ ∀ n i j, (C.elim wch).gate n ≠ .sum i j := by
  refine ⟨elim_sub hw C.out C.out_lt, ?_, rfl, C.elim_no_sum wch⟩
  have := elim_main lam hT hw C.out C.out_lt _ _ .out
  exact this

end CircA

end Elim

end XorUnionCircuits

#print axioms XorUnionCircuits.Elim.CircA.LCtx.sound
#print axioms XorUnionCircuits.Elim.CircA.sum_elimination
