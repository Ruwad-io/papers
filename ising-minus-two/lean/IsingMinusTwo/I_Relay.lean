import Mathlib
import IsingMinusTwo.I_Lattice

/-!
# Article I — `lem:relay` (relays), complete

`B_0` is the five-clique gadget (`K_5` on `{0,…,4}`, satellite `5` joined to the ports `0,1,2`);
`B_{k+1}` is `B_k` with a new `K_6` relay whose inputs `(0,i)` are matched to the ports of `B_k`
and whose outputs `(1,i)` are the new ports. Vertex types: `Vk 0 = Fin 6`,
`Vk (k+1) = Vk k ⊕ (Fin 2 × Fin 3)`.

With `E(s) = sᵀ A s` we prove (`relay_main`): `E ≥ -10 - 12k` for every colouring, equality forces
all ports equal, and it is attained with all ports `+1`. Through `2 fr = #{A ≠ 0} + E`:
* `lem_relay` : `B_k` is rigid (`IsRigid`, pattern `x* = (1,1,1)`), its minimum number of
  frustrated (uncut) edges is `c_0 = 4 + 6k`, every vertex has `deg v + [v port] ≤ 6`, with
  equality at the ports (so `Δ*(B_k) = 6`).
-/

namespace IsingMinusTwo.Relay

open IsingMinusTwo.Lattice Finset

/-- A gadget with three ports: vertex type, adjacency, ports. -/
structure Gad where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  A : V → V → ℤ
  p : Fin 3 → V

attribute [instance] Gad.fin Gad.dec

/-- The five-clique gadget. -/
def A0 (u v : Fin 6) : ℤ :=
  if u ≠ v ∧ ((u.val < 5 ∧ v.val < 5) ∨ (u.val = 5 ∧ v.val < 3) ∨ (v.val = 5 ∧ u.val < 3))
  then 1 else 0

/-- `B_0`. -/
def core : Gad where
  V := Fin 6
  A := A0
  p := fun i => Fin.castLE (by norm_num) i

/-- Adding a `K_6` relay: inputs `(0,i)` matched to the old ports, outputs `(1,i)` new ports. -/
def ext (G : Gad) : Gad where
  V := G.V ⊕ (Fin 2 × Fin 3)
  A := fun u v => match u, v with
    | .inl u, .inl v => G.A u v
    | .inl u, .inr (t, i) => if t = 0 ∧ u = G.p i then 1 else 0
    | .inr (t, i), .inl u => if t = 0 ∧ u = G.p i then 1 else 0
    | .inr x, .inr y => if x = y then 0 else 1
  p := fun i => Sum.inr (1, i)

/-- `B_k`. -/
def Bk : ℕ → Gad
  | 0 => core
  | k + 1 => ext (Bk k)

/-- `E(s) = Σ_{u,v} A_uv s_u s_v`. -/
def En (G : Gad) (s : G.V → ℤ) : ℤ := ∑ u, ∑ v, G.A u v * s u * s v

def Spin (G : Gad) (s : G.V → ℤ) : Prop := ∀ u, s u = 1 ∨ s u = -1

lemma sq_spin {a : ℤ} (h : a = 1 ∨ a = -1) : a * a = 1 := by rcases h with rfl | rfl <;> norm_num

lemma ext_A_ll (G : Gad) (u v : G.V) : (ext G).A (.inl u) (.inl v) = G.A u v := rfl
lemma ext_A_lr (G : Gad) (u : G.V) (t : Fin 2) (i : Fin 3) :
    (ext G).A (.inl u) (.inr (t, i)) = if t = 0 ∧ u = G.p i then 1 else 0 := rfl
lemma ext_A_rl (G : Gad) (u : G.V) (t : Fin 2) (i : Fin 3) :
    (ext G).A (.inr (t, i)) (.inl u) = if t = 0 ∧ u = G.p i then 1 else 0 := rfl
lemma ext_A_rr (G : Gad) (x y : Fin 2 × Fin 3) :
    (ext G).A (.inr x) (.inr y) = if x = y then 0 else 1 := rfl

lemma sum_ext {M : Type*} [AddCommMonoid M] (G : Gad) (f : (ext G).V → M) :
    ∑ v, f v = ∑ u : G.V, f (.inl u) + ∑ x : Fin 2 × Fin 3, f (.inr x) :=
  Fintype.sum_sum_type f

/-- The energy recursion. -/
lemma En_ext (G : Gad) (s : (ext G).V → ℤ) :
    En (ext G) s = En G (fun u => s (.inl u)) +
      ∑ x : Fin 2 × Fin 3, ∑ y : Fin 2 × Fin 3, (if x = y then 0 else 1) * s (.inr x) * s (.inr y) +
      2 * ∑ i : Fin 3, s (.inl (G.p i)) * s (.inr (0, i)) := by
  unfold En
  rw [sum_ext]
  simp only [sum_ext, Finset.sum_add_distrib, ext_A_ll, ext_A_rr]
  have hB : ∀ u : G.V, ∑ x : Fin 2 × Fin 3, (ext G).A (.inl u) (.inr x) * s (.inl u) * s (.inr x) =
      ∑ i : Fin 3, if u = G.p i then s (.inl u) * s (.inr (0, i)) else 0 := by
    intro u
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [ext_A_lr]
    simp
  have hC : ∀ x : Fin 2 × Fin 3, ∑ u : G.V, (ext G).A (.inr x) (.inl u) * s (.inr x) * s (.inl u) =
      if x.1 = 0 then s (.inl (G.p x.2)) * s (.inr x) else 0 := by
    rintro ⟨t, i⟩
    simp only [ext_A_rl]
    by_cases ht : t = 0
    · simp only [ht, true_and, if_true]
      rw [Finset.sum_eq_single (G.p i)]
      · simp; ring
      · intro b _ hb; simp [hb]
      · simp
    · simp [ht]
  simp only [hB, hC]
  rw [Finset.sum_comm (f := fun u i => if u = G.p i then s (.inl u) * s (.inr (0, i)) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Fintype.sum_prod_type (f := fun x => if x.1 = 0 then s (.inl (G.p x.2)) * s (.inr x) else 0),
    Fin.sum_univ_two]
  simp
  ring

/-- The relay term is `S² - 6`. -/
lemma relay_term (s : Fin 2 × Fin 3 → ℤ) (hs : ∀ x, s x = 1 ∨ s x = -1) :
    ∑ x, ∑ y, (if x = y then (0 : ℤ) else 1) * s x * s y = (∑ x, s x) ^ 2 - 6 := by
  have h1 : ∀ x, ∑ y, (if x = y then (0 : ℤ) else 1) * s x * s y = s x * ∑ y, s y - 1 := by
    intro x
    have : ∑ y, (if x = y then (0 : ℤ) else 1) * s x * s y = ∑ y, s x * s y - s x * s x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      simp only [if_true, zero_mul, zero_add]
      rw [← Finset.add_sum_erase _ (fun y => s x * s y) (Finset.mem_univ x)]
      rw [Finset.sum_congr rfl fun y hy => by rw [if_neg (Finset.ne_of_mem_erase hy).symm]]
      ring_nf
    rw [this, sq_spin (hs x), Finset.mul_sum]
  simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp; ring

lemma relay_term_ge (s : Fin 2 × Fin 3 → ℤ) (hs : ∀ x, s x = 1 ∨ s x = -1) :
    -6 ≤ ∑ x, ∑ y, (if x = y then (0 : ℤ) else 1) * s x * s y := by
  rw [relay_term s hs]; nlinarith [sq_nonneg (∑ x, s x)]

lemma En0 (s : Fin 6 → ℤ) : En core s = 2 * (s 0 * s 1 + s 0 * s 2 + s 0 * s 3 + s 0 * s 4 +
    s 1 * s 2 + s 1 * s 3 + s 1 * s 4 + s 2 * s 3 + s 2 * s 4 + s 3 * s 4) +
    2 * s 5 * (s 0 + s 1 + s 2) := by
  unfold En
  show ∑ u : Fin 6, ∑ v : Fin 6, A0 u v * s u * s v = _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [A0]
  ring

/-- Base case: the five-clique gadget. -/
lemma base (s : Fin 6 → ℤ) (hs : ∀ u, s u = 1 ∨ s u = -1) :
    -10 ≤ En core s ∧ (En core s = -10 → s 1 = s 0 ∧ s 2 = s 0) := by
  rw [En0]
  rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rcases hs 2 with h2 | h2 <;>
    rcases hs 3 with h3 | h3 <;> rcases hs 4 with h4 | h4 <;> rcases hs 5 with h5 | h5 <;>
    simp only [h0, h1, h2, h3, h4, h5] <;> norm_num

/-- The three properties proved by induction. -/
def Good (G : Gad) (m : ℤ) : Prop :=
  (∀ s : G.V → ℤ, Spin G s → m ≤ En G s) ∧
  (∀ s : G.V → ℤ, Spin G s → En G s = m → ∀ i, s (G.p i) = s (G.p 0)) ∧
  (∃ s : G.V → ℤ, Spin G s ∧ En G s = m ∧ ∀ i, s (G.p i) = 1)

lemma good_core : Good core (-10) := by
  refine ⟨fun s hs => (base s hs).1, fun s hs he i => ?_, ?_⟩
  · have := (base s hs).2 he
    fin_cases i
    · rfl
    · exact this.1
    · exact this.2
  · refine ⟨![1, 1, 1, -1, -1, -1], ?_, ?_, ?_⟩
    · intro u; fin_cases u <;> simp
    · rw [En0]; simp
    · intro i; fin_cases i <;> rfl

lemma good_ext (G : Gad) (m : ℤ) (hG : Good G m) : Good (ext G) (m - 12) := by
  obtain ⟨ihl, ihe, iha⟩ := hG
  have hm : ∀ (a b : ℤ), (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → -1 ≤ a * b := by
    intro a b ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  have hmatch : ∀ s : (ext G).V → ℤ, Spin (ext G) s →
      -3 ≤ ∑ i : Fin 3, s (.inl (G.p i)) * s (.inr (0, i)) := by
    intro s hs
    simp only [Fin.sum_univ_three]
    have := hm _ _ (hs (.inl (G.p 0))) (hs (.inr (0, 0)))
    have := hm _ _ (hs (.inl (G.p 1))) (hs (.inr (0, 1)))
    have := hm _ _ (hs (.inl (G.p 2))) (hs (.inr (0, 2)))
    linarith
  refine ⟨fun s hs => ?_, fun s hs he => ?_, ?_⟩
  · rw [En_ext]
    have h1 := ihl (fun u => s (.inl u)) (fun u => hs _)
    have h2 := relay_term_ge (fun x => s (.inr x)) (fun x => hs _)
    have h3 := hmatch s hs
    linarith
  · rw [En_ext] at he
    have h1 := ihl (fun u => s (.inl u)) (fun u => hs _)
    have h2 := relay_term_ge (fun x => s (.inr x)) (fun x => hs _)
    have h3 := hmatch s hs
    have e1 : En G (fun u => s (.inl u)) = m := by linarith
    have e2 : ∑ x : Fin 2 × Fin 3, ∑ y : Fin 2 × Fin 3,
        (if x = y then (0 : ℤ) else 1) * s (.inr x) * s (.inr y) = -6 := by linarith
    have e3 : ∑ i : Fin 3, s (.inl (G.p i)) * s (.inr (0, i)) = -3 := by linarith
    have hp := ihe (fun u => s (.inl u)) (fun u => hs _) e1
    have hcut : ∀ i : Fin 3, s (.inl (G.p i)) * s (.inr (0, i)) = -1 := by
      simp only [Fin.sum_univ_three] at e3
      have := hm _ _ (hs (.inl (G.p 0))) (hs (.inr (0, 0)))
      have := hm _ _ (hs (.inl (G.p 1))) (hs (.inr (0, 1)))
      have := hm _ _ (hs (.inl (G.p 2))) (hs (.inr (0, 2)))
      intro i; fin_cases i <;> simp <;> linarith
    have hin : ∀ i : Fin 3, s (.inr (0, i)) = -s (.inl (G.p 0)) := by
      intro i
      have h := hcut i
      rw [hp i] at h
      have hX := sq_spin (hs (.inl (G.p 0)))
      calc s (.inr (0, i)) = s (.inr (0, i)) * (s (.inl (G.p 0)) * s (.inl (G.p 0))) := by
            rw [hX, mul_one]
        _ = s (.inl (G.p 0)) * (s (.inl (G.p 0)) * s (.inr (0, i))) := by ring
        _ = -s (.inl (G.p 0)) := by rw [h]; ring
    have hS : ∑ x : Fin 2 × Fin 3, s (.inr x) = 0 := by
      rw [relay_term (fun x => s (.inr x)) (fun x => hs _)] at e2
      nlinarith [sq_nonneg (∑ x : Fin 2 × Fin 3, s (.inr x))]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three,
      hin 0, hin 1, hin 2] at hS
    have hb0 := hs (.inr (1, 0)); have hb1 := hs (.inr (1, 1)); have hb2 := hs (.inr (1, 2))
    have hx := hs (.inl (G.p 0))
    have hout : ∀ i : Fin 3, s (.inr (1, i)) = s (.inl (G.p 0)) := by
      intro i; fin_cases i <;> simp <;> omega
    intro i
    show s (.inr (1, i)) = s (.inr (1, 0))
    rw [hout i, hout 0]
  · obtain ⟨s0, hs0, he0, hp0⟩ := iha
    refine ⟨Sum.elim s0 (fun x => if x.1 = 0 then -1 else 1), ?_, ?_, ?_⟩
    · rintro (u | ⟨t, i⟩)
      · exact hs0 u
      · show (if ((t, i) : Fin 2 × Fin 3).1 = 0 then (-1 : ℤ) else 1) = 1 ∨ _
        split_ifs <;> simp_all
    · erw [En_ext]
      simp only [Sum.elim_inl, Sum.elim_inr, hp0]
      rw [relay_term _ (fun x => by split_ifs <;> simp)]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
      simp [he0]
      ring
    · intro i; rfl

/-- Main recursion for `B_k`: lower bound `-10 - 12k`, rigidity of the equality case,
attainment with all ports `+1`. -/
theorem relay_main : ∀ k : ℕ, Good (Bk k) (-10 - 12 * k)
  | 0 => by show Good core _; simpa using good_core
  | k + 1 => by
    show Good (ext (Bk k)) _
    have e : (-10 - 12 * ((k + 1 : ℕ) : ℤ)) = -10 - 12 * (k : ℤ) - 12 := by push_cast; ring
    rw [e]
    exact good_ext (Bk k) _ (relay_main k)

lemma A01 : ∀ k (u v : (Bk k).V), (Bk k).A u v = 0 ∨ (Bk k).A u v = 1
  | 0, u, v => by show A0 u v = 0 ∨ A0 u v = 1; simp only [A0]; split_ifs <;> simp
  | k + 1, .inl u, .inl v => A01 k u v
  | k + 1, .inl u, .inr (t, i) => by
    show (ext (Bk k)).A (.inl u) (.inr (t, i)) = 0 ∨ (ext (Bk k)).A (.inl u) (.inr (t, i)) = 1
    rw [ext_A_lr]; split_ifs <;> simp
  | k + 1, .inr (t, i), .inl u => by
    show (ext (Bk k)).A (.inr (t, i)) (.inl u) = 0 ∨ (ext (Bk k)).A (.inr (t, i)) (.inl u) = 1
    rw [ext_A_rl]; split_ifs <;> simp
  | k + 1, .inr x, .inr y => by
    show (ext (Bk k)).A (.inr x) (.inr y) = 0 ∨ (ext (Bk k)).A (.inr x) (.inr y) = 1
    rw [ext_A_rr]; split_ifs <;> simp

/-- `#{(u,v) : A_uv ≠ 0} = 2|E(B_k)| = 26 + 36k`. -/
lemma nz_count (k : ℕ) :
    ((Finset.univ.filter fun uv : (Bk k).V × (Bk k).V => (Bk k).A uv.1 uv.2 ≠ 0).card : ℤ) =
      26 + 36 * k := by
  have hnz : ∀ k, ((Finset.univ.filter fun uv : (Bk k).V × (Bk k).V =>
      (Bk k).A uv.1 uv.2 ≠ 0).card : ℤ) = En (Bk k) (fun _ => 1) := by
    intro k
    rw [Finset.card_filter]; push_cast
    unfold En
    rw [← Fintype.sum_prod_type' (fun u v => (Bk k).A u v * 1 * 1)]
    refine Finset.sum_congr rfl fun uv _ => ?_
    rcases A01 k uv.1 uv.2 with h | h <;> simp [h]
  rw [hnz]
  induction k with
  | zero => show En core (fun _ => 1) = _; erw [En0]; norm_num
  | succ k ih =>
    show En (ext (Bk k)) (fun _ => 1) = _
    rw [En_ext, relay_term _ (fun _ => Or.inl rfl)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul]
    rw [show (fun _ : (Bk k).V => (1 : ℤ)) = fun _ => 1 from rfl, ih]
    push_cast; ring

open Classical in
/-- Degree. -/
def deg (G : Gad) (v : G.V) : ℤ := ∑ u, G.A v u

open Classical in
lemma deg_ext_l (G : Gad) (hinj : Function.Injective G.p) (u : G.V) :
    deg (ext G) (.inl u) = deg G u + (if u ∈ Set.range G.p then 1 else 0) := by
  unfold deg
  rw [sum_ext, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [ext_A_ll, ext_A_lr, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, if_false,
    Finset.sum_const_zero, add_zero, true_and]
  congr 1
  by_cases hu : u ∈ Set.range G.p
  · obtain ⟨i, rfl⟩ := hu
    rw [if_pos ⟨i, rfl⟩, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; rw [if_neg]; intro h; exact hj (hinj h).symm
    · simp
  · rw [if_neg hu]
    have : ∀ i, ¬ (u = G.p i) := fun i h => hu ⟨i, h.symm⟩
    simp [this]

lemma deg_ext_r (G : Gad) (t : Fin 2) (i : Fin 3) :
    deg (ext G) (.inr (t, i)) = (if t = 0 then 1 else 0) + 5 := by
  unfold deg
  rw [sum_ext]
  simp only [ext_A_rl, ext_A_rr]
  congr 1
  · by_cases ht : t = 0
    · simp only [ht, true_and, if_true]
      rw [Finset.sum_eq_single (G.p i)]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · simp [ht]
  · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.filter_ne Finset.univ (t, i), Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp

lemma ports_inj : ∀ k, Function.Injective (Bk k).p
  | 0 => fun i j h => Fin.castLE_injective (by norm_num : 3 ≤ 6) h
  | k + 1 => fun i j h => by
    have h' : (Sum.inr (1, i) : (Bk k).V ⊕ (Fin 2 × Fin 3)) = Sum.inr (1, j) := h
    simpa using h'

lemma deg_core (v : Fin 6) : deg core v ≤ 6 ∧ (v ∈ Set.range core.p → deg core v = 5) := by
  have hr : v ∈ Set.range core.p ↔ v.val < 3 := by
    constructor
    · rintro ⟨i, rfl⟩; exact i.isLt
    · intro h; exact ⟨⟨v.val, h⟩, Fin.ext rfl⟩
  have hd : deg core v = ∑ u : Fin 6, A0 v u := rfl
  rw [hr, hd]
  have key : ∀ w : Fin 6, ∑ u : Fin 6, A0 w u ≤ 6 ∧ (w.val < 3 → ∑ u : Fin 6, A0 w u = 5) := by
    decide
  exact key v

lemma deg_bound : ∀ k (v : (Bk k).V),
    deg (Bk k) v ≤ 6 ∧ (v ∈ Set.range (Bk k).p → deg (Bk k) v = 5)
  | 0, v => deg_core v
  | k + 1, .inl u => by
    have ih := deg_bound k u
    have hnot : (Sum.inl u : (ext (Bk k)).V) ∉ Set.range (ext (Bk k)).p := by
      rintro ⟨i, hi⟩; cases hi
    change deg (ext (Bk k)) (.inl u) ≤ 6 ∧ (Sum.inl u ∈ Set.range (ext (Bk k)).p →
      deg (ext (Bk k)) (.inl u) = 5)
    rw [deg_ext_l _ (ports_inj k)]
    refine ⟨?_, fun h => absurd h hnot⟩
    by_cases hu : u ∈ Set.range (Bk k).p
    · rw [if_pos hu, ih.2 hu]; norm_num
    · rw [if_neg hu]; linarith [ih.1]
  | k + 1, .inr (t, i) => by
    change deg (ext (Bk k)) (.inr (t, i)) ≤ 6 ∧
      ((Sum.inr (t, i) : (ext (Bk k)).V) ∈ Set.range (ext (Bk k)).p →
        deg (ext (Bk k)) (.inr (t, i)) = 5)
    rw [deg_ext_r]
    fin_cases t
    · have : (Sum.inr ((0 : Fin 2), i) : (ext (Bk k)).V) ∉ Set.range (ext (Bk k)).p := by
        rintro ⟨j, hj⟩; cases hj
      simp [this]
    · simp

/-- **`lem:relay`.** `B_k` is rigid with port pattern `x* = (1,1,1)`, its minimum number of
frustrated (uncut) edges is `c_0 = 4 + 6k` (`frust2` counts ordered pairs, i.e. twice the
edges), and `Δ*(B_k) = max_v (deg v + [v port]) = 6` (every degree `≤ 6`, ports `≤ 5`, attained). -/
theorem lem_relay (k : ℕ) :
    IsRigid (Bk k).A (Bk k).p ∧
    (∃ s, IsSpin s ∧ frust2 (Bk k).A s = 2 * (4 + 6 * k)) ∧
    (∀ s, IsSpin s → 2 * (4 + 6 * k) ≤ frust2 (Bk k).A s) ∧
    (∀ v, deg (Bk k) v ≤ 6 ∧ (v ∈ Set.range (Bk k).p → deg (Bk k) v + 1 ≤ 6)) ∧
    deg (Bk k) ((Bk k).p 0) + 1 = 6 := by
  obtain ⟨hl, he, ⟨s0, hs0, he0, hp0⟩⟩ := relay_main k
  have hA : ∀ u v, (Bk k).A u v = 0 ∨ (Bk k).A u v = 1 ∨ (Bk k).A u v = -1 := by
    intro u v; rcases A01 k u v with h | h <;> simp [h]
  have hfr : ∀ s, IsSpin s → 2 * (frust2 (Bk k).A s : ℤ) = 26 + 36 * k + En (Bk k) s := by
    intro s hs; rw [two_frust2 _ hA hs, nz_count]; rfl
  have hmin : ∀ s, IsSpin s → 2 * (4 + 6 * k) ≤ frust2 (Bk k).A s := by
    intro s hs
    have := hfr s hs; have := hl s hs
    have : (2 * (4 + 6 * k) : ℤ) ≤ frust2 (Bk k).A s := by linarith
    exact_mod_cast this
  have hs0' : IsSpin s0 := hs0
  have hatt : frust2 (Bk k).A s0 = 2 * (4 + 6 * k) := by
    have := hfr s0 hs0'
    have : (frust2 (Bk k).A s0 : ℤ) = 2 * (4 + 6 * k) := by rw [he0] at this; linarith
    exact_mod_cast this
  refine ⟨⟨fun _ => 1, fun s hs hopt => ?_⟩, ⟨s0, hs0', hatt⟩, hmin,
    fun v => ⟨(deg_bound k v).1, fun h => by rw [(deg_bound k v).2 h]; norm_num⟩, ?_⟩
  · have h1 := hopt s0 hs0'
    rw [hatt] at h1
    have h2 := hmin s hs
    have hEq : En (Bk k) s = -10 - 12 * (k : ℤ) := by
      have := hfr s hs
      have : (frust2 (Bk k).A s : ℤ) = 2 * (4 + 6 * k) := by
        have : frust2 (Bk k).A s = 2 * (4 + 6 * k) := le_antisymm h1 h2
        exact_mod_cast this
      linarith
    have hp := he s hs hEq
    rcases hs ((Bk k).p 0) with h0 | h0
    · left; intro j; rw [hp j, h0]
    · right; intro j; rw [hp j, h0]
  · rw [(deg_bound k ((Bk k).p 0)).2 ⟨0, rfl⟩]; norm_num

end IsingMinusTwo.Relay

#print axioms IsingMinusTwo.Relay.relay_main
#print axioms IsingMinusTwo.Relay.lem_relay
