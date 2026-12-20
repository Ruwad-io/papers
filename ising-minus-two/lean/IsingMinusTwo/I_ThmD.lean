import Mathlib
import IsingMinusTwo.I_Hard
import IsingMinusTwo.I_LadderMat

/-!
# Article I — Theorem D (`thm:hard` + `thm:ladder` + `lem:relay`) and `cor:numbers` (a)

* `deg_H_inl`, `deg_H_inr` : degrees in `H(G)`: `deg_B(a) + [a port]` on gadget vertices, `2` on
  path vertices; hence `Δ(H) ≤ Δ*(B)`.
* `Bk_signed` : the gadgets `B_k` of `lem:relay` are graphs (symmetric, zero diagonal, `0/1`).
* `thmD` : **Theorem D.** For every `T > T_∞` there are a rigid gadget (`B_k`) and `L₀` such that
  the map `G ↦ H(G)` sends every port-labelled cubic multigraph `G` on `n` vertices to a graph `H`
  of maximum degree `≤ 6`, with `λ_min(A_H) > -T`, of size `O(n)`, with
  `min uncut_H = n c₀ + min uncut_G` (`c₀ = 4 + 6k`), together with the explicit back map
  (L-reduction with `β = 1`). NP-hardness and APX-hardness follow from this reduction and the
  NP- and APX-hardness of Max-Cut on cubic graphs [AK00] (external; not formalised: Lean has no
  complexity classes here, and the polynomial-time computability of `G ↦ H(G)` and of the back map
  is evident from the explicit definitions but not formalised in a cost model).
* `cor_numbers_a` : `T_{B_0} = T_*` (the threshold of `def:gadget` for the five-clique gadget) is
  the root in `(2.09823273, 2.09823274)` of `2T⁵ - 36T³ + 35T² + 42T + 9`.
-/

namespace IsingMinusTwo.ThmD

open Finset IsingMinusTwo.Threshold IsingMinusTwo.Lattice IsingMinusTwo.Relay IsingMinusTwo.Hard IsingMinusTwo.Ladder IsingMinusTwo.LadderMat

variable (B : Gad) (G : Cubic) (len : Fin G.m → ℕ)

/-- Degree of a vertex of `H(G)` (sum of its row; `H` has entries `0/1` when `B` does). -/
def degH (x : VH B G len) : ℤ := ∑ y, AH B G len x y

lemma sum_pcnt_row (x : VH B G len) :
    ∑ y, pcnt B G len x y = ∑ e, ∑ i ∈ range (len e),
      ((if pos B G len e i = x then (1 : ℤ) else 0) + if pos B G len e (i + 1) = x then 1 else 0) := by
  have := sum_pcnt (B := B) (G := G) (len := len) (R := ℤ)
    (fun x' _ => if x' = x then (1 : ℤ) else 0)
  simp only [Int.cast_id, mul_ite, mul_one, mul_zero] at this
  rw [Finset.sum_comm] at this
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, if_true] using this

lemma deg_H_inr (hp : Function.Injective B.p) (e0 : Fin G.m) (j : Fin (len e0 - 1)) :
    degH B G len (.inr ⟨e0, j⟩) = 2 := by
  have hj := j.isLt
  unfold degH AH
  rw [Finset.sum_add_distrib]
  have h1 : ∑ y, gadOf B G len B.A (.inr ⟨e0, j⟩) y = 0 := by
    refine Finset.sum_eq_zero fun y _ => ?_; rcases y with _ | _ <;> rfl
  rw [h1, zero_add, sum_pcnt_row]
  simp only [Finset.sum_add_distrib]
  rw [sum_single2 (fun e i => if pos B G len e i = .inr ⟨e0, j⟩ then (1 : ℤ) else 0) e0 (j.val + 1)
      (by omega),
    sum_single2 (fun e i => if pos B G len e (i + 1) = .inr ⟨e0, j⟩ then (1 : ℤ) else 0) e0 j.val
      (by omega)]
  · have c1 : pos B G len e0 (j.val + 1) = .inr ⟨e0, j⟩ := by
      rw [pos_mid e0 (by omega) (by omega)]; rfl
    rw [if_pos c1]; norm_num
  · intro e i _ h
    simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at h
    have := pos_inr h.1; omega
  · intro e i _ h
    simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at h
    exact pos_inr h.1

lemma deg_H_inl (hp : Function.Injective B.p) (hlen : ∀ e, 2 ≤ len e) (u : Fin G.n) (a : B.V) :
    degH B G len (.inl (u, a)) = ∑ b, B.A a b + if a ∈ Set.range B.p then 1 else 0 := by
  unfold degH AH
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [gadOf, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hv; simp [Ne.symm hv]
    · simp
  · rw [sum_pcnt_row]
    have hz : ∀ e, ∑ i ∈ range (len e),
        ((if pos B G len e i = .inl (u, a) then (1 : ℤ) else 0) +
          if pos B G len e (i + 1) = .inl (u, a) then 1 else 0) =
        (if endV B G e 0 = (u, a) then 1 else 0) + (if endV B G e 1 = (u, a) then 1 else 0) := by
      intro e
      have hL := hlen e
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single 0]
        · rw [pos_zero]; simp
        · intro i hi h0
          rw [Finset.mem_range] at hi
          rw [pos_mid e (by omega) hi]; simp
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [Finset.sum_eq_single (len e - 1)]
        · rw [show len e - 1 + 1 = len e by omega, pos_len e (by omega)]; simp
        · intro i hi h0
          rw [Finset.mem_range] at hi
          rw [pos_mid e (by omega) (by omega)]; simp
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    simp only [hz]
    rw [show (∑ e, ((if endV B G e 0 = (u, a) then (1 : ℤ) else 0) +
        if endV B G e 1 = (u, a) then 1 else 0)) =
        ∑ u', ∑ k, (if ((u', B.p k) : Fin G.n × B.V) = (u, a) then (1 : ℤ) else 0) from
      ends_sum G (fun ui => if ((ui.1, B.p ui.2) : Fin G.n × B.V) = (u, a) then (1 : ℤ) else 0)]
    rw [Finset.sum_eq_single u]
    · simp only [Prod.mk.injEq, true_and]
      by_cases ha : a ∈ Set.range B.p
      · obtain ⟨k, rfl⟩ := ha
        rw [if_pos ⟨k, rfl⟩, Finset.sum_eq_single k]
        · simp
        · intro k' _ hk; rw [if_neg]; intro h; exact hk (hp h)
        · simp
      · rw [if_neg ha]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [if_neg]; intro h; exact ha ⟨k, h⟩
    · intro v _ hv; refine Finset.sum_eq_zero fun k _ => ?_; simp [hv]
    · simp

/-! ### The gadgets `B_k` are graphs -/

lemma Bk_symm : ∀ k (u v : (Bk k).V), (Bk k).A u v = (Bk k).A v u
  | 0, u, v => by
    have h : ∀ u v : Fin 6, A0 u v = A0 v u := by decide
    exact h u v
  | k + 1, .inl u, .inl v => Bk_symm k u v
  | k + 1, .inl u, .inr (t, i) => by
    show (ext (Bk k)).A (.inl u) (.inr (t, i)) = (ext (Bk k)).A (.inr (t, i)) (.inl u)
    rw [ext_A_lr, ext_A_rl]
  | k + 1, .inr (t, i), .inl u => by
    show (ext (Bk k)).A (.inr (t, i)) (.inl u) = (ext (Bk k)).A (.inl u) (.inr (t, i))
    rw [ext_A_lr, ext_A_rl]
  | k + 1, .inr x, .inr y => by
    show (ext (Bk k)).A (.inr x) (.inr y) = (ext (Bk k)).A (.inr y) (.inr x)
    rw [ext_A_rr, ext_A_rr]; simp [eq_comm]

lemma Bk_diag : ∀ k (u : (Bk k).V), (Bk k).A u u = 0
  | 0, u => by
    have h : ∀ u : Fin 6, A0 u u = 0 := by decide
    exact h u
  | k + 1, .inl u => Bk_diag k u
  | k + 1, .inr x => by
    show (ext (Bk k)).A (.inr x) (.inr x) = 0
    rw [ext_A_rr]; simp

lemma Bk_signed (k : ℕ) : IsingMinusTwo.Gap.IsSigned (Bk k).A :=
  ⟨Bk_symm k, Bk_diag k, fun u v => by rcases A01 k u v with h | h <;> simp [h]⟩

/-- **Theorem D.** Let `T_∞ ∈ (2.0851684, 2.0851685)` be the unique root in `(2,∞)` of
`4T⁴+11T³-26T²-27T-6`. For every `T > T_∞` there are `k` (the gadget `B_k`, rigid with
`c₀ = 4 + 6k`) and `L₀` such that for every port-labelled cubic multigraph `G` on `n` vertices
the graph `H = H(G)` (with the lengths `lenOf`):
* is a graph (symmetric, zero diagonal, entries `0/1`) of maximum degree `≤ 6`;
* has `TI + A_H ≻ 0`, i.e. `λ_min(A_H) > -T`;
* has `|V(H)| ≤ n |V(B_k)| + m L₀`, `2m = 3n`;
* satisfies `frust2_H(s) ≥ 2(n c₀ + uncut_G(σ(s)))` for every colouring `s` (`σ = backMap`),
  and every cut `σ` of `G` lifts to `s` with `frust2_H(s) = 2(n c₀ + uncut_G(σ))`
  (`frust2` counts ordered pairs; the uncut edges of `H` are `frust2_H / 2`).
So minimum uncut edges are preserved up to the constant `n c₀`, which is the reduction behind the
NP- and APX-hardness of Max-Cut on these graphs (given [AK00] for cubic graphs). -/
theorem thmD : ∃ Tinf : ℝ, (20851684 / 10000000 : ℝ) < Tinf ∧ Tinf < 20851685 / 10000000 ∧
    pquart Tinf = 0 ∧ (∀ T, 2 < T → pquart T = 0 → T = Tinf) ∧
    ∀ T, Tinf < T → ∃ (k : ℕ) (xs : Fin 3 → ℤ) (L₀ : ℕ), 2 ≤ L₀ ∧ ∀ G : Cubic,
      let len := lenOf G xs L₀
      (∀ x y, AH (Bk k) G len x y = AH (Bk k) G len y x) ∧
      (∀ x, AH (Bk k) G len x x = 0) ∧
      (∀ x y, AH (Bk k) G len x y = 0 ∨ AH (Bk k) G len x y = 1) ∧
      (∀ x, degH (Bk k) G len x ≤ 6) ∧
      (∀ z : VH (Bk k) G len → ℝ, z ≠ 0 →
          0 < qf (fun x y => (AH (Bk k) G len x y : ℝ)) z + T * ∑ x, z x ^ 2) ∧
      Fintype.card (VH (Bk k) G len) ≤ G.n * Fintype.card (Bk k).V + G.m * L₀ ∧
      2 * G.m = 3 * G.n ∧
      (∀ s, IsSpin s → 2 * (G.n * (4 + 6 * k) + G.uncut (backMap xs s)) ≤
          frust2 (AH (Bk k) G len) s) ∧
      (∀ σ : Fin G.n → ℤ, (∀ u, σ u = 1 ∨ σ u = -1) →
          ∃ s, IsSpin s ∧ frust2 (AH (Bk k) G len) s = 2 * (G.n * (4 + 6 * k) + G.uncut σ)) := by
  obtain ⟨-, -, -, Tinf, hlo, hhi, hq, huniq, -, hlim, -⟩ := thm_ladder
  refine ⟨Tinf, hlo, hhi, hq, huniq, fun T hT => ?_⟩
  obtain ⟨k, hk⟩ := (Filter.Tendsto.eventually_lt_const hT hlim).exists
  have hT2 : 2 < T := by linarith
  obtain ⟨hrig, -, hmin, hdeg, -⟩ := lem_relay k
  obtain ⟨xs, m₀, L₀, hL₀, hxs, ⟨s0, hs0, hm0⟩, hm0min, hall⟩ :=
    thm_hard (Bk k) (Bk_signed k) (ports_inj k) hrig hT2 hk
  have hm : m₀ = 2 * (4 + 6 * k) := by
    obtain ⟨⟨s1, hs1, h1⟩, h2⟩ := (⟨(lem_relay k).2.1, (lem_relay k).2.2.1⟩ :
      (∃ s, IsSpin s ∧ frust2 (Bk k).A s = 2 * (4 + 6 * k)) ∧
        ∀ s, IsSpin s → 2 * (4 + 6 * k) ≤ frust2 (Bk k).A s)
    have := hm0min s1 hs1; have := h2 s0 hs0; omega
  refine ⟨k, xs, L₀, hL₀, fun G => ?_⟩
  obtain ⟨hlo', -, hsig, hpd, hlow, hup, hcard, hcnt⟩ := hall G
  have hlen2 : ∀ e, 2 ≤ lenOf G xs L₀ e := fun e => by rcases hlo' e with h | h <;> omega
  refine ⟨hsig.1, hsig.2.1, fun x y => AH_unsigned (Bk k) G _
      (fun a b => A01 k a b) (ports_inj k) hlen2 x y, fun x => ?_, hpd, hcard, hcnt, ?_, ?_⟩
  · rcases x with ⟨u, a⟩ | ⟨e0, j⟩
    · rw [deg_H_inl _ _ _ (ports_inj k) hlen2]
      have := hdeg a
      show deg (Bk k) a + _ ≤ 6
      split_ifs with h
      · exact this.2 h
      · linarith [this.1]
    · rw [deg_H_inr _ _ _ (ports_inj k)]; norm_num
  · intro s hs; have := hlow s hs; rw [hm] at this; linarith
  · intro σ hσ; obtain ⟨s, hs, h⟩ := hup σ hσ; exact ⟨s, hs, by rw [h, hm]; ring⟩

/-- **`cor:numbers` (a).** The threshold `T_{B_0}` of the five-clique gadget (`def:gadget`) is
a root of `2T⁵ - 36T³ + 35T² + 42T + 9` in `(2.09823273, 2.09823274)`. -/
theorem cor_numbers_a : quint (thresh (Bk 0).A (Bk 0).p) = 0 ∧
    (209823273 / 100000000 : ℝ) < thresh (Bk 0).A (Bk 0).p ∧
    thresh (Bk 0).A (Bk 0).p < 209823274 / 100000000 := by
  obtain ⟨T0, h2, -, hchar, hq, hlo, hhi⟩ := five_clique_threshold
  have : thresh (Bk 0).A (Bk 0).p = T0 := thresh_Bk 0 T0 h2 (fun T hT => hchar T hT)
  rw [this]; exact ⟨hq, hlo, hhi⟩

end IsingMinusTwo.ThmD

#print axioms IsingMinusTwo.ThmD.thmD
#print axioms IsingMinusTwo.ThmD.cor_numbers_a
