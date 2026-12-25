/-
# Part I — the monotone reduction (`prop:red01`, `prop:redR`)
-/
import BoundedCoefficients.L_Bool

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace BoundedCoefficients

namespace Circ

variable {E : Type} [DecidableEq E]

/-! ### `size ≤ wires + 1` -/

/-- The `k`-th argument of a gate. -/
def child : Circ E → ℕ → Circ E
  | var e, _ => var e
  | max a _, 0 => a
  | max _ b, _ => b
  | add a _, 0 => a
  | add _ b, _ => b
  | neg a, _ => a

theorem arity_le_two (C : Circ E) : arity C ≤ 2 := by cases C <;> simp [arity]

theorem exists_parent (C : Circ E) :
    ∀ u ∈ subs C, u ≠ C → ∃ p ∈ subs C, ∃ k < arity p, child p k = u := by
  induction C with
  | var e => intro u hu hne; simp [subs] at hu; exact absurd hu hne
  | max a b ha hb =>
    intro u hu hne
    simp only [subs, mem_insert, mem_union] at hu
    rcases hu with h | hu | hu
    · exact absurd h hne
    · by_cases h : u = a
      · exact ⟨max a b, mem_subs_self _, 0, by simp [arity], by simp [child, h]⟩
      · obtain ⟨p, hp, k, hk, hc⟩ := ha u hu h
        exact ⟨p, by simp [subs, hp], k, hk, hc⟩
    · by_cases h : u = b
      · exact ⟨max a b, mem_subs_self _, 1, by simp [arity], by simp [child, h]⟩
      · obtain ⟨p, hp, k, hk, hc⟩ := hb u hu h
        exact ⟨p, by simp [subs, hp], k, hk, hc⟩
  | add a b ha hb =>
    intro u hu hne
    simp only [subs, mem_insert, mem_union] at hu
    rcases hu with h | hu | hu
    · exact absurd h hne
    · by_cases h : u = a
      · exact ⟨add a b, mem_subs_self _, 0, by simp [arity], by simp [child, h]⟩
      · obtain ⟨p, hp, k, hk, hc⟩ := ha u hu h
        exact ⟨p, by simp [subs, hp], k, hk, hc⟩
    · by_cases h : u = b
      · exact ⟨add a b, mem_subs_self _, 1, by simp [arity], by simp [child, h]⟩
      · obtain ⟨p, hp, k, hk, hc⟩ := hb u hu h
        exact ⟨p, by simp [subs, hp], k, hk, hc⟩
  | neg a ha =>
    intro u hu hne
    simp only [subs, mem_insert] at hu
    rcases hu with h | hu
    · exact absurd h hne
    · by_cases h : u = a
      · exact ⟨neg a, mem_subs_self _, 0, by simp [arity], by simp [child, h]⟩
      · obtain ⟨p, hp, k, hk, hc⟩ := ha u hu h
        exact ⟨p, by simp [subs, hp], k, hk, hc⟩

/-- A circuit has at most `W + 1` gates. -/
theorem size_le_wires_succ (C : Circ E) : size C ≤ wires C + 1 := by
  classical
  let slots := (subs C).sigma (fun p => range (arity p))
  have hslots : slots.card = wires C := by simp [slots, wires, card_sigma]
  have hsub : subs C ⊆ insert C (slots.image (fun x => child x.1 x.2)) := by
    intro u hu
    by_cases h : u = C
    · simp [h]
    · obtain ⟨p, hp, k, hk, hc⟩ := exists_parent C u hu h
      refine mem_insert_of_mem (mem_image.2 ⟨⟨p, k⟩, ?_, hc⟩)
      simp [slots, hp, hk]
  calc size C ≤ (insert C (slots.image (fun x => child x.1 x.2))).card := card_le_card hsub
    _ ≤ (slots.image (fun x => child x.1 x.2)).card + 1 := card_insert_le _ _
    _ ≤ slots.card + 1 := by gcongr; exact card_image_le
    _ = wires C + 1 := by rw [hslots]

/-! ### Natural-valued rails on graphs -/

/-- `(g⁺(𝟙_G,0), g⁻(𝟙_G,0))` as natural numbers. -/
def nrail (G : Finset E) : Circ E → ℕ × ℕ
  | var e => (if e ∈ G then 1 else 0, 0)
  | max a b => (Max.max (nrail G a).1 (nrail G b).1, Min.min (nrail G a).2 (nrail G b).2)
  | add a b => ((nrail G a).1 + (nrail G b).1, (nrail G a).2 + (nrail G b).2)
  | neg a => ((nrail G a).2, (nrail G a).1)

theorem rail_ind (G : Finset E) (C : Circ E) :
    rail (fun e => if e ∈ G then (1 : ℝ) else 0) 0 C = (((nrail G C).1 : ℝ), ((nrail G C).2 : ℝ)) := by
  induction C with
  | var e => simp only [rail, nrail, Pi.zero_apply]; split_ifs <;> simp
  | max a b ha hb => simp only [rail, nrail, ha, hb]; push_cast; rfl
  | add a b ha hb => simp only [rail, nrail, ha, hb]; push_cast; rfl
  | neg a ha => simp only [rail, nrail, ha]

theorem nrail_mono {G H : Finset E} (h : G ⊆ H) (C : Circ E) :
    (nrail G C).1 ≤ (nrail H C).1 ∧ (nrail G C).2 ≤ (nrail H C).2 := by
  induction C with
  | var e =>
    simp only [nrail, le_refl, and_true]
    split_ifs with h1 h2 <;> first | omega | exact absurd (h h1) h2
  | max a b ha hb => simp only [nrail]; omega
  | add a b ha hb => simp only [nrail]; omega
  | neg a ha => simp only [nrail]; omega

/-! ### The threshold circuit -/

/-- `OR_{i ≤ k} f(i)`. -/
def orChain (f : ℕ → BCirc E) : ℕ → BCirc E
  | 0 => f 0
  | k + 1 => BCirc.or (orChain f k) (f (k + 1))

/-- Threshold bits `T_{g^±,t} = [g^±(x,0) ≥ t]` (sign `true` = `+`). -/
def thr : Circ E → Bool → ℕ → BCirc E
  | var _, true, 0 => BCirc.tt
  | var e, true, 1 => BCirc.var e
  | var _, true, _ + 2 => BCirc.ff
  | var _, false, 0 => BCirc.tt
  | var _, false, _ + 1 => BCirc.ff
  | max a b, true, t => BCirc.or (thr a true t) (thr b true t)
  | max a b, false, t => BCirc.and (thr a false t) (thr b false t)
  | add a b, s, t => orChain (fun i => BCirc.and (thr a s i) (thr b s (t - i))) t
  | neg a, s, t => thr a (!s) t

/-- Selects a rail. -/
def sel (s : Bool) (p : ℕ × ℕ) : ℕ := if s then p.1 else p.2

theorem eval_orChain (G : Finset E) (f : ℕ → BCirc E) (k : ℕ) :
    (orChain f k).eval G = true ↔ ∃ i ≤ k, (f i).eval G = true := by
  induction k with
  | zero => simp [orChain]
  | succ k ih =>
    simp only [orChain, BCirc.eval, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨k + 1, le_rfl, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_or_ge i (k + 1) with h' | h'
      · exact Or.inl ⟨i, by omega, h⟩
      · have : i = k + 1 := by omega
        subst this; exact Or.inr h

theorem eval_thr (G : Finset E) (C : Circ E) :
    ∀ s t, (thr C s t).eval G = true ↔ t ≤ sel s (nrail G C) := by
  induction C with
  | var e =>
    intro s t
    rcases s with _ | _ <;> rcases t with _ | _ | t <;> simp [thr, BCirc.eval, sel, nrail] <;> split_ifs <;> simp_all
  | max a b ha hb =>
    intro s t
    rcases s with _ | _
    · simp [thr, BCirc.eval, sel, nrail, ha, hb]
    · simp [thr, BCirc.eval, sel, nrail, ha, hb]
  | add a b ha hb =>
    intro s t
    rw [thr, eval_orChain]
    simp only [BCirc.eval, Bool.and_eq_true, ha, hb]
    rcases s with _ | _ <;> simp only [sel, nrail] <;> simp
    · constructor
      · rintro ⟨i, hi, h1, h2⟩; omega
      · intro h; exact ⟨Min.min t (nrail G a).2, min_le_left _ _, min_le_right _ _, by omega⟩
    · constructor
      · rintro ⟨i, hi, h1, h2⟩; omega
      · intro h; exact ⟨Min.min t (nrail G a).1, min_le_left _ _, min_le_right _ _, by omega⟩
  | neg a ha =>
    intro s t
    rw [thr, ha]
    rcases s with _ | _ <;> simp [sel, nrail]

/-! ### Size of the threshold circuit -/

/-- New nodes created for the gate `u` (thresholds `≤ T`). -/
def newNodes (T : ℕ) : Circ E → Finset (BCirc E)
  | var e => {BCirc.tt, BCirc.ff, BCirc.var e}
  | max a b => ((univ : Finset Bool) ×ˢ range (T + 1)).image (fun st => thr (max a b) st.1 st.2)
  | add a b =>
      ((univ : Finset Bool) ×ˢ range (T + 1) ×ˢ range (T + 1)).image
        (fun x => orChain (fun i => BCirc.and (thr a x.1 i) (thr b x.1 (x.2.1 - i))) x.2.2) ∪
      ((univ : Finset Bool) ×ˢ range (T + 1) ×ˢ range (T + 1)).image
        (fun x => BCirc.and (thr a x.1 x.2.2) (thr b x.1 (x.2.1 - x.2.2)))
  | neg _ => ∅

/-- All nodes. -/
def nodes (T : ℕ) (C : Circ E) : Finset (BCirc E) := (subs C).biUnion (newNodes T)

theorem card_newNodes (T : ℕ) (u : Circ E) : (newNodes T u).card ≤ 4 * (T + 1) ^ 2 := by
  cases u with
  | var e =>
    have : 1 ≤ (T + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact (card_le_three).trans (by omega)
  | max a b =>
    refine card_image_le.trans ?_
    simp only [card_product, card_univ, Fintype.card_bool, card_range]; nlinarith
  | add a b =>
    refine (card_union_le _ _).trans ?_
    refine (add_le_add card_image_le card_image_le).trans ?_
    simp only [card_product, card_univ, Fintype.card_bool, card_range]; nlinarith
  | neg a => simp [newNodes]

theorem card_nodes (T : ℕ) (C : Circ E) : (nodes T C).card ≤ 4 * (T + 1) ^ 2 * size C := by
  unfold nodes size
  refine card_biUnion_le.trans ?_
  refine (sum_le_card_nsmul _ _ _ fun u _ => card_newNodes T u).trans ?_
  rw [smul_eq_mul, mul_comm]

theorem subs_orChain (f : ℕ → BCirc E) (k : ℕ) (S : Finset (BCirc E))
    (hS : ∀ j ≤ k, orChain f j ∈ S) (hf : ∀ i ≤ k, BCirc.subs (f i) ⊆ S) :
    BCirc.subs (orChain f k) ⊆ S := by
  induction k with
  | zero => exact hf 0 le_rfl
  | succ k ih =>
    simp only [orChain, BCirc.subs]
    refine insert_subset (hS (k + 1) le_rfl) (union_subset ?_ (hf (k + 1) le_rfl))
    exact ih (fun j hj => hS j (by omega)) (fun i hi => hf i (by omega))

theorem nodes_mono {T : ℕ} {a C : Circ E} (h : subs a ⊆ subs C) : nodes T a ⊆ nodes T C := by
  intro x hx
  simp only [nodes, mem_biUnion] at hx ⊢
  obtain ⟨u, hu, hx⟩ := hx
  exact ⟨u, h hu, hx⟩

theorem subs_thr (T : ℕ) (C : Circ E) : ∀ s t, t ≤ T → BCirc.subs (thr C s t) ⊆ nodes T C := by
  have hnew : ∀ u : Circ E, newNodes T u ⊆ nodes T u := fun u x hx => by
    simp only [nodes, mem_biUnion]; exact ⟨u, mem_subs_self u, hx⟩
  induction C with
  | var e =>
    intro s t _
    have : thr (var e) s t ∈ newNodes T (var e) := by
      rcases s with _ | _ <;> rcases t with _ | _ | t <;> simp [thr, newNodes]
    have h2 : BCirc.subs (thr (var e) s t) = {thr (var e) s t} := by
      rcases s with _ | _ <;> rcases t with _ | _ | t <;> simp [thr, BCirc.subs]
    rw [h2, singleton_subset_iff]; exact hnew _ this
  | max a b ha hb =>
    intro s t ht
    have sa : nodes T a ⊆ nodes T (max a b) := nodes_mono (by intro x hx; simp [subs, hx])
    have sb : nodes T b ⊆ nodes T (max a b) := nodes_mono (by intro x hx; simp [subs, hx])
    have hroot : thr (max a b) s t ∈ nodes T (max a b) :=
      hnew _ (mem_image.2 ⟨(s, t), by simp [mem_range]; omega, rfl⟩)
    rcases s with _ | _
    · simp only [thr, BCirc.subs] at hroot ⊢
      exact insert_subset hroot (union_subset ((ha false t ht).trans sa) ((hb false t ht).trans sb))
    · simp only [thr, BCirc.subs] at hroot ⊢
      exact insert_subset hroot (union_subset ((ha true t ht).trans sa) ((hb true t ht).trans sb))
  | add a b ha hb =>
    intro s t ht
    have sa : nodes T a ⊆ nodes T (add a b) := nodes_mono (by intro x hx; simp [subs, hx])
    have sb : nodes T b ⊆ nodes T (add a b) := nodes_mono (by intro x hx; simp [subs, hx])
    rw [thr]
    apply subs_orChain
    · intro j hj
      refine hnew _ (mem_union_left _ (mem_image.2 ⟨(s, t, j), by simp [mem_range]; omega, rfl⟩))
    · intro i hi
      simp only [BCirc.subs]
      refine insert_subset (hnew _ (mem_union_right _ (mem_image.2 ⟨(s, t, i), by simp [mem_range]; omega, rfl⟩)))
        (union_subset ((ha s i (by omega)).trans sa) ((hb s (t - i) (by omega)).trans sb))
  | neg a ha =>
    intro s t ht
    rw [thr]
    exact (ha _ t ht).trans (nodes_mono (by intro x hx; simp [subs, hx]))

theorem size_thr (C : Circ E) (T : ℕ) : BCirc.size (thr C true T) ≤ 4 * (T + 1) ^ 2 * (wires C + 1) :=
  (card_le_card (subs_thr T C true T le_rfl)).trans ((card_nodes T C).trans
    (Nat.mul_le_mul_left _ (size_le_wires_succ C)))

end Circ

/-! ### `prop:red01` and `prop:redR` -/

variable {n : ℕ}

/-- `h` separates with slack `κ`. -/
def SeparatesWithSlack (n : ℕ) (h : Finset (Fin n × Fin n) → Prop) (κ : ℕ) : Prop :=
  (∀ G, HasPM G → h G) ∧ (∀ G, nu G + κ < n → ¬ h G)

theorem ind_eq (G : Finset (Fin n × Fin n)) : ind G = fun e => if e ∈ G then (1 : ℝ) else 0 := rfl

theorem posRail_ind (C : Circ (Fin n × Fin n)) (G : Finset (Fin n × Fin n)) :
    Circ.posRail C (ind G) = (Circ.nrail G C).1 := by
  simp [Circ.posRail, ind_eq, Circ.rail_ind]

/-- The Boolean function `[C'(𝟙_G) ≥ n]` is computed by the threshold circuit. -/
theorem eval_thr_out (C : Circ (Fin n × Fin n)) (G : Finset (Fin n × Fin n)) :
    (Circ.thr C true n).eval G = decide ((n : ℝ) ≤ Circ.posRail C (ind G)) := by
  have := Circ.eval_thr G C true n
  simp only [Circ.sel, if_true] at this
  rw [posRail_ind]
  by_cases h : n ≤ (Circ.nrail G C).1
  · rw [this.2 h]; simp [h]
  · have h' : (Circ.thr C true n).eval G = false := by
      cases hh : (Circ.thr C true n).eval G
      · rfl
      · exact absurd (this.1 hh) h
    rw [h']; simp only [Bool.false_eq, decide_eq_false_iff_not, Nat.cast_le]; exact h

/-- **`prop:red01`** (monotone reduction, `0/1` inputs).  If `C(𝟙_G) = ν(G)` for all `G` and
`κ = min(η, Δ - n)`, then `h(G) = [C'(𝟙_G) ≥ n]` is monotone, separates with slack `κ`, and is
computed by a monotone Boolean circuit with at most `4(n+1)²(W+1)` nodes, hence (for `n, W ≥ 1`)
at most `c₀ W n²` gates with `c₀ = 32`. -/
theorem prop_red01 (C : Circ (Fin n × Fin n)) (hC : ∀ G, Circ.eval (ind G) C = nu G) :
    let h : Finset (Fin n × Fin n) → Prop := fun G => (n : ℝ) ≤ Circ.posRail C (ind G)
    (∀ G H, G ⊆ H → h G → h H) ∧
    SeparatesWithSlack n h (Min.min (Circ.negDeg C) (Circ.deg C - n)) ∧
    ∃ B : BCirc (Fin n × Fin n), (∀ G, B.eval G = decide (h G)) ∧
      B.size ≤ 4 * (n + 1) ^ 2 * (Circ.wires C + 1) := by
  intro h
  refine ⟨?_, ⟨?_, ?_⟩, Circ.thr C true n, eval_thr_out C, Circ.size_thr C n⟩
  · intro G H hGH hG
    simp only [h, posRail_ind] at hG ⊢
    exact hG.trans (by exact_mod_cast (Circ.nrail_mono hGH C).1)
  · intro G hG
    simp only [h]
    have := (Circ.lem_sandwich C).2.2.2.2 (ind G) (ind_inCube G)
    rw [hC, nu_of_HasPM hG] at this
    exact this.1
  · intro G hlt hG
    simp only [h] at hG
    have hb := (Circ.sandwich_b (ind_inCube G) C).1
    have hc := (Circ.sandwich_c (ind_inCube G) C).1
    rw [hC] at hb hc
    have hb' : (Circ.rail (ind G) 0 C).1 = Circ.posRail C (ind G) := rfl
    rw [hb'] at hb hc
    have h1 : (n : ℝ) ≤ nu G + Circ.negDeg C := by linarith
    have h2 : (2 * n : ℝ) ≤ nu G + Circ.deg C := by linarith
    have h1' : n ≤ nu G + Circ.negDeg C := by exact_mod_cast h1
    have h2' : 2 * n ≤ nu G + Circ.deg C := by exact_mod_cast h2
    have := nu_le G
    omega

/-- **`prop:redR`** (monotone reduction, exact circuits).  If `C` computes `f_n` on `ℝ^{n×n}`, the
conclusion of `prop:red01` holds with `κ = min(η, ⌊(Δ-n)/2⌋)` (for the positive rail of the graded
normal form `C°`, whose wires are at most those of `C`). -/
theorem prop_redR (C : Circ (Fin n × Fin n)) (hC : ∀ w, Circ.eval w C = assign n w) :
    ∃ Co : Circ (Fin n × Fin n), Circ.wires Co ≤ Circ.wires C ∧
    let h : Finset (Fin n × Fin n) → Prop := fun G => (n : ℝ) ≤ Circ.posRail Co (ind G)
    (∀ G H, G ⊆ H → h G → h H) ∧
    SeparatesWithSlack n h (Min.min (Circ.negDeg C) ((Circ.deg C - n) / 2)) ∧
    ∃ B : BCirc (Fin n × Fin n), (∀ G, B.eval G = decide (h G)) ∧
      B.size ≤ 4 * (n + 1) ^ 2 * (Circ.wires C + 1) := by
  obtain ⟨C', hex, -, hw, hdeg, -, hneg, -, -, hg, hbd, -, -⟩ := Circ.prop_graded C hC
  refine ⟨C', hw, ?_⟩
  intro h
  have hC' : ∀ G, Circ.eval (ind G) C' = nu G := fun G => by rw [hex, assign_ind]
  obtain ⟨hmono, ⟨hpm, -⟩, B, hB, hsize⟩ := prop_red01 C' hC'
  refine ⟨hmono, ⟨hpm, ?_⟩, B, hB, hsize.trans (Nat.mul_le_mul_left _ (by omega))⟩
  intro G hlt hG
  simp only [h] at hG
  have hτ : Circ.tau C' = n := by simp [Circ.tau, hbd]
  have hgs := (Circ.lem_gsandwich (ind_inCube G) C' hg).1
  have hb := (Circ.sandwich_b (ind_inCube G) C').1
  rw [hC'] at hb hgs
  have hb' : (Circ.rail (ind G) 0 C').1 = Circ.posRail C' (ind G) := rfl
  rw [hb', hτ] at hgs
  rw [hb'] at hb
  have h1 : (n : ℝ) ≤ nu G + Circ.negDeg C' := by linarith
  have h2 : (3 * n : ℝ) ≤ 2 * nu G + Circ.deg C' := by push_cast at hgs ⊢; linarith
  have h1' : n ≤ nu G + Circ.negDeg C' := by exact_mod_cast h1
  have h2' : 3 * n ≤ 2 * nu G + Circ.deg C' := by exact_mod_cast h2
  have hnu := nu_le G
  have hn' : Circ.negDeg C' ≤ Circ.negDeg C := hneg
  have hd' : Circ.deg C' ≤ Circ.deg C := hdeg
  clear hgs hb hτ hb' h1 h2 hB hsize hpm hmono hex hbd hg hC hC'
  omega

end BoundedCoefficients

#print axioms BoundedCoefficients.prop_red01
#print axioms BoundedCoefficients.prop_redR
