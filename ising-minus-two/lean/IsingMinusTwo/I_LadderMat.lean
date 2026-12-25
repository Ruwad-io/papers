import Mathlib
import IsingMinusTwo.I_Ladder
import IsingMinusTwo.I_Relay

/-!
# Article I — `thm:ladder` complete (relay-chain gadgets `B_k`, matrix level)

* `relay_sos` / `Q_Bk_nonneg` / `Q_Bk_witness` : SOS form of the relay inequality on the cells of
  `B_k` and a witness of equality; `qf_gMat_Bk` expresses `g_{B_k}(T)` through them.
* `gPos_Bk_iff` : `g_{B_k}(T) > 0 ↔ α_k(T) < a` (the cell recursion of the article).
* `thm_ladder` : **thm:ladder** in full: the threshold of `B_k` is characterised by the iff,
  `> 2`, attains `a = α_k`, strictly decreasing in `k`, converges to the unique root
  `T_∞ ∈ (2.0851684, 2.0851685)` of the quartic, and every `T > T_∞` is reached by some `k`.
-/

namespace IsingMinusTwo.LadderMat

noncomputable section

open IsingMinusTwo.Threshold IsingMinusTwo.Ladder IsingMinusTwo.Relay Finset

/-- `zᵀ A z` for a gadget. -/
def qfA (G : Gad) (z : G.V → ℝ) : ℝ := ∑ u, ∑ v, z u * (G.A u v : ℝ) * z v

/-- Port sum `S = Σ_i z(p_i)` and port square sum `P₂ = Σ_i z(p_i)²`. -/
def PS (G : Gad) (z : G.V → ℝ) : ℝ := ∑ i : Fin 3, z (G.p i)
def P2 (G : Gad) (z : G.V → ℝ) : ℝ := ∑ i : Fin 3, z (G.p i) ^ 2

/-- `Q^{x,y}(z) = zᵀ(TI + A)z - x S²/3 - y (P₂ - S²/3)`: subtraction `x` on the port mean
direction and `y` on the zero-sum port directions. -/
def Qxy (G : Gad) (T x y : ℝ) (z : G.V → ℝ) : ℝ :=
  qfA G z + T * ∑ u, z u ^ 2 - x * PS G z ^ 2 / 3 - y * (P2 G z - PS G z ^ 2 / 3)

lemma qfA_ext (G : Gad) (z : (ext G).V → ℝ) :
    qfA (ext G) z = qfA G (fun u => z (.inl u)) +
      ((∑ x : Fin 2 × Fin 3, z (.inr x)) ^ 2 - ∑ x : Fin 2 × Fin 3, z (.inr x) ^ 2) +
      2 * ∑ i : Fin 3, z (.inl (G.p i)) * z (.inr (0, i)) := by
  unfold qfA
  rw [sum_ext]
  simp only [sum_ext, Finset.sum_add_distrib, ext_A_ll, ext_A_rr]
  have hB : ∀ u : G.V, ∑ x : Fin 2 × Fin 3, z (.inl u) * ((ext G).A (.inl u) (.inr x) : ℝ) * z (.inr x) =
      ∑ i : Fin 3, if u = G.p i then z (.inl u) * z (.inr (0, i)) else 0 := by
    intro u
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [ext_A_lr]
    simp
  have hC : ∀ x : Fin 2 × Fin 3, ∑ u : G.V, z (.inr x) * ((ext G).A (.inr x) (.inl u) : ℝ) * z (.inl u) =
      if x.1 = 0 then z (.inl (G.p x.2)) * z (.inr x) else 0 := by
    rintro ⟨t, i⟩
    simp only [ext_A_rl]
    by_cases ht : t = 0
    · simp only [ht, true_and, if_true]
      rw [Finset.sum_eq_single (G.p i)]
      · simp; ring
      · intro b _ hb; simp [hb]
      · simp
    · simp [ht]
  have hD : ∑ x : Fin 2 × Fin 3, ∑ y : Fin 2 × Fin 3,
      z (.inr x) * (((if x = y then 0 else 1 : ℤ)) : ℝ) * z (.inr y) =
      (∑ x : Fin 2 × Fin 3, z (.inr x)) ^ 2 - ∑ x : Fin 2 × Fin 3, z (.inr x) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase _ (fun y => z (.inr x) * z (.inr y)) (Finset.mem_univ x)]
    rw [Finset.sum_congr rfl fun y hy => by rw [if_neg (Finset.ne_of_mem_erase hy).symm]]
    simp; ring
  simp only [hB, hC, hD]
  rw [Finset.sum_comm (f := fun u i => if u = G.p i then z (.inl u) * z (.inr (0, i)) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Fintype.sum_prod_type (f := fun x => if x.1 = 0 then z (.inl (G.p x.2)) * z (.inr x) else 0),
    Fin.sum_univ_two]
  simp
  ring

/-- The relay expression: `Q^{x,y}(ext G) - Q^{φ(x),1/(T-1)}(G)` in terms of the inputs `a`,
outputs `b` and old port values `w`. -/
def relayE (T x y : ℝ) (a b w : Fin 3 → ℝ) : ℝ :=
  (T - 1) * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) + (T - 1) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) +
      (a 0 + a 1 + a 2 + b 0 + b 1 + b 2) ^ 2 + 2 * (w 0 * a 0 + w 1 * a 1 + w 2 * a 2) -
      x * (b 0 + b 1 + b 2) ^ 2 / 3 - y * ((b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) - (b 0 + b 1 + b 2) ^ 2 / 3)
      + phi T x * (w 0 + w 1 + w 2) ^ 2 / 3 +
      (1 / (T - 1)) * ((w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) - (w 0 + w 1 + w 2) ^ 2 / 3)

/-- Sum-of-squares form of the relay expression (block elimination of the relay). -/
lemma relay_sos {T x y : ℝ} (hT : 2 < T) (hx1 : x ≤ 1) (a b w : Fin 3 → ℝ) :
    relayE T x y a b w =
      (T - 1) * ((a 0 - (a 0 + a 1 + a 2) / 3 + 1 / (T - 1) * (w 0 - (w 0 + w 1 + w 2) / 3)) ^ 2 +
        (a 1 - (a 0 + a 1 + a 2) / 3 + 1 / (T - 1) * (w 1 - (w 0 + w 1 + w 2) / 3)) ^ 2 +
        (a 2 - (a 0 + a 1 + a 2) / 3 + 1 / (T - 1) * (w 2 - (w 0 + w 1 + w 2) / 3)) ^ 2) +
      (T - 1 - y) * ((b 0 - (b 0 + b 1 + b 2) / 3) ^ 2 + (b 1 - (b 0 + b 1 + b 2) / 3) ^ 2 +
        (b 2 - (b 0 + b 1 + b 2) / 3) ^ 2) +
      ((T + 2 - x) * ((b 0 + b 1 + b 2) + 3 * (a 0 + a 1 + a 2) / (T + 2 - x)) ^ 2 +
        (T + 2 - 9 / (T + 2 - x)) * ((a 0 + a 1 + a 2) + phi T x * (w 0 + w 1 + w 2)) ^ 2) / 3 := by
  set A := a 0 + a 1 + a 2
  set B := b 0 + b 1 + b 2
  set W := w 0 + w 1 + w 2
  set ψ := 1 / (T - 1) with hψ
  set φ := phi T x with hφ
  have hT1 : 0 < T - 1 := by linarith
  have hψT : ψ * (T - 1) = 1 := by rw [hψ]; field_simp
  set s := T + 2 - x with hs
  have hs0 : 3 < s := by rw [hs]; linarith
  set D := T + 2 - 9 / s with hD
  have hD0 : D ≠ 0 := by have := phi_den_pos hT.le hx1; rw [hD, hs]; linarith
  have hφD : φ * D = 1 := by rw [hφ]; unfold phi; rw [← hs, ← hD]; field_simp
  have key : s * (B + 3 * A / s) ^ 2 + D * (A + φ * W) ^ 2 =
      (T + 2) * A ^ 2 + 6 * A * B + (T + 2 - x) * B ^ 2 + 2 * W * A + φ * W ^ 2 := by
    have hs' : s ≠ 0 := by linarith
    have e1 : s * (B + 3 * A / s) ^ 2 = s * B ^ 2 + 6 * A * B + 9 * A ^ 2 / s := by
      field_simp; ring
    have e2 : D * (A + φ * W) ^ 2 = D * A ^ 2 + 2 * (φ * D) * A * W + φ * (φ * D) * W ^ 2 := by
      ring
    rw [e1, e2, hφD, hD, hs]; field_simp; ring
  unfold relayE
  rw [← hψ, ← hφ]
  linear_combination
    (-(2 * (w 0 - W / 3) * (a 0 - A / 3) + ψ * (w 0 - W / 3) ^ 2) -
      (2 * (w 1 - W / 3) * (a 1 - A / 3) + ψ * (w 1 - W / 3) ^ 2) -
      (2 * (w 2 - W / 3) * (a 2 - A / 3) + ψ * (w 2 - W / 3) ^ 2)) * hψT - key / 3

lemma relay_nonneg {T x y : ℝ} (hT : 2 < T) (hx1 : x ≤ 1) (hy : y ≤ T - 1) (a b w : Fin 3 → ℝ) :
    0 ≤ relayE T x y a b w := by
  rw [relay_sos hT hx1]
  have hD1 : 1 ≤ T + 2 - 9 / (T + 2 - x) := phi_den_pos hT.le hx1
  have h1 : 0 ≤ T - 1 - y := by linarith
  have h2 : 0 < T + 2 - x := by linarith
  have h3 : 0 < T - 1 := by linarith
  have h4 : 0 < T + 2 - 9 / (T + 2 - x) := by linarith
  positivity

/-- Equality case: constant inputs/outputs chosen by back-substitution. -/
lemma relay_zero {T x y : ℝ} (hT : 2 < T) (hx1 : x ≤ 1) (c : ℝ) :
    relayE T x y (fun _ => -phi T x * c) (fun _ => phi T x * c * 3 / (T + 2 - x) )
      (fun _ => c) = 0 := by
  rw [relay_sos hT hx1]
  have h2 : T + 2 - x ≠ 0 := by linarith
  field_simp
  ring

/-- One relay step: `Q^{x,y}(B') ≥ Q^{φ(x), 1/(T-1)}(B)` for `B' = ext B`. -/
lemma Q_ext (G : Gad) (T x y : ℝ) (z : (ext G).V → ℝ) :
    Qxy (ext G) T x y z = Qxy G T (phi T x) (1 / (T - 1)) (fun u => z (.inl u)) +
      relayE T x y (fun i => z (.inr (0, i))) (fun i => z (.inr (1, i)))
        (fun i => z (.inl (G.p i))) := by
  unfold Qxy relayE PS P2
  rw [qfA_ext, sum_ext]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  have hp : ∀ i, (ext G).p i = Sum.inr (1, i) := fun _ => rfl
  simp only [hp]
  ring

lemma qfA_core (z : Fin 6 → ℝ) : qfA core z = 2 * (z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 0 * z 4 +
    z 1 * z 2 + z 1 * z 3 + z 1 * z 4 + z 2 * z 3 + z 2 * z 4 + z 3 * z 4) +
    2 * z 5 * (z 0 + z 1 + z 2) := by
  unfold qfA
  show ∑ u : Fin 6, ∑ v : Fin 6, z u * (A0 u v : ℝ) * z v = _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [A0]
  ring

lemma Q_core (T x y : ℝ) (z : Fin 6 → ℝ) (hT : 0 < T) :
    Qxy core T x y z =
      (T - 1 - y) * ((z 0 - (z 0 + z 1 + z 2) / 3) ^ 2 + (z 1 - (z 0 + z 1 + z 2) / 3) ^ 2 +
        (z 2 - (z 0 + z 1 + z 2) / 3) ^ 2) + (T - 1) * (z 3 - z 4) ^ 2 / 2 +
      (T + 1) / 2 * (z 3 + z 4 + 2 * (z 0 + z 1 + z 2) / (T + 1)) ^ 2 +
      T * (z 5 + (z 0 + z 1 + z 2) / T) ^ 2 + (aT T - x) * (z 0 + z 1 + z 2) ^ 2 / 3 := by
  unfold Qxy PS P2
  rw [qfA_core]
  have hp : ∀ i, core.p i = Fin.castLE (by norm_num) i := fun _ => rfl
  simp only [hp, Fin.sum_univ_three]
  show _ + T * ∑ u : Fin 6, z u ^ 2 - _ - _ = _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  unfold aT
  have h1 : T + 1 ≠ 0 := by linarith
  have h2 : T ≠ 0 := by linarith
  simp [Fin.castLE]
  field_simp
  ring

lemma Q_core_nonneg {T x y : ℝ} (hT : 2 < T) (hy : y ≤ T - 1) (hx : x ≤ aT T) (z : Fin 6 → ℝ) :
    0 ≤ Qxy core T x y z := by
  rw [Q_core T x y z (by linarith)]
  have h1 : 0 ≤ T - 1 - y := by linarith
  have h2 : 0 ≤ T - 1 := by linarith
  have h3 : 0 ≤ T := by linarith
  have h4 : 0 ≤ aT T - x := by linarith
  positivity

lemma iterate_phi_mem {T : ℝ} (hT : 2 ≤ T) : ∀ k x, x ≤ 1 → (phi T)^[k] x ≤ 1
  | 0, x, hx => hx
  | k + 1, x, hx => by
    rw [Function.iterate_succ_apply]
    exact iterate_phi_mem hT k _ (phi_mem hT hx).2

/-- Nonnegativity of `Q^{x,y}(B_k)` when `φ^k(x) ≤ a(T)`. -/
theorem Q_Bk_nonneg {T : ℝ} (hT : 2 < T) : ∀ k : ℕ, ∀ x y : ℝ, x ≤ 1 → y ≤ T - 1 →
    (phi T)^[k] x ≤ aT T → ∀ z, 0 ≤ Qxy (Bk k) T x y z
  | 0, x, y, _, hy, ha, z => Q_core_nonneg hT hy ha z
  | k + 1, x, y, hx, hy, ha, z => by
    let z' : (ext (Bk k)).V → ℝ := z
    have hQ : Qxy (Bk (k + 1)) T x y z = Qxy (ext (Bk k)) T x y z' := rfl
    rw [hQ, Q_ext]
    have hψ : 1 / (T - 1) ≤ T - 1 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have := Q_Bk_nonneg hT k (phi T x) (1 / (T - 1)) (phi_mem hT.le hx).2 hψ
      (by rwa [Function.iterate_succ_apply] at ha) (fun u => z (.inl u))
    have := relay_nonneg (y := y) hT hx hy (fun i => z (.inr (0, i))) (fun i => z (.inr (1, i)))
      (fun i => z' (.inl ((Bk k).p i)))
    linarith

/-- Equality vectors: for every `k`, `x ≤ 1`, `y` there is `z ≠ 0` with constant ports and
`Q^{x,y}(B_k)(z) = 3 (a(T) - φ^k(x))`. -/
theorem Q_Bk_witness {T : ℝ} (hT : 2 < T) : ∀ k : ℕ, ∀ x y : ℝ, x ≤ 1 →
    ∃ z : (Bk k).V → ℝ, z ≠ 0 ∧ (∀ i, z ((Bk k).p i) = z ((Bk k).p 0)) ∧
      Qxy (Bk k) T x y z = 3 * (aT T - (phi T)^[k] x)
  | 0, x, y, _ => by
    let z0 : Fin 6 → ℝ := ![1, 1, 1, -3 / (T + 1), -3 / (T + 1), -3 / T]
    refine ⟨z0, ?_, ?_, ?_⟩
    · intro h; have h0 : z0 0 = 0 := congrFun h 0
      simp [z0] at h0
    · intro i; fin_cases i <;> rfl
    · have hQ : Qxy (Bk 0) T x y z0 = Qxy core T x y z0 := rfl
      rw [hQ, Q_core T x y _ (by linarith)]
      have h1 : T + 1 ≠ 0 := by linarith
      have h2 : T ≠ 0 := by linarith
      simp [z0]
      field_simp
      ring
  | k + 1, x, y, hx => by
    obtain ⟨w, hw0, hwc, hwQ⟩ := Q_Bk_witness hT k (phi T x) (1 / (T - 1)) (phi_mem hT.le hx).2
    set c := w ((Bk k).p 0)
    let z : (ext (Bk k)).V → ℝ := fun v => match v with
      | .inl u => w u
      | .inr (t, _) => if t = 0 then -phi T x * c else phi T x * c * 3 / (T + 2 - x)
    refine ⟨z, ?_, ?_, ?_⟩
    · intro h; apply hw0; funext u; exact congrFun h (.inl u)
    · intro i; rfl
    · have hQ : Qxy (Bk (k + 1)) T x y z = Qxy (ext (Bk k)) T x y z := rfl
      rw [hQ, Q_ext, Function.iterate_succ_apply, ← hwQ]
      have e1 : (fun u => z (.inl u)) = w := rfl
      have e2 : (fun i => z (.inr (0, i))) = fun _ => -phi T x * c := rfl
      have e3 : (fun i => z (.inr (1, i))) = fun _ => phi T x * c * 3 / (T + 2 - x) := by
        funext i; show (if (1 : Fin 2) = 0 then _ else _) = _; simp
      have e4 : (fun i => z (.inl ((Bk k).p i))) = fun _ => c := funext hwc
      rw [e1, e2, e3, e4, relay_zero hT hx, add_zero]

lemma alpha_iter (T : ℝ) : ∀ k, alpha T k = (phi T)^[k] (rT T)
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', ← alpha_iter T k]; rfl

/-- `zᵀ(TI + A_{B_k} - r D_P) z = Q^{r,r}(z)`. -/
lemma qf_gMat_Bk (k : ℕ) (T : ℝ) (z : (Bk k).V → ℝ) :
    qf (gMat (Bk k).A (Bk k).p T) z = Qxy (Bk k) T (rT T) (rT T) z := by
  rw [qf_gMat]
  unfold Qxy PS P2 qfA qf
  have hinj := ports_inj k
  have : ∑ i, (if i ∈ Set.range (Bk k).p then z i ^ 2 else 0) = ∑ i : Fin 3, z ((Bk k).p i) ^ 2 := by
    rw [← Finset.sum_filter]
    have : Finset.univ.filter (fun i => i ∈ Set.range (Bk k).p) = Finset.univ.map ⟨_, hinj⟩ := by
      ext v; simp
    rw [this, Finset.sum_map]; rfl
  rw [this]
  have e : ∀ u v, z u * ((Bk k).A u v : ℝ) * z v = z u * ((Bk k).A u v : ℝ) * z v := fun _ _ => rfl
  ring_nf

/-- **`thm:ladder`, matrix part.** For `T > 2` and every `k`:
`g_{B_k}(T) > 0` (i.e. `TI + A_{B_k} - r(T) D_P ≻ 0`) iff `a(T) > α_k(T)`. -/
theorem gPos_Bk_iff (k : ℕ) {T : ℝ} (hT : 2 < T) :
    gPos (Bk k).A (Bk k).p T ↔ alpha T k < aT T := by
  constructor
  · intro hg
    by_contra hle; push Not at hle
    obtain ⟨z, hz0, -, hzQ⟩ := Q_Bk_witness hT k (rT T) (rT T) (rT_le_one hT.le)
    have h1 := hg z hz0
    rw [qf_gMat_Bk, hzQ, ← alpha_iter] at h1
    linarith
  · intro ha
    obtain ⟨Tk, hTk, -, -⟩ := ladder_thresholds
    obtain ⟨h2, -, hchar⟩ := hTk k
    have hlt : Tk k < T := (hchar T hT).mp ha
    set T' := (Tk k + T) / 2 with hT'
    have hT'2 : 2 < T' := by rw [hT']; linarith
    have hT'k : Tk k < T' := by rw [hT']; linarith
    have hT'T : T' < T := by rw [hT']; linarith
    have ha' : alpha T' k < aT T' := (hchar T' hT'2).mpr hT'k
    intro z hz
    have hnn : 0 ≤ qf (gMat (Bk k).A (Bk k).p T') z := by
      rw [qf_gMat_Bk]
      have := Q_Bk_nonneg hT'2 k (rT T') (rT T') (rT_le_one hT'2.le)
        (by have := rT_le_one hT'2.le; linarith) (by rw [← alpha_iter]; exact ha'.le) z
      exact this
    rw [qf_gMat] at hnn ⊢
    have hr : rT T < rT T' := rT_anti hT'2.le hT'T
    have hS : 0 < ∑ i, z i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
      have hi' : z i ≠ 0 := by simpa using hi
      exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => z i ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have hP : 0 ≤ ∑ i, (if i ∈ Set.range (Bk k).p then z i ^ 2 else 0) :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    nlinarith

/-- `T_{B_k}` (the threshold of `def:gadget`) equals the scalar threshold `T_k`. -/
theorem thresh_Bk (k : ℕ) (Tk : ℝ) (h2 : 2 < Tk)
    (hchar : ∀ T, 2 < T → (alpha T k < aT T ↔ Tk < T)) :
    thresh (Bk k).A (Bk k).p = Tk := by
  unfold thresh
  have : {T | 2 < T ∧ gPos (Bk k).A (Bk k).p T} = Set.Ioi Tk := by
    ext T
    simp only [Set.mem_setOf_eq, Set.mem_Ioi]
    constructor
    · rintro ⟨hT, hg⟩; exact (hchar T hT).mp ((gPos_Bk_iff k hT).mp hg)
    · intro hT
      have hT2 : 2 < T := by linarith
      exact ⟨hT2, (gPos_Bk_iff k hT2).mpr ((hchar T hT2).mpr hT)⟩
  rw [this, csInf_Ioi]

/-- **`thm:ladder` (complete).** For `T > 2`, `g_{B_k}(T) > 0 ⇔ a(T) > α_k(T)`; the thresholds
`T_{B_k}` (`thresh`, as in `def:gadget`) satisfy `T_{B_k} > 2`, `a(T_{B_k}) = α_k(T_{B_k})`,
decrease strictly, stay above `T_∞` and converge to `T_∞`, the unique root in `(2,∞)` of
`4T⁴+11T³-26T²-27T-6`, which lies in `(2.0851684, 2.0851685)`; and for every `T > T_∞` some
`B_k` has `g_{B_k}(T) > 0`. -/
theorem thm_ladder :
    (∀ k : ℕ, ∀ T : ℝ, 2 < T → (gPos (Bk k).A (Bk k).p T ↔ alpha T k < aT T)) ∧
    (∀ k : ℕ, 2 < thresh (Bk k).A (Bk k).p ∧
      aT (thresh (Bk k).A (Bk k).p) = alpha (thresh (Bk k).A (Bk k).p) k) ∧
    StrictAnti (fun k => thresh (Bk k).A (Bk k).p) ∧
    ∃ Tinf : ℝ, (20851684 / 10000000 : ℝ) < Tinf ∧ Tinf < 20851685 / 10000000 ∧
      pquart Tinf = 0 ∧ (∀ T, 2 < T → pquart T = 0 → T = Tinf) ∧
      (∀ k, Tinf < thresh (Bk k).A (Bk k).p) ∧
      Filter.Tendsto (fun k => thresh (Bk k).A (Bk k).p) Filter.atTop (nhds Tinf) ∧
      (∀ T, Tinf < T → ∃ k, gPos (Bk k).A (Bk k).p T) := by
  obtain ⟨Tk, hTk, hanti, Tinf, hlo, hhi, hq, hTinf, hlim⟩ := ladder_thresholds
  have he : ∀ k, thresh (Bk k).A (Bk k).p = Tk k := fun k =>
    thresh_Bk k (Tk k) (hTk k).1 (hTk k).2.2
  simp only [he]
  obtain ⟨Tinf', -, -, hq', huniq, -⟩ := Tinf_spec
  have hTinf2 : 2 < Tinf := by linarith
  have heq : Tinf = Tinf' := huniq Tinf hTinf2 hq
  refine ⟨fun k T hT => gPos_Bk_iff k hT, fun k => ⟨(hTk k).1, (hTk k).2.1⟩, hanti, Tinf, hlo, hhi,
    hq, fun T hT hqT => (huniq T hT hqT).trans heq.symm, hTinf, hlim, ?_⟩
  intro T hT
  have hev := (Filter.Tendsto.eventually_lt_const hT hlim)
  obtain ⟨k, hk⟩ := hev.exists
  refine ⟨k, (gPos_Bk_iff k (by linarith)).mpr ?_⟩
  exact ((hTk k).2.2 T (by linarith)).mpr hk

end

end IsingMinusTwo.LadderMat

#print axioms IsingMinusTwo.LadderMat.gPos_Bk_iff
#print axioms IsingMinusTwo.LadderMat.thm_ladder
