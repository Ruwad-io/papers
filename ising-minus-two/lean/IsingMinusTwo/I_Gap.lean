import Mathlib
import IsingMinusTwo.I_Threshold

/-!
# Article I — smallest eigenvalue, `prop:gap`

* `lmin M` : the smallest eigenvalue of a real symmetric matrix, defined as the minimum of the
  Rayleigh quotient `min {xᵀMx : ‖x‖ = 1}` (Rayleigh–Ritz); `lmin_attained`, `lmin_le`,
  `lmin_lt_iff`, `lt_lmin_iff`, interlacing for principal submatrices `lmin_restrict`,
  invariance under relabelling `lmin_reindex`.
* `VijHyp` : Vijayakumar's theorem [Vij87] (cited, external): every signed graph with
  `λ_min < -2` has an induced subgraph on at most 10 vertices with `λ_min < -2`.
  Taken as an explicit hypothesis (status "admis").
* `prop_gap` : **`prop:gap`**, under `VijHyp`: the set of `λ_min(Σ) < -2` over signed graphs
  has a largest element `-τ₀`, `τ₀ > 2`, every signed graph with `λ_min > -τ₀` has
  `λ_min ≥ -2`, and `τ₀ ≤ -λ_min(E₁₀)` with `-2.0065937 < λ_min(E₁₀) < -2.0065935`
  (the bracket is proved in Lean, by an explicit vector and an explicit `LDLᵀ` decomposition).
-/

namespace IsingMinusTwo.Gap

open IsingMinusTwo.Threshold (qf)
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The unit sphere `Σ x_i² = 1`. -/
def sph (V : Type*) [Fintype V] : Set (V → ℝ) := {x | ∑ i, x i ^ 2 = 1}

/-- `λ_min(M) = inf {xᵀ M x : ‖x‖ = 1}` (attained, see `lmin_attained`). -/
noncomputable def lmin (M : V → V → ℝ) : ℝ := sInf (qf M '' sph V)

lemma sph_compact : IsCompact (sph V) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : V → ℝ)) (r := 1)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have : x i ^ 2 ≤ 1 := by
      rw [← hx]; exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (x i), sq_abs (x i)]

lemma qf_continuous (M : V → V → ℝ) : Continuous (qf M) := by unfold qf; fun_prop

lemma sph_nonempty [Nonempty V] : (sph V).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty V›
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  show ∑ j, (if j = i then (1 : ℝ) else 0) ^ 2 = 1
  simp

lemma lmin_attained [Nonempty V] (M : V → V → ℝ) : ∃ x ∈ sph V, qf M x = lmin M := by
  obtain ⟨x, hx, hmin⟩ := sph_compact.exists_isMinOn sph_nonempty (qf_continuous M).continuousOn
  refine ⟨x, hx, ?_⟩
  unfold lmin
  refine (IsLeast.csInf_eq ⟨Set.mem_image_of_mem _ hx, ?_⟩).symm
  rintro _ ⟨y, hy, rfl⟩; exact hmin hy

lemma qf_smul (M : V → V → ℝ) (c : ℝ) (x : V → ℝ) : qf M (c • x) = c ^ 2 * qf M x := by
  unfold qf; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma lmin_le_qf (M : V → V → ℝ) {x : V → ℝ} (hx : x ∈ sph V) : lmin M ≤ qf M x := by
  refine csInf_le ⟨-(Fintype.card V : ℝ) ^ 2 * (∑ i, ∑ j, |M i j|), ?_⟩
    (Set.mem_image_of_mem _ hx)
  rintro _ ⟨y, hy, rfl⟩
  have hb : ∀ i, |y i| ≤ 1 := by
    intro i
    have : y i ^ 2 ≤ 1 := by
      rw [← hy]; exact Finset.single_le_sum (f := fun i => y i ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    nlinarith [abs_nonneg (y i), sq_abs (y i)]
  have hterm : ∀ i j, -|M i j| ≤ y i * M i j * y j := by
    intro i j
    have h1 : |y i * M i j * y j| ≤ |M i j| := by
      rw [abs_mul, abs_mul]
      have := mul_le_mul (mul_le_mul_of_nonneg_right (hb i) (abs_nonneg (M i j))) (hb j)
        (abs_nonneg _) (by positivity)
      simpa using this
    exact neg_le_of_abs_le h1
  have hsum : -(∑ i, ∑ j, |M i j|) ≤ qf M y := by
    unfold qf
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun j _ => hterm i j
  have h0 : 0 ≤ ∑ i, ∑ j, |M i j| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 ∨ Fintype.card V = 0 := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
    · right; exact h
    · left; have : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast h
      nlinarith
  rcases hc with hc | hc
  · nlinarith
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hc
    simp [qf, Finset.univ_eq_empty]

/-- `λ_min ‖x‖² ≤ xᵀ M x`. -/
lemma lmin_le (M : V → V → ℝ) (x : V → ℝ) : lmin M * ∑ i, x i ^ 2 ≤ qf M x := by
  set S := ∑ i, x i ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hS0.lt_or_eq with hpos | hzero
  · set c := 1 / Real.sqrt S
    have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS0
    have hsqpos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hpos
    have hmem : c • x ∈ sph V := by
      show ∑ i, (c • x) i ^ 2 = 1
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hS, c, div_pow, hsq]
      field_simp
    have := lmin_le_qf M hmem
    rw [qf_smul] at this
    have hc2 : c ^ 2 = 1 / S := by simp only [c, div_pow, hsq, one_pow]
    rw [hc2] at this
    calc lmin M * S ≤ (1 / S * qf M x) * S := mul_le_mul_of_nonneg_right this hpos.le
      _ = qf M x := by field_simp
  · have hx : ∀ i, x i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).mp hzero.symm i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    rw [← hzero]; simp [qf, hx]

lemma lmin_lt_iff [Nonempty V] (M : V → V → ℝ) (t : ℝ) :
    lmin M < -t ↔ ∃ x, qf M x + t * ∑ i, x i ^ 2 < 0 := by
  constructor
  · intro h
    obtain ⟨x, hx, hq⟩ := lmin_attained M
    refine ⟨x, ?_⟩
    rw [hx.out, hq]; linarith
  · rintro ⟨x, hx⟩
    by_contra h; push Not at h
    have := lmin_le M x
    have hS : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith

lemma lt_lmin_iff [Nonempty V] (M : V → V → ℝ) (t : ℝ) :
    -t < lmin M ↔ ∀ x, x ≠ 0 → 0 < qf M x + t * ∑ i, x i ^ 2 := by
  constructor
  · intro h x hx
    have := lmin_le M x
    have hS : 0 < ∑ i, x i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      have hi' : x i ≠ 0 := by simpa using hi
      exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => x i ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    nlinarith
  · intro h
    obtain ⟨x, hx, hq⟩ := lmin_attained M
    have hx0 : x ≠ 0 := by
      intro h0; have := hx.out; simp [h0] at this
    have := h x hx0
    rw [hx.out, hq] at this; linarith

/-- Interlacing for principal submatrices. -/
lemma lmin_restrict (M : V → V → ℝ) (W : Finset V) [Nonempty W] :
    lmin M ≤ lmin (fun i j : W => M i j) := by
  have : Nonempty V := ⟨(Classical.arbitrary W).1⟩
  obtain ⟨x, hx, hq⟩ := lmin_attained (fun i j : W => M i j)
  let y : V → ℝ := fun v => if h : v ∈ W then x ⟨v, h⟩ else 0
  have hsum : ∀ f : V → ℝ, (∀ v, v ∉ W → f v = 0) → ∑ v, f v = ∑ w : W, f w := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ W) (fun v _ hv => hf v hv)]
    exact (Finset.sum_coe_sort W f).symm
  have hy : y ∈ sph V := by
    show ∑ v, y v ^ 2 = 1
    rw [hsum (fun v => y v ^ 2) (fun v hv => by simp [y, hv])]
    simpa [y] using hx.out
  have hqy : qf M y = qf (fun i j : W => M i j) x := by
    unfold qf
    rw [hsum _ (fun v hv => by simp [y, hv])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsum _ (fun v hv => by simp [y, hv])]
    simp [y]
  rw [← hq, ← hqy]; exact lmin_le_qf M hy

lemma lmin_reindex_le {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (e : W ≃ V) (M : V → V → ℝ) : lmin (fun i j : W => M (e i) (e j)) ≤ lmin M := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.isEmpty
    have h1 : sph V = ∅ := by ext x; simp [sph, Finset.univ_eq_empty]
    have h2 : sph W = ∅ := by ext x; simp [sph, Finset.univ_eq_empty]
    simp [lmin, h1, h2]
  · obtain ⟨x, hx, hq⟩ := lmin_attained M
    have hW : (x ∘ e) ∈ sph W := by
      show ∑ i, x (e i) ^ 2 = 1
      rw [e.sum_comp (fun v => x v ^ 2)]; exact hx.out
    have hqq : qf (fun i j : W => M (e i) (e j)) (x ∘ e) = qf M x := by
      unfold qf
      simp only [Function.comp]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact e.sum_comp (fun j => x (e i) * M (e i) j * x j)
    rw [← hq, ← hqq]; exact lmin_le_qf _ hW

/-- Relabelling the vertices does not change `λ_min`. -/
lemma lmin_reindex {W : Type*} [Fintype W] [DecidableEq W] (e : W ≃ V) (M : V → V → ℝ) :
    lmin (fun i j : W => M (e i) (e j)) = lmin M := by
  refine le_antisymm (lmin_reindex_le e M) ?_
  have := lmin_reindex_le e.symm (fun i j : W => M (e i) (e j))
  simpa using this

/-! ### Signed graphs and Vijayakumar's theorem -/

/-- A signed graph: symmetric, zero diagonal, entries in `{0, ±1}`. -/
def IsSigned (A : V → V → ℤ) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i, A i i = 0) ∧ ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1

/-- `λ_min` of an integer matrix. -/
noncomputable def lminZ (A : V → V → ℤ) : ℝ := lmin fun i j => (A i j : ℝ)

/-- **Vijayakumar's theorem** [Vij87] (external; explicit hypothesis): every signed graph with
`λ_min < -2` has an induced subgraph on at most `10` vertices with `λ_min < -2`
(equivalently: minimal signed graphs with `λ_min < -2` have order at most 10). -/
def VijHyp : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A : V → V → ℤ), IsSigned A → lminZ A < -2 →
    ∃ W : Finset V, W.card ≤ 10 ∧ lminZ (fun i j : W => A i j) < -2

/-- The tree `E₁₀` (one branch vertex `0`, legs `1`; `2,3`; `4,…,9`). -/
def E10 : Fin 10 → Fin 10 → ℤ := fun i j =>
  if (i.val, j.val) ∈ [(0,1),(1,0),(0,2),(2,0),(2,3),(3,2),(0,4),(4,0),(4,5),(5,4),(5,6),(6,5),
    (6,7),(7,6),(7,8),(8,7),(8,9),(9,8)] then 1 else 0

lemma E10_signed : IsSigned E10 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

lemma qf_E10 (x : Fin 10 → ℝ) : qf (fun i j => (E10 i j : ℝ)) x =
    2 * (x 0 * x 1 + x 0 * x 2 + x 2 * x 3 + x 0 * x 4 + x 4 * x 5 + x 5 * x 6 + x 6 * x 7 +
      x 7 * x 8 + x 8 * x 9) := by
  unfold qf
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [E10]
  ring

lemma E10_upper : lminZ E10 < -(20065935 / 10000000 : ℝ) := by
  unfold lminZ
  rw [lmin_lt_iff]
  refine ⟨![1000000, -498357, -663026, 330424, -845211, 695994, -551367, 410375, -272090,
    135598], ?_⟩
  rw [qf_E10]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

lemma E10_lower : -(20065937 / 10000000 : ℝ) < lminZ E10 := by
  unfold lminZ
  rw [lt_lmin_iff]
  intro x hx
  rw [qf_E10]
  have hS : 0 < ∑ i, x i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hi' : x i ≠ 0 := by simpa using hi
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => x i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hldl : 2 * (x 0 * x 1 + x 0 * x 2 + x 2 * x 3 + x 0 * x 4 + x 4 * x 5 + x 5 * x 6 +
      x 6 * x 7 + x 7 * x 8 + x 8 * x 9) + (200659365 / 100000000 : ℝ) * ∑ i, x i ^ 2 =
      (40131873/20000000:ℝ) * (x 1 + (20000000/40131873:ℝ) * x 0)^2 + (40131873/20000000:ℝ) * (x 3 + (20000000/40131873:ℝ) * x 2)^2 + (1210567230488129/802637460000000:ℝ) * (x 2 + (802637460000000/1210567230488129:ℝ) * x 0)^2 + (40131873/20000000:ℝ) * (x 9 + (20000000/40131873:ℝ) * x 8)^2 + (1210567230488129/802637460000000:ℝ) * (x 8 + (802637460000000/1210567230488129:ℝ) * x 7)^2 + (32529581151911321035617/24211344609762580000000:ℝ) * (x 7 + (24211344609762580000000/32529581151911321035617:ℝ) * x 6)^2 + (821246127336447243063609920641/650591623038226420712340000000:ℝ) * (x 6 + (650591623038226420712340000000/821246127336447243063609920641:ℝ) * x 5)^2 + (19946312823243600615582124256704690593/16424922546728944861272198412820000000:ℝ) * (x 5 + (16424922546728944861272198412820000000/19946312823243600615582124256704690593:ℝ) * x 4)^2 + (471984442106104730741819663483892041382570689/398926256464872012311642485134093811860000000:ℝ) * (x 4 + (398926256464872012311642485134093811860000000/471984442106104730741819663483892041382570689:ℝ) * x 0)^2 + (51690137869128917489005441079187904584479941290760464836447862691649/458602081747226871465564710521191855080900138399165407595863784602260000000:ℝ) * x 0 ^ 2 := by
    simp [Fin.sum_univ_succ]
    ring
  have hnn : 0 ≤ (40131873/20000000:ℝ) * (x 1 + (20000000/40131873:ℝ) * x 0)^2 + (40131873/20000000:ℝ) * (x 3 + (20000000/40131873:ℝ) * x 2)^2 + (1210567230488129/802637460000000:ℝ) * (x 2 + (802637460000000/1210567230488129:ℝ) * x 0)^2 + (40131873/20000000:ℝ) * (x 9 + (20000000/40131873:ℝ) * x 8)^2 + (1210567230488129/802637460000000:ℝ) * (x 8 + (802637460000000/1210567230488129:ℝ) * x 7)^2 + (32529581151911321035617/24211344609762580000000:ℝ) * (x 7 + (24211344609762580000000/32529581151911321035617:ℝ) * x 6)^2 + (821246127336447243063609920641/650591623038226420712340000000:ℝ) * (x 6 + (650591623038226420712340000000/821246127336447243063609920641:ℝ) * x 5)^2 + (19946312823243600615582124256704690593/16424922546728944861272198412820000000:ℝ) * (x 5 + (16424922546728944861272198412820000000/19946312823243600615582124256704690593:ℝ) * x 4)^2 + (471984442106104730741819663483892041382570689/398926256464872012311642485134093811860000000:ℝ) * (x 4 + (398926256464872012311642485134093811860000000/471984442106104730741819663483892041382570689:ℝ) * x 0)^2 + (51690137869128917489005441079187904584479941290760464836447862691649/458602081747226871465564710521191855080900138399165407595863784602260000000:ℝ) * x 0 ^ 2 := by positivity
  nlinarith


/-! ### `prop:gap` -/

/-- `Fin 3 → {0, 1, -1}`. -/
def dec : Fin 3 → ℤ := ![0, 1, -1]

lemma signed_dec {m : ℕ} (A : Fin m → Fin m → ℤ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) :
    ∃ B : Fin m → Fin m → Fin 3, A = fun i j => dec (B i j) := by
  refine ⟨fun i j => if A i j = 0 then 0 else if A i j = 1 then 1 else 2, ?_⟩
  funext i j; rcases hA i j with h | h | h <;> simp [h, dec]

/-- The values `λ_min < -2` of signed graphs on at most 10 vertices. -/
def gapSet : Set ℝ :=
  {t | ∃ m : Fin 11, ∃ A : Fin m → Fin m → ℤ, IsSigned A ∧ lminZ A < -2 ∧ t = lminZ A}

lemma gapSet_finite : gapSet.Finite := by
  refine (Set.finite_iUnion (fun m : Fin 11 => Set.finite_range
    (fun B : Fin m → Fin m → Fin 3 => lminZ (fun i j => dec (B i j))))).subset ?_
  rintro t ⟨m, A, hA, -, rfl⟩
  obtain ⟨B, rfl⟩ := signed_dec A hA.2.2
  exact Set.mem_iUnion.mpr ⟨m, B, rfl⟩

lemma E10_lt : lminZ E10 < -2 := lt_trans E10_upper (by norm_num)

lemma gapSet_nonempty : gapSet.Nonempty := ⟨lminZ E10, ⟨10, E10, E10_signed, E10_lt, rfl⟩⟩

lemma lmin_empty {W : Type*} [Fintype W] [DecidableEq W] [IsEmpty W] (M : W → W → ℝ) :
    lmin M = 0 := by
  have h : sph W = ∅ := by ext x; simp [sph, Finset.univ_eq_empty]
  simp [lmin, h]

/-- Every signed graph with `λ_min < -2` has `λ_min ≤ sup gapSet` (Vijayakumar + interlacing). -/
lemma le_sSup_gapSet (hV : VijHyp) (V : Type) [Fintype V] [DecidableEq V] (A : V → V → ℤ)
    (hA : IsSigned A) (hlt : lminZ A < -2) : lminZ A ≤ sSup gapSet := by
  obtain ⟨W, hW, hWlt⟩ := hV V A hA hlt
  have hWne : Nonempty W := by
    by_contra h
    rw [not_nonempty_iff] at h
    unfold lminZ at hWlt; rw [lmin_empty] at hWlt; norm_num at hWlt
  have h1 : lminZ A ≤ lminZ (fun i j : W => A i j) := lmin_restrict _ W
  let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  let B : Fin (Fintype.card W) → Fin (Fintype.card W) → ℤ := fun a b => A (e a) (e b)
  have hB : lminZ B = lminZ (fun i j : W => A i j) :=
    lmin_reindex e (fun i j : W => (A i j : ℝ))
  have hBs : IsSigned B := ⟨fun a b => hA.1 _ _, fun a => hA.2.1 _, fun a b => hA.2.2 _ _⟩
  have hcard : Fintype.card W < 11 := by simp; omega
  have hmem : lminZ B ∈ gapSet :=
    ⟨⟨Fintype.card W, hcard⟩, B, hBs, by rw [hB]; exact hWlt, rfl⟩
  calc lminZ A ≤ lminZ B := by rw [hB]; exact h1
    _ ≤ sSup gapSet := le_csSup gapSet_finite.bddAbove hmem

/-- **`prop:gap`** (under Vijayakumar's theorem `VijHyp`). The set of smallest eigenvalues
`< -2` of signed graphs has a largest element `-τ₀`; `τ₀ > 2`; every signed graph with
`λ_min > -τ₀` has `λ_min ≥ -2`; `τ₀ ≤ -λ_min(E₁₀)` and `-2.0065937 < λ_min(E₁₀) < -2.0065935`. -/
theorem prop_gap (hV : VijHyp) : ∃ τ₀ : ℝ, 2 < τ₀ ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (A : V → V → ℤ), IsSigned A → lminZ A < -2 →
      lminZ A ≤ -τ₀) ∧
    (∃ m : ℕ, ∃ A : Fin m → Fin m → ℤ, IsSigned A ∧ lminZ A < -2 ∧ lminZ A = -τ₀) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (A : V → V → ℤ), IsSigned A → -τ₀ < lminZ A →
      -2 ≤ lminZ A) ∧
    τ₀ ≤ -lminZ E10 ∧ -(20065937 / 10000000 : ℝ) < lminZ E10 ∧
    lminZ E10 < -(20065935 / 10000000 : ℝ) := by
  have hmem := gapSet_nonempty.csSup_mem gapSet_finite
  obtain ⟨m, A0, hA0, hlt0, heq0⟩ := hmem
  refine ⟨-sSup gapSet, ?_, fun V _ _ A hA hlt => ?_, ⟨m, A0, hA0, hlt0, ?_⟩, fun V _ _ A hA hgt => ?_,
    ?_, E10_lower, E10_upper⟩
  · rw [heq0]; linarith
  · rw [neg_neg]; exact le_sSup_gapSet hV V A hA hlt
  · rw [heq0, neg_neg]
  · by_contra h; push Not at h
    have := le_sSup_gapSet hV V A hA h
    linarith
  · have := le_csSup gapSet_finite.bddAbove (show lminZ E10 ∈ gapSet from
      ⟨10, E10, E10_signed, E10_lt, rfl⟩)
    linarith

/-- The constant `τ₀` of `prop:gap`: `-τ₀` is the largest `λ_min < -2` of a signed graph. -/
noncomputable def tau0 : ℝ := -sSup gapSet

theorem tau0_spec (hV : VijHyp) : 2 < tau0 ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (A : V → V → ℤ), IsSigned A → -tau0 < lminZ A →
      -2 ≤ lminZ A) ∧ tau0 < 20066 / 10000 := by
  have hmem := gapSet_nonempty.csSup_mem gapSet_finite
  obtain ⟨m, A0, hA0, hlt0, heq0⟩ := hmem
  refine ⟨?_, fun V _ _ A hA hgt => ?_, ?_⟩
  · unfold tau0; rw [heq0]; linarith
  · by_contra h; push Not at h
    have := le_sSup_gapSet hV V A hA h
    unfold tau0 at hgt; linarith
  · have := le_csSup gapSet_finite.bddAbove (show lminZ E10 ∈ gapSet from
      ⟨10, E10, E10_signed, E10_lt, rfl⟩)
    have := E10_lower
    unfold tau0; linarith

end IsingMinusTwo.Gap

#print axioms IsingMinusTwo.Gap.prop_gap
#print axioms IsingMinusTwo.Gap.E10_lower
#print axioms IsingMinusTwo.Gap.E10_upper
#print axioms IsingMinusTwo.Gap.tau0_spec
