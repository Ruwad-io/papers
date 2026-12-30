import RosslerNewhouse.Gap
import RosslerNewhouse.Convex

/-!
# Two linked Cantor sets: a tangency at `c = 5.7`

This file proves Proposition `pr:tang`: "There are `φ ∈ 𝓛_B` and `s ∈ K₁` such that `P(φ)` has a
quadratic tangency with `g_s`." It also proves Lemma `le:M` and Proposition `pr:thick`, which are
used in the proof. The hypotheses are the statements that come before them in the paper:

* `ThinSet`: Lemma `le:thin`;
* `StableLeaves`: Lemma `le:stable`(a), (b);
* `Holes`: Lemma `le:hole`(b), Lemma `le:dist`, Lemma `le:stable`(c), and the growth of vectors;
* `Fold`: the bounds for `P`, `DP` and the tangent vectors near `ĉ`, from the facts (F1), (F5) and
  from the proof of Lemma `le:M`;
* `Ends`: the ends `X⁻`, `X⁺` of the segment `S`.

None of them mentions a zero of `M` or a tangency. The data are the fields of `Model`. The file
`TangencyWitness.lean` contains a model that satisfies all of them.

Coordinates: `(y, u)` as in the paper. The segment `S` is horizontal, so a point of `S` is given by
its abscissa, and `K₁` is a set of real numbers.
-/

open Set Filter Topology

namespace RosslerNewhouse.Tangency

open Gap

/-- The numbers `t` with `|t| ≤ 1e-35`. -/
def win : Set ℝ := Icc (-1e-35) 1e-35

/-- The abscissas `y_* + t` with `|t| ≤ 1e-35`. -/
def base (ys : ℝ) : Set ℝ := Icc (ys - 1e-35) (ys + 1e-35)

/-- `𝒴 = {|u - u(c₁)| ≤ h₀}` with `h₀ = 1e-48`. -/
def strip (uT : ℝ) : Set ℝ := Icc (uT - 1e-48) (uT + 1e-48)

/-- The objects of Section `sec:tang`. -/
structure Model where
  /-- The abscissa `y_* = y_{L⁷}` of the point `ĉ` of the word `L⁷`. -/
  ys : ℝ
  /-- The abscissa `y(c₁)` of `c₁ = P(ĉ)`. -/
  yT : ℝ
  /-- The ordinate `u(c₁)`. -/
  uT : ℝ
  /-- The leaves of `𝓛_B`: `L φ` is the function whose graph is the leaf `φ`. -/
  L : Sym → ℝ → ℝ
  /-- The first coordinate `Y(y, u)` of the return map `P`. -/
  Y : ℝ → ℝ → ℝ
  /-- The second coordinate `U(y, u)` of the return map `P`. -/
  U : ℝ → ℝ → ℝ
  /-- The entry `b = ∂Y/∂u` of `DP`. -/
  b : ℝ → ℝ → ℝ
  /-- The entry `β = ∂U/∂u` of `DP`. -/
  β : ℝ → ℝ → ℝ
  /-- The thick set `K₁ ⊂ S`. -/
  K : Set ℝ
  /-- The end `X⁻` of `S`. -/
  Xm : ℝ
  /-- The end `X⁺` of `S`. -/
  Xp : ℝ
  /-- The stable leaves `y = g_s(u)`. -/
  g : ℝ → ℝ → ℝ
  /-- The derivative `g_s'`. -/
  g' : ℝ → ℝ → ℝ
  /-- The second derivative `g_s''`. -/
  g'' : ℝ → ℝ → ℝ
  /-- The first coordinate of the tangent vector `T₁(t)` of the curve `t ↦ P(q)`. -/
  Ty : Sym → ℝ → ℝ
  /-- The second coordinate of `T₁(t)`. -/
  Tu : Sym → ℝ → ℝ
  /-- The first coordinate of the derivative of `T₁`. -/
  Ay : Sym → ℝ → ℝ
  /-- The second coordinate of the derivative of `T₁`. -/
  Au : Sym → ℝ → ℝ
  /-- The time of creation of the hole with ends `e`, `e'`. -/
  birth : ℝ → ℝ → ℕ
  /-- `pos n s` is the abscissa at time `n` of the point `s ∈ S`. -/
  pos : ℕ → ℝ → ℝ
  /-- `vel n s` is the number `T_n^y` at the point `s ∈ S`. -/
  vel : ℕ → ℝ → ℝ

namespace Model

variable (D : Model)

/-- The set of the ordinates between two leaves at the abscissa `y`. -/
def hull (y : ℝ) : Set ℝ := {r | ∃ φ ψ, D.L φ y ≤ r ∧ r ≤ D.L ψ y}

/-- `Δ_{s,φ}(t) = Y(q) - g_s(U(q))`, `q = (y_* + t, φ(y_* + t))`. -/
noncomputable def Delta (s : ℝ) (φ : Sym) (t : ℝ) : ℝ :=
  D.Y (D.ys + t) (D.L φ (D.ys + t)) - D.g s (D.U (D.ys + t) (D.L φ (D.ys + t)))

/-- `M(s,φ) = min_{|t| ≤ 1e-35} Δ_{s,φ}(t)`. -/
noncomputable def M (s : ℝ) (φ : Sym) : ℝ := sInf (D.Delta s φ '' win)

/-- The derivative of `Δ_{s,φ}`: "`Δ' = T₁^y - g_s' T₁^u`". -/
noncomputable def Delta' (s : ℝ) (φ : Sym) (t : ℝ) : ℝ :=
  D.Ty φ t - D.g' s (D.U (D.ys + t) (D.L φ (D.ys + t))) * D.Tu φ t

/-- The second derivative of `Δ_{s,φ}`: "`Δ'' = Ṫ₁^y - g_s' Ṫ₁^u - g_s'' (T₁^u)²`". -/
noncomputable def Delta'' (s : ℝ) (φ : Sym) (t : ℝ) : ℝ :=
  D.Ay φ t - D.g' s (D.U (D.ys + t) (D.L φ (D.ys + t))) * D.Au φ t -
    D.g'' s (D.U (D.ys + t) (D.L φ (D.ys + t))) * D.Tu φ t ^ 2

/-! ### Hypotheses -/

/-- Lemma `le:thin`, for the leaves of `𝓛_B` and the abscissas `|y - y_*| ≤ 1e-35`. (These abscissas
satisfy `|y - C| ≤ 1e-6`, because `|y_* - C| < 1e-11` by (F5).) -/
structure ThinSet : Prop where
  /-- "Its unstable leaves are graphs over `N₀`." "Let `𝓛` be the compact set of these leaves. It is
  the disjoint union of `𝓛_B = P²(𝓛|_{B₀})` and `𝓛_D = P²(𝓛|_{D₀})`. By iteration we obtain a binary
  tree of subsets of `𝓛`": the leaves are graphs that depend continuously on the symbols. -/
  cont : ContinuousOn (fun p : Sym × ℝ => D.L p.1 p.2) (univ ×ˢ base D.ys)
  /-- "Leaves are ordered by their ordinate": two different leaves are disjoint. -/
  disj : ∀ φ ψ, φ ≠ ψ → ∀ y ∈ base D.ys, D.L φ y ≠ D.L ψ y
  /-- "At every `y ∈ N₀` the size of each of the two children of a node is at least `6.7e-29` times
  the gap of the node." Here the child `c` is the lower one. -/
  ratio : ∀ ω n c, ∀ y ∈ base D.ys,
    (∀ φ ∈ child ω n c, ∀ ψ ∈ child ω n (!c), D.L φ y < D.L ψ y) →
    6.7e-29 * (sInf ((D.L · y) '' child ω n (!c)) - sSup ((D.L · y) '' child ω n c))
        ≤ sSup ((D.L · y) '' child ω n c) - sInf ((D.L · y) '' child ω n c) ∧
    6.7e-29 * (sInf ((D.L · y) '' child ω n (!c)) - sSup ((D.L · y) '' child ω n c))
        ≤ sSup ((D.L · y) '' child ω n (!c)) - sInf ((D.L · y) '' child ω n (!c))
  /-- "The size of `𝓛_B` at `y` is in `[5.0e-55, 5.3e-55]` for `|y - C| ≤ 1e-6`." -/
  size : ∀ y ∈ base D.ys, 5.0e-55 ≤ sSup (range (D.L · y)) - sInf (range (D.L · y)) ∧
    sSup (range (D.L · y)) - sInf (range (D.L · y)) ≤ 5.3e-55
  /-- "If `φ < ψ` are two leaves, then `ln(ψ - φ)` is Lipschitz with constant `1e16`." -/
  logLip : ∀ φ ψ, (∀ y ∈ base D.ys, D.L φ y < D.L ψ y) → ∀ y ∈ base D.ys, ∀ y' ∈ base D.ys,
    |Real.log (D.L ψ y - D.L φ y) - Real.log (D.L ψ y' - D.L φ y')| ≤ 1e16 * |y - y'|

/-- Lemma `le:stable`(a), (b): the stable leaves of the points of `K₁`. -/
structure StableLeaves : Prop where
  /-- "Let `K₁ ⊂ S` be the complement of all holes. It is compact." -/
  compact : IsCompact D.K
  /-- (b): the leaves are graphs over `𝒴`, and "they depend continuously on `s` in the `C²`
  topology". Only the `C⁰` topology is used. -/
  cont : ContinuousOn (fun p : ℝ × ℝ => D.g p.1 p.2) (D.K ×ˢ strip D.uT)
  /-- The leaf `g_s` contains the point `s` of the horizontal segment `S ⊂ {u = u(c₁)}`. -/
  through : ∀ s ∈ D.K, D.g s D.uT = s
  /-- (b): "Two of these graphs are disjoint or equal." -/
  disj : ∀ s ∈ D.K, ∀ t ∈ D.K, (∀ u ∈ strip D.uT, D.g s u ≠ D.g t u) ∨
    ∀ u ∈ strip D.uT, D.g s u = D.g t u
  /-- The graphs are differentiable. -/
  deriv : ∀ s ∈ D.K, ∀ u ∈ strip D.uT, HasDerivWithinAt (D.g s) (D.g' s u) (strip D.uT) u
  /-- The graphs are twice differentiable. -/
  deriv2 : ∀ s ∈ D.K, ∀ u ∈ strip D.uT, HasDerivWithinAt (D.g' s) (D.g'' s u) (strip D.uT) u
  /-- (a): "with `|g_s'| ≤ 10` and `|g_s''| ≤ 1e8`". -/
  slope : ∀ s ∈ D.K, ∀ u ∈ strip D.uT, |D.g' s u| ≤ 10
  /-- See `slope`. -/
  curv : ∀ s ∈ D.K, ∀ u ∈ strip D.uT, |D.g'' s u| ≤ 1e8

/-- What the paper knows about the holes before Proposition `pr:thick`. The number `n = birth e e'`
is the time of creation of the hole `U = (e, e')`. -/
structure Holes : Prop where
  /-- `T_n^y` is the derivative of the abscissa at time `n` along the horizontal segment `S`. -/
  deriv : ∀ n, ∀ s ∈ Icc D.Xm D.Xp, HasDerivAt (D.pos n) (D.vel n s) s
  /-- `K₁ ⊂ S = [X⁻, X⁺]`. -/
  subset : D.K ⊆ Icc D.Xm D.Xp
  /-- Lemma `le:hole`(b): "a hole `U` created at time `n` has length at most `2.41H` at time `n`",
  with `H = 1e-39`. -/
  length : ∀ e e', IsHole D.K e e' →
    |D.pos (D.birth e e') e' - D.pos (D.birth e e') e| ≤ 2.41 * 1e-39
  /-- In the proof of Proposition `pr:tang`: "vectors are multiplied by at least `1e48` between
  time 1 and an arrival after `j₀`"; the points of `U` arrive at the time of its creation. -/
  growth : ∀ e e', IsHole D.K e e' → ∀ s ∈ Icc e e', 1e48 ≤ |D.vel (D.birth e e') s|
  /-- Lemma `le:hole`(b): "On both sides of it, `I` contains arcs that have length `w` at time `n`
  and meet no other hole created at a time `≤ n`", with `w = 1e-6`. Such an arc `[e', q]` ends
  before an older hole `V = (f, f')` on its right. The slopes at time `n` are at most `5.7e-8`, so
  the abscissa varies by at least `0.999 w` on it. Lemma `le:dist`: "`ln |T_n^y|` varies by at
  most `0.06` on `Û`", `Û = U ∪ [e', q]`. Lemma `le:stable`(c): "let `e'' ∈ K₁` be beyond `Û` on
  the side of `e'`, or at its end. Then everywhere on `𝒴` ...
  `|g_{e''} - g_{e'}| ≥ 0.99 |Û \ U|`", for `e'' = f`. -/
  right_arc : ∀ e e' f f', IsHole D.K e e' → IsHole D.K f f' → e' ≤ f →
    D.birth f f' ≤ D.birth e e' → ∃ q, e' < q ∧ q ≤ f ∧
      0.999 * 1e-6 ≤ |D.pos (D.birth e e') q - D.pos (D.birth e e') e'| ∧
      (∀ s ∈ Icc e q, ∀ s' ∈ Icc e q,
        |Real.log (|D.vel (D.birth e e') s|) - Real.log (|D.vel (D.birth e e') s'|)| ≤ 0.06) ∧
      ∀ u ∈ strip D.uT, 0.99 * (q - e') ≤ D.g f u - D.g e' u
  /-- The same for a new hole `U = (f, f')` and an older hole `V = (e, e')` on its left. -/
  left_arc : ∀ e e' f f', IsHole D.K e e' → IsHole D.K f f' → e' ≤ f →
    D.birth e e' ≤ D.birth f f' → ∃ q, q < f ∧ e' ≤ q ∧
      0.999 * 1e-6 ≤ |D.pos (D.birth f f') f - D.pos (D.birth f f') q| ∧
      (∀ s ∈ Icc q f', ∀ s' ∈ Icc q f',
        |Real.log (|D.vel (D.birth f f') s|) - Real.log (|D.vel (D.birth f f') s'|)| ≤ 0.06) ∧
      ∀ u ∈ strip D.uT, 0.99 * (f - q) ≤ D.g f u - D.g e' u
  /-- Lemma `le:stable`(c): "everywhere on `𝒴` `|g_e - g_{e'}| ≤ 1.01 |U|`". -/
  width : ∀ e e', IsHole D.K e e' → ∀ u ∈ strip D.uT, D.g e' u - D.g e u ≤ 1.01 * (e' - e)

/-- The bounds near `ĉ` used in the proof of Lemma `le:M`. -/
structure Fold : Prop where
  /-- `P` is continuous. -/
  contY : ContinuousOn (fun p : ℝ × ℝ => D.Y p.1 p.2) {p | p.1 ∈ base D.ys ∧ p.2 ∈ D.hull p.1}
  /-- See `contY`. -/
  contU : ContinuousOn (fun p : ℝ × ℝ => D.U p.1 p.2) {p | p.1 ∈ base D.ys ∧ p.2 ∈ D.hull p.1}
  /-- `b = ∂Y/∂u`. -/
  derivY : ∀ y ∈ base D.ys, ∀ r ∈ D.hull y, HasDerivAt (D.Y y) (D.b y r) r
  /-- `β = ∂U/∂u`. -/
  derivU : ∀ y ∈ base D.ys, ∀ r ∈ D.hull y, HasDerivAt (D.U y) (D.β y r) r
  /-- (F1): "`|β| ≤ 7.5e-7`". -/
  beta : ∀ y ∈ base D.ys, ∀ r ∈ D.hull y, |D.β y r| ≤ 7.5e-7
  /-- "Here `b - g'β ∈ [0.58, 0.59]`. This number varies by less than `1e-20` with `t`, `s`, `φ` and
  `ψ`." -/
  form : ∃ θ ∈ Icc (0.58 : ℝ) 0.59, ∀ s ∈ D.K, ∀ y ∈ base D.ys, ∀ r ∈ D.hull y,
    |D.b y r - D.g' s (D.U y r) * D.β y r - θ| ≤ 1e-20
  /-- "At `t = 0` we have `|U(q) - u(c₁)| ≤ 1e-60` and `|Y(q) - y(c₁)| ≤ 4e-55`." -/
  startU : ∀ φ, |D.U D.ys (D.L φ D.ys) - D.uT| ≤ 1e-60
  /-- See `startU`. -/
  startY : ∀ φ, |D.Y D.ys (D.L φ D.ys) - D.yT| ≤ 4e-55
  /-- "Let `T₁(t) = DP(1, φ')` be the derivative of `P(q)` with respect to `t`", first coordinate.
  -/
  tangY : ∀ φ, ∀ t ∈ win, HasDerivWithinAt (fun t => D.Y (D.ys + t) (D.L φ (D.ys + t)))
    (D.Ty φ t) win t
  /-- The same, second coordinate. -/
  tangU : ∀ φ, ∀ t ∈ win, HasDerivWithinAt (fun t => D.U (D.ys + t) (D.L φ (D.ys + t)))
    (D.Tu φ t) win t
  /-- The derivative of `T₁`, first coordinate. -/
  accY : ∀ φ, ∀ t ∈ win, HasDerivWithinAt (D.Ty φ) (D.Ay φ t) win t
  /-- The derivative of `T₁`, second coordinate. -/
  accU : ∀ φ, ∀ t ∈ win, HasDerivWithinAt (D.Tu φ) (D.Au φ t) win t
  /-- "Here `Ṫ₁^y ∈ [1.592, 1.611]` and `|Ṫ₁^u| ≤ 7e-5` near `C` by (F1)." -/
  Ay_mem : ∀ φ, ∀ t ∈ win, D.Ay φ t ∈ Icc (1.592 : ℝ) 1.611
  /-- See `Ay_mem`. -/
  Au_le : ∀ φ, ∀ t ∈ win, |D.Au φ t| ≤ 7e-5
  /-- "and `|T₁^u| ≤ 2e-14`". -/
  Tu_le : ∀ φ, ∀ t ∈ win, |D.Tu φ t| ≤ 2e-14
  /-- `T₁ = DP(1, φ')` is not zero, because `det DP > 0` by (F1). -/
  T_ne : ∀ φ, ∀ t ∈ win, D.Ty φ t = 0 → D.Tu φ t ≠ 0
  /-- "we get `|Δ'(0)| < 5e-39`" See `deriv_zero_lt` for the arithmetic of this estimate. -/
  small : ∀ s ∈ D.K, ∀ φ, |D.Delta' s φ 0| < 5e-39

/-- The ends of `S`. -/
structure Ends : Prop where
  /-- "`K₁` contains `X^±`." -/
  left_mem : D.Xm ∈ D.K
  /-- See `left_mem`. -/
  right_mem : D.Xp ∈ D.K
  /-- "`|y(X^±) - y(c₁)| ≥ 0.15 s₀ > 1e-51`", and `X⁻ < c₁ < X⁺`. -/
  left : D.Xm ≤ D.yT - 1e-51
  /-- See `left`. -/
  right : D.yT + 1e-51 ≤ D.Xp

/-- All the hypotheses. -/
structure Hyp : Prop where
  /-- Lemma `le:thin`. -/
  thin : D.ThinSet
  /-- Lemma `le:stable`(a), (b). -/
  stable : D.StableLeaves
  /-- Lemmas `le:hole`, `le:dist`, `le:stable`(c). -/
  holes : D.Holes
  /-- Bounds near `ĉ`. -/
  fold : D.Fold
  /-- The ends of `S`. -/
  ends : D.Ends

variable {D}

/-! ### Elementary facts -/

lemma mem_base {t : ℝ} (ht : t ∈ win) : D.ys + t ∈ base D.ys := by
  obtain ⟨h1, h2⟩ := ht
  constructor <;> linarith

lemma ys_mem_base : D.ys ∈ base D.ys := by constructor <;> norm_num

lemma zero_mem_win : (0 : ℝ) ∈ win := by constructor <;> norm_num

lemma uT_mem_strip : D.uT ∈ strip D.uT := by constructor <;> norm_num

lemma leaf_mem_hull (φ : Sym) (y : ℝ) : D.L φ y ∈ D.hull y := ⟨φ, φ, le_rfl, le_rfl⟩

lemma hull_between {φ ψ : Sym} {y r : ℝ} (h : r ∈ Icc (D.L φ y) (D.L ψ y)) : r ∈ D.hull y :=
  ⟨φ, ψ, h.1, h.2⟩

lemma ThinSet.cont_symbol (h : D.ThinSet) {y : ℝ} (hy : y ∈ base D.ys) :
    Continuous fun φ => D.L φ y := by
  rw [← continuousOn_univ]
  exact h.cont.comp (f := fun φ => (φ, y)) (by fun_prop) fun φ _ => ⟨mem_univ _, hy⟩

lemma ThinSet.cont_leaf (h : D.ThinSet) (φ : Sym) : ContinuousOn (D.L φ) (base D.ys) :=
  h.cont.comp (f := fun y => (φ, y)) (by fun_prop) fun _ hy => ⟨mem_univ _, hy⟩

/-- Two leaves are at distance at most `5.3e-55`. -/
lemma ThinSet.dist_le (h : D.ThinSet) {y : ℝ} (hy : y ∈ base D.ys) (φ ψ : Sym) :
    D.L ψ y - D.L φ y ≤ 5.3e-55 := by
  have hc : IsCompact (range (D.L · y)) := isCompact_range (h.cont_symbol hy)
  have h1 := le_csSup hc.bddAbove (mem_range_self ψ)
  have h2 := csInf_le hc.bddBelow (mem_range_self φ)
  linarith [(h.size y hy).2]

/-- Disjoint leaves are ordered in the same way at all abscissas. -/
lemma ThinSet.order (h : D.ThinSet) {φ ψ : Sym} {x : ℝ} (hx : x ∈ base D.ys)
    (hlt : D.L φ x < D.L ψ x) {y : ℝ} (hy : y ∈ base D.ys) : D.L φ y < D.L ψ y := by
  have hne : φ ≠ ψ := by rintro rfl; exact lt_irrefl _ hlt
  by_contra hle
  have hle : 0 ≤ D.L φ y - D.L ψ y := by linarith
  have hpre : IsPreconnected (base D.ys) := isPreconnected_Icc
  obtain ⟨z, hz, h0⟩ := hpre.intermediate_value hx hy ((h.cont_leaf φ).sub (h.cont_leaf ψ))
    (show (0 : ℝ) ∈ Icc (D.L φ x - D.L ψ x) (D.L φ y - D.L ψ y) from ⟨by linarith, hle⟩)
  exact h.disj φ ψ hne z hz (by simpa [sub_eq_zero] using h0)

/-- "If `s < s̃`, then `g_s < g_{s̃}`", because the leaves are disjoint. -/
lemma StableLeaves.mono (h : D.StableLeaves) {s t : ℝ} (hs : s ∈ D.K) (ht : t ∈ D.K) (hst : s < t)
    {u : ℝ} (hu : u ∈ strip D.uT) : D.g s u < D.g t u := by
  have hs0 := h.through s hs
  have ht0 := h.through t ht
  rcases h.disj s hs t ht with hd | hd
  · by_contra hle
    have hle : 0 ≤ D.g s u - D.g t u := by linarith
    have hc : ∀ s ∈ D.K, ContinuousOn (D.g s) (strip D.uT) := fun s hs u hu =>
      (h.deriv s hs u hu).continuousWithinAt
    have hpre : IsPreconnected (strip D.uT) := isPreconnected_Icc
    obtain ⟨z, hz, h0⟩ := hpre.intermediate_value uT_mem_strip hu ((hc s hs).sub (hc t ht))
      (show (0 : ℝ) ∈ Icc (D.g s D.uT - D.g t D.uT) (D.g s u - D.g t u) from ⟨by linarith, hle⟩)
    exact hd z hz (by simpa [sub_eq_zero] using h0)
  · have := hd D.uT uT_mem_strip
    linarith

/-- "We have `U(q) ∈ 𝒴`, since `|U(q) - u(c₁)| < 1e-48`. Indeed this number is at most `1e-60` at
`t = 0`, and `|T₁^u| ≤ 2e-14`." The bound obtained here is `3e-49`. -/
lemma U_near (hF : D.Fold) (φ : Sym) {y : ℝ} (hy : y ∈ base D.ys) :
    |D.U y (D.L φ y) - D.uT| ≤ 3e-49 := by
  have ht : y - D.ys ∈ win := by
    obtain ⟨h1, h2⟩ := hy
    constructor <;> linarith
  have h1 := (convex_Icc (-1e-35 : ℝ) 1e-35).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => D.U (D.ys + t) (D.L φ (D.ys + t))) (f' := D.Tu φ) (C := 2e-14)
    (x := 0) (y := y - D.ys) (hF.tangU φ) (fun t ht => hF.Tu_le φ t ht) zero_mem_win ht
  simp only [add_zero, add_sub_cancel, sub_zero, Real.norm_eq_abs] at h1
  have h2 : (2e-14 : ℝ) * |y - D.ys| ≤ 2e-14 * 1e-35 := by
    have := abs_le.2 ht
    gcongr
  have h3 := abs_le.1 (h1.trans h2)
  have h4 := abs_le.1 (hF.startU φ)
  norm_num at h3 h4
  rw [abs_le]
  constructor <;> norm_num <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- "We have `U(q) ∈ 𝒴`", also for the points between two leaves. -/
lemma U_mem (hT : D.ThinSet) (hF : D.Fold) {y r : ℝ} (hy : y ∈ base D.ys) (hr : r ∈ D.hull y) :
    D.U y r ∈ strip D.uT := by
  obtain ⟨φ, ψ, h1, h2⟩ := hr
  have hsub : ∀ x ∈ Icc (D.L φ y) (D.L ψ y), x ∈ D.hull y := fun x hx => hull_between hx
  have h3 := (convex_Icc (D.L φ y) (D.L ψ y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := D.U y) (f' := D.β y) (C := 7.5e-7) (x := D.L φ y) (y := r)
    (fun x hx => (hF.derivU y hy x (hsub x hx)).hasDerivWithinAt)
    (fun x hx => hF.beta y hy x (hsub x hx)) ⟨le_rfl, h1.trans h2⟩ ⟨h1, h2⟩
  have h4 := hT.dist_le hy φ ψ
  have h5 := U_near hF φ hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h1)] at h3
  have h6 : (7.5e-7 : ℝ) * (r - D.L φ y) ≤ 7.5e-7 * 5.3e-55 := by gcongr; linarith
  have h7 := abs_le.1 (h3.trans h6)
  have h8 := abs_le.1 h5
  norm_num at h7 h8
  constructor <;> norm_num <;> linarith [h7.1, h7.2, h8.1, h8.2]

lemma U_leaf_mem (hT : D.ThinSet) (hF : D.Fold) (φ : Sym) {t : ℝ} (ht : t ∈ win) :
    D.U (D.ys + t) (D.L φ (D.ys + t)) ∈ strip D.uT :=
  U_mem hT hF (mem_base ht) (leaf_mem_hull φ _)

/-! ### The function `M` -/

lemma continuousOn_Delta (hT : D.ThinSet) (hS : D.StableLeaves) (hF : D.Fold) :
    ContinuousOn (fun p : (ℝ × Sym) × ℝ => D.Delta p.1.1 p.1.2 p.2) ((D.K ×ˢ univ) ×ˢ win) := by
  have h0 : ContinuousOn (fun p : (ℝ × Sym) × ℝ => (D.ys + p.2, D.L p.1.2 (D.ys + p.2)))
      ((D.K ×ˢ univ) ×ˢ win) := by
    refine ContinuousOn.prodMk (by fun_prop) ?_
    refine hT.cont.comp (f := fun p : (ℝ × Sym) × ℝ => (p.1.2, D.ys + p.2)) (by fun_prop) ?_
    rintro ⟨⟨s, φ⟩, t⟩ ⟨-, ht⟩
    exact ⟨mem_univ _, mem_base ht⟩
  have hm : MapsTo (fun p : (ℝ × Sym) × ℝ => (D.ys + p.2, D.L p.1.2 (D.ys + p.2)))
      ((D.K ×ˢ univ) ×ˢ win) {p | p.1 ∈ base D.ys ∧ p.2 ∈ D.hull p.1} := by
    rintro ⟨⟨s, φ⟩, t⟩ ⟨-, ht⟩
    exact ⟨mem_base ht, leaf_mem_hull φ _⟩
  have h1 := hF.contY.comp h0 hm
  have h2 := hF.contU.comp h0 hm
  have h3 : ContinuousOn (fun p : (ℝ × Sym) × ℝ =>
      D.g p.1.1 (D.U (D.ys + p.2) (D.L p.1.2 (D.ys + p.2)))) ((D.K ×ˢ univ) ×ˢ win) := by
    refine hS.cont.comp (f := fun p : (ℝ × Sym) × ℝ =>
      (p.1.1, D.U (D.ys + p.2) (D.L p.1.2 (D.ys + p.2)))) ?_ ?_
    · exact ContinuousOn.prodMk (by fun_prop) h2
    · rintro ⟨⟨s, φ⟩, t⟩ ⟨⟨hs, -⟩, ht⟩
      exact ⟨hs, U_leaf_mem hT hF φ ht⟩
  exact h1.sub h3

/-- Lemma `le:M`(b): "`M` is continuous." -/
lemma continuousOn_M (hT : D.ThinSet) (hS : D.StableLeaves) (hF : D.Fold) :
    ContinuousOn (fun p : ℝ × Sym => D.M p.1 p.2) (D.K ×ˢ univ) := by
  have : CompactSpace win := isCompact_iff_compactSpace.1 isCompact_Icc
  rw [continuousOn_iff_continuous_domRestrict]
  let f : (D.K ×ˢ (univ : Set Sym) : Set (ℝ × Sym)) → win → ℝ :=
    fun p x => D.Delta p.val.1 p.val.2 x.val
  have hf : Continuous ↿f := by
    have := continuousOn_iff_continuous_domRestrict.1 (continuousOn_Delta hT hS hF)
    exact this.comp (f := fun q : (D.K ×ˢ (univ : Set Sym) : Set (ℝ × Sym)) × win =>
      (⟨(q.1.val, q.2.val), ⟨q.1.property, q.2.property⟩⟩ :
        ((D.K ×ˢ univ) ×ˢ win : Set ((ℝ × Sym) × ℝ)))) (by fun_prop)
  have h := isCompact_univ.continuous_sInf hf
  refine h.congr fun p => ?_
  simp only [domRestrict_apply, M, f, image_univ]
  congr 1
  ext y
  simp [mem_image]

/-- The minimum `M(s,φ)` is attained. -/
lemma exists_min (hT : D.ThinSet) (hS : D.StableLeaves) (hF : D.Fold) {s : ℝ} (hs : s ∈ D.K)
    (φ : Sym) : ∃ t ∈ win, D.Delta s φ t = D.M s φ ∧ ∀ t' ∈ win, D.M s φ ≤ D.Delta s φ t' := by
  have hc : ContinuousOn (D.Delta s φ) win := by
    refine (continuousOn_Delta hT hS hF).comp (f := fun t => ((s, φ), t)) (by fun_prop) ?_
    exact fun t ht => ⟨⟨hs, mem_univ _⟩, ht⟩
  obtain ⟨t, ht, h1, h2⟩ := (isCompact_Icc : IsCompact win).exists_sInf_image_eq_and_le
    ⟨0, zero_mem_win⟩ hc
  exact ⟨t, ht, h1.symm, fun y hy => h1.trans_le (h2 y hy)⟩

/-- Lemma `le:M`(b): "For `s < s̃` in `K₁`, `M(s,φ) - M(s̃,φ)` is between the minimum and the
maximum of `g_{s̃} - g_s` over `𝒴`." -/
lemma M_sub_stable (hT : D.ThinSet) (hS : D.StableLeaves) (hF : D.Fold) {s t : ℝ} (hs : s ∈ D.K)
    (ht : t ∈ D.K) (φ : Sym) : (∃ u ∈ strip D.uT, D.M s φ - D.M t φ ≤ D.g t u - D.g s u) ∧
      ∃ u ∈ strip D.uT, D.g t u - D.g s u ≤ D.M s φ - D.M t φ := by
  obtain ⟨x, hx, h1, h2⟩ := exists_min hT hS hF hs φ
  obtain ⟨x', hx', h3, h4⟩ := exists_min hT hS hF ht φ
  refine ⟨⟨_, U_leaf_mem hT hF φ hx', ?_⟩, ⟨_, U_leaf_mem hT hF φ hx, ?_⟩⟩
  · have := h2 x' hx'
    unfold Delta at h3 this; linarith
  · have := h4 x hx
    unfold Delta at h1 this; linarith

/-- "By Lemma `le:M`(b) the function `M(·,φ)` is decreasing on `K₁` for each `φ`." -/
lemma M_anti (hT : D.ThinSet) (hS : D.StableLeaves) (hF : D.Fold) {s t : ℝ} (hs : s ∈ D.K)
    (ht : t ∈ D.K) (hst : s < t) (φ : Sym) : D.M t φ < D.M s φ := by
  obtain ⟨-, u, hu, h⟩ := M_sub_stable hT hS hF hs ht φ
  have := hS.mono hs ht hst hu
  linarith

/-- "By Lemma `le:thin`, `ln(ψ - φ)` varies by at most `2 · 1e16 · 1e-35`": the difference of two
leaves changes by a factor `1 ± 2e-19` in the window. -/
lemma ThinSet.transfer (h : D.ThinSet) {φ ψ : Sym} (hlt : D.L φ D.ys < D.L ψ D.ys) {y : ℝ}
    (hy : y ∈ base D.ys) :
    (1 - 2e-19) * (D.L ψ D.ys - D.L φ D.ys) ≤ D.L ψ y - D.L φ y ∧
      D.L ψ y - D.L φ y ≤ (1 + 2e-19) * (D.L ψ D.ys - D.L φ D.ys) := by
  have hord : ∀ y ∈ base D.ys, D.L φ y < D.L ψ y := fun y hy => h.order ys_mem_base hlt hy
  have h1 := h.logLip φ ψ hord y hy D.ys ys_mem_base
  have h2 : |y - D.ys| ≤ 1e-35 := by
    obtain ⟨h3, h4⟩ := hy
    rw [abs_le]; constructor <;> linarith
  have h3 : |Real.log (D.L ψ y - D.L φ y) - Real.log (D.L ψ D.ys - D.L φ D.ys)| ≤ 1e-19 :=
    h1.trans (by
      calc (1e16 : ℝ) * |y - D.ys| ≤ 1e16 * 1e-35 := by gcongr
        _ = 1e-19 := by norm_num)
  have p1 := sub_pos.2 (hord y hy)
  have p2 := sub_pos.2 hlt
  set d := D.L ψ y - D.L φ y
  set d0 := D.L ψ D.ys - D.L φ D.ys
  rw [← Real.log_div p1.ne' p2.ne', abs_le] at h3
  have h4 : Real.exp (1e-19) ≤ 1 + 2e-19 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1e-19) (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  have h5 : 1 - 2e-19 ≤ Real.exp (-1e-19) := by
    have := Real.add_one_le_exp (-1e-19 : ℝ)
    norm_num at this ⊢; linarith
  constructor
  · have := (Real.le_log_iff_exp_le (div_pos p1 p2)).1 h3.1
    rw [le_div_iff₀ p2] at this
    exact (mul_le_mul_of_nonneg_right h5 p2.le).trans this
  · have := (Real.log_le_iff_le_exp (div_pos p1 p2)).1 h3.2
    rw [div_le_iff₀ p2] at this
    exact this.trans (mul_le_mul_of_nonneg_right h4 p2.le)

/-- "At a fixed `t` we have `Δ_{s,ψ} - Δ_{s,φ} = (b - g'β)(ψ - φ)(y_* + t)`, with `g'` and the
derivatives taken at intermediate points." -/
lemma Delta_sub (hT : D.ThinSet) (hS : D.StableLeaves) (hF : D.Fold) {θ : ℝ}
    (hθ : ∀ s ∈ D.K, ∀ y ∈ base D.ys, ∀ r ∈ D.hull y,
      |D.b y r - D.g' s (D.U y r) * D.β y r - θ| ≤ 1e-20)
    {s : ℝ} (hs : s ∈ D.K) {φ ψ : Sym} {t : ℝ} (ht : t ∈ win)
    (hle : D.L φ (D.ys + t) ≤ D.L ψ (D.ys + t)) :
    |D.Delta s ψ t - D.Delta s φ t - θ * (D.L ψ (D.ys + t) - D.L φ (D.ys + t))| ≤
      1e-20 * (D.L ψ (D.ys + t) - D.L φ (D.ys + t)) := by
  have hy := mem_base (D := D) ht
  set y := D.ys + t with hydef
  have hsub : ∀ x ∈ Icc (D.L φ y) (D.L ψ y), x ∈ D.hull y := fun x hx => hull_between hx
  have h := (convex_Icc (D.L φ y) (D.L ψ y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => D.Y y r - D.g s (D.U y r) - θ * r)
    (f' := fun r => D.b y r - D.g' s (D.U y r) * D.β y r - θ) (C := 1e-20)
    (x := D.L φ y) (y := D.L ψ y) (fun x hx => ?_)
    (fun x hx => hθ s hs y hy x (hsub x hx)) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hle)] at h
    refine le_trans (le_of_eq ?_) h
    simp only [Delta, ← hydef]
    congr 1; ring
  · have h1 := (hF.derivY y hy x (hsub x hx)).hasDerivWithinAt (s := Icc (D.L φ y) (D.L ψ y))
    have h2 := (hF.derivU y hy x (hsub x hx)).hasDerivWithinAt (s := Icc (D.L φ y) (D.L ψ y))
    have h3 := (hS.deriv s hs _ (U_mem hT hF hy (hsub x hx))).comp x h2
      fun z hz => U_mem hT hF hy (hsub z hz)
    have h4 : HasDerivWithinAt (fun r : ℝ => θ * r) θ (Icc (D.L φ y) (D.L ψ y)) x := by
      simpa using ((hasDerivAt_id x).const_mul θ).hasDerivWithinAt
    exact (h1.sub h3).sub h4

/-- Lemma `le:M`(b): "There is a number `θ ∈ [0.58, 0.59]` such that for `φ < ψ` in `𝓛_B` and all
`s`, `M(s,ψ) - M(s,φ) = θ (ψ - φ)(y_*) (1 ± 1e-10)`." -/
theorem M_sub_leaf (hT : D.ThinSet) (hS : D.StableLeaves) (hF : D.Fold) :
    ∃ θ ∈ Icc (0.58 : ℝ) 0.59, ∀ s ∈ D.K, ∀ φ ψ, D.L φ D.ys < D.L ψ D.ys →
      θ * (1 - 1e-10) * (D.L ψ D.ys - D.L φ D.ys) ≤ D.M s ψ - D.M s φ ∧
      D.M s ψ - D.M s φ ≤ θ * (1 + 1e-10) * (D.L ψ D.ys - D.L φ D.ys) := by
  obtain ⟨θ, hθ, hform⟩ := hF.form
  refine ⟨θ, hθ, fun s hs φ ψ hlt => ?_⟩
  obtain ⟨θ1, θ2⟩ := hθ
  have hd := sub_pos.2 hlt
  -- the bounds at a fixed `t`
  have key : ∀ t ∈ win, θ * (1 - 1e-10) * (D.L ψ D.ys - D.L φ D.ys) ≤
      D.Delta s ψ t - D.Delta s φ t ∧ D.Delta s ψ t - D.Delta s φ t ≤
        θ * (1 + 1e-10) * (D.L ψ D.ys - D.L φ D.ys) := by
    intro t ht
    have h1 := hT.order ys_mem_base hlt (mem_base ht)
    obtain ⟨h2, h3⟩ := hT.transfer hlt (mem_base ht)
    have h4 := abs_le.1 (Delta_sub hT hS hF hform hs ht h1.le)
    set d := D.L ψ D.ys - D.L φ D.ys
    set d' := D.L ψ (D.ys + t) - D.L φ (D.ys + t)
    have e1 : θ * (1 - 1e-10) * d ≤ (θ - 1e-20) * ((1 - 2e-19) * d) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hd.le
      norm_num at θ1 ⊢; linarith
    have e2 : (θ + 1e-20) * ((1 + 2e-19) * d) ≤ θ * (1 + 1e-10) * d := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hd.le
      norm_num at θ1 θ2 ⊢; linarith
    have e3 : (θ - 1e-20) * ((1 - 2e-19) * d) ≤ (θ - 1e-20) * d' := by
      refine mul_le_mul_of_nonneg_left h2 ?_
      norm_num at θ1 ⊢; linarith
    have e4 : (θ + 1e-20) * d' ≤ (θ + 1e-20) * ((1 + 2e-19) * d) := by
      refine mul_le_mul_of_nonneg_left h3 ?_
      norm_num at θ1 ⊢; linarith
    constructor
    · refine e1.trans (e3.trans ?_); linarith [h4.1]
    · refine le_trans ?_ (e4.trans e2); linarith [h4.2]
  obtain ⟨x, hx, h1, h2⟩ := exists_min hT hS hF hs φ
  obtain ⟨x', hx', h3, h4⟩ := exists_min hT hS hF hs ψ
  constructor
  · linarith [(key x' hx').1, h2 x' hx']
  · linarith [(key x hx).2, h4 x hx]

/-! ### Lemma `le:M`(a): the minimum is interior and the tangency is quadratic -/

lemma Delta_deriv (hT : D.ThinSet) (hS : D.StableLeaves) (hF : D.Fold) {s : ℝ} (hs : s ∈ D.K)
    (φ : Sym) {t : ℝ} (ht : t ∈ win) :
    HasDerivWithinAt (D.Delta s φ) (D.Delta' s φ t) win t := by
  have h3 := (hS.deriv s hs _ (U_leaf_mem hT hF φ ht)).comp t (hF.tangU φ t ht)
    fun z hz => U_leaf_mem hT hF φ hz
  exact (hF.tangY φ t ht).sub h3

lemma Delta'_deriv (hT : D.ThinSet) (hS : D.StableLeaves) (hF : D.Fold) {s : ℝ} (hs : s ∈ D.K)
    (φ : Sym) {t : ℝ} (ht : t ∈ win) :
    HasDerivWithinAt (D.Delta' s φ) (D.Delta'' s φ t) win t := by
  have h3 := (hS.deriv2 s hs _ (U_leaf_mem hT hF φ ht)).comp t (hF.tangU φ t ht)
    fun z hz => U_leaf_mem hT hF φ hz
  have h4 := (hF.accY φ t ht).sub (h3.mul (hF.accU φ t ht))
  refine h4.congr_deriv ?_
  simp only [Delta'', Function.comp]
  ring

/-- "`Δ'' ∈ [1.58, 1.62]`." -/
lemma Delta''_mem (hT : D.ThinSet) (hS : D.StableLeaves) (hF : D.Fold) {s : ℝ} (hs : s ∈ D.K)
    (φ : Sym) {t : ℝ} (ht : t ∈ win) : D.Delta'' s φ t ∈ Icc (1.58 : ℝ) 1.62 := by
  have hu := U_leaf_mem hT hF φ ht
  set u := D.U (D.ys + t) (D.L φ (D.ys + t)) with hudef
  have h1 := hF.Ay_mem φ t ht
  have h2 : |D.g' s u * D.Au φ t| ≤ 10 * 7e-5 := by
    rw [abs_mul]; exact mul_le_mul (hS.slope s hs u hu) (hF.Au_le φ t ht) (abs_nonneg _)
      (by norm_num)
  have h3 : |D.g'' s u * D.Tu φ t ^ 2| ≤ 1e8 * 2e-14 ^ 2 := by
    rw [abs_mul, abs_pow]
    have := hF.Tu_le φ t ht
    exact mul_le_mul (hS.curv s hs u hu) (by gcongr) (by positivity) (by norm_num)
  have h4 := abs_le.1 h2
  have h5 := abs_le.1 h3
  obtain ⟨h6, h7⟩ := h1
  norm_num at h4 h5 h6 h7
  unfold Delta''
  rw [← hudef]
  constructor <;> norm_num <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-- Lemma `le:M`(a): the minimum is attained at a point `t*` with `|t*| < 4e-39`, where `Δ'`
vanishes, and `Δ` is quadratic there. -/
theorem min_interior (hT : D.ThinSet) (hS : D.StableLeaves) (hF : D.Fold) {s : ℝ} (hs : s ∈ D.K)
    (φ : Sym) : ∃ c, |c| < 4e-39 ∧ D.Delta' s φ c = 0 ∧ D.Delta s φ c = D.M s φ ∧
      ∀ t ∈ win, 0.79 * (t - c) ^ 2 ≤ D.Delta s φ t - D.M s φ ∧
        D.Delta s φ t - D.M s φ ≤ 0.81 * (t - c) ^ 2 := by
  have ew : win = Icc (-(1e-35 : ℝ)) 1e-35 := rfl
  obtain ⟨c, h1, h2, h3⟩ := Convex.convex_min (f := D.Delta s φ) (f' := D.Delta' s φ)
    (f'' := D.Delta'' s φ) (ρ := 1e-35) (m₁ := 1.58) (m₂ := 1.62) (d := 5e-39) (by norm_num)
    (by norm_num) (by norm_num) (fun t ht => Delta_deriv hT hS hF hs φ ht)
    (fun t ht => Delta'_deriv hT hS hF hs φ ht) (fun t ht => (Delta''_mem hT hS hF hs φ ht).1)
    (fun t ht => (Delta''_mem hT hS hF hs φ ht).2) (hF.small s hs φ)
  have hc4 : |c| < 4e-39 := h1.trans (by norm_num)
  have hcw : c ∈ win := by
    rw [abs_lt] at hc4
    constructor
    · refine le_trans ?_ hc4.1.le; norm_num
    · refine hc4.2.le.trans ?_; norm_num
  obtain ⟨x, hx, h5, h6⟩ := exists_min hT hS hF hs φ
  have h7 : D.Delta s φ c = D.M s φ := by
    refine le_antisymm ?_ (h6 c hcw)
    have := (h3 x hx).1
    have h8 : (0 : ℝ) ≤ 1.58 / 2 * (x - c) ^ 2 := by positivity
    linarith
  refine ⟨c, hc4, h2, h7, fun t ht => ?_⟩
  have h9 := h3 t ht
  rw [h7] at h9
  constructor
  · refine le_trans (le_of_eq ?_) h9.1; norm_num
  · refine h9.2.trans (le_of_eq ?_); norm_num

/-- The curve `P(φ)`, parametrized by `t ↦ P(y_* + t, φ(y_* + t))`, has a quadratic tangency with
the graph `y = g_s(u)`: they have a common point, given by an interior point `t` of the window;
there the tangent vector `T₁(t)` of the first curve is a non-zero multiple of the tangent vector
`(g_s', 1)` of the second one; and the horizontal distance of the point with parameter `t'` to the
second curve is between `0.79 (t' - t)²` and `0.81 (t' - t)²`, always on the same side. -/
def QuadTangency (D : Model) (s : ℝ) (φ : Sym) : Prop :=
  ∃ t, |t| < 4e-39 ∧
    D.Y (D.ys + t) (D.L φ (D.ys + t)) = D.g s (D.U (D.ys + t) (D.L φ (D.ys + t))) ∧
    D.Tu φ t ≠ 0 ∧ D.Ty φ t = D.Tu φ t * D.g' s (D.U (D.ys + t) (D.L φ (D.ys + t))) ∧
    ∀ t' ∈ win, 0.79 * (t' - t) ^ 2 ≤
        D.Y (D.ys + t') (D.L φ (D.ys + t')) - D.g s (D.U (D.ys + t') (D.L φ (D.ys + t'))) ∧
      D.Y (D.ys + t') (D.L φ (D.ys + t')) - D.g s (D.U (D.ys + t') (D.L φ (D.ys + t'))) ≤
        0.81 * (t' - t) ^ 2

/-- Lemma `le:M`(a): "If `M(s,φ) = 0`, the curve `P(φ)` has a quadratic tangency with `g_s`." -/
theorem tangency_of_M_eq_zero (hT : D.ThinSet) (hS : D.StableLeaves) (hF : D.Fold) {s : ℝ}
    (hs : s ∈ D.K) {φ : Sym} (h : D.M s φ = 0) : D.QuadTangency s φ := by
  obtain ⟨c, h1, h2, h3, h4⟩ := min_interior hT hS hF hs φ
  rw [h] at h3 h4
  have hcw : c ∈ win := by
    rw [abs_lt] at h1
    constructor
    · refine le_trans ?_ h1.1.le; norm_num
    · refine h1.2.le.trans ?_; norm_num
  have h5 : D.Ty φ c = D.Tu φ c * D.g' s (D.U (D.ys + c) (D.L φ (D.ys + c))) := by
    unfold Delta' at h2; linarith
  refine ⟨c, h1, ?_, fun h0 => ?_, h5, fun t ht => ?_⟩
  · unfold Delta at h3; linarith
  · exact hF.T_ne φ c hcw (by rw [h5, h0, zero_mul]) h0
  · simpa [Delta] using h4 t ht

/-! ### Lemma `le:M`(c) -/

/-- "`M(s,φ) = y(c₁) - y(s)` up to `5e-55`." -/
lemma M_near (hT : D.ThinSet) (hS : D.StableLeaves) (hF : D.Fold) {s : ℝ} (hs : s ∈ D.K)
    (φ : Sym) : |D.M s φ - (D.yT - s)| ≤ 5e-55 := by
  obtain ⟨c, h1, -, -, h4⟩ := min_interior hT hS hF hs φ
  obtain ⟨h5, h6⟩ := h4 0 zero_mem_win
  have h7 : (0 - c) ^ 2 ≤ 4e-39 ^ 2 := by
    rw [zero_sub, neg_sq, ← sq_abs]; gcongr
  have h8 : 0 ≤ (0 - c) ^ 2 := by positivity
  have h9 : D.Delta s φ 0 = D.Y D.ys (D.L φ D.ys) - D.g s (D.U D.ys (D.L φ D.ys)) := by
    simp [Delta]
  have hu : D.U D.ys (D.L φ D.ys) ∈ strip D.uT := U_mem hT hF ys_mem_base (leaf_mem_hull φ _)
  have h10 := (convex_Icc (D.uT - 1e-48) (D.uT + 1e-48)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := D.g s) (f' := D.g' s) (C := 10) (x := D.uT) (y := D.U D.ys (D.L φ D.ys))
    (fun x hx => hS.deriv s hs x hx) (fun x hx => hS.slope s hs x hx) uT_mem_strip hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hS.through s hs] at h10
  have h11 : (10 : ℝ) * |D.U D.ys (D.L φ D.ys) - D.uT| ≤ 10 * 1e-60 := by
    have := hF.startU φ; gcongr
  have h12 := abs_le.1 (h10.trans h11)
  have h13 := abs_le.1 (hF.startY φ)
  rw [h9] at h5 h6
  norm_num at h5 h6 h7 h12 h13
  rw [abs_le]
  constructor <;> norm_num <;> linarith [h12.1, h12.2, h13.1, h13.2]

/-- Lemma `le:M`(c): "`M(X⁻,φ) > 0 > M(X⁺,φ)` for all `φ ∈ 𝓛_B`." -/
theorem M_ends (hT : D.ThinSet) (hS : D.StableLeaves) (hF : D.Fold) (hE : D.Ends) (φ : Sym) :
    0 < D.M D.Xm φ ∧ D.M D.Xp φ < 0 := by
  have h1 := abs_le.1 (M_near hT hS hF hE.left_mem φ)
  have h2 := abs_le.1 (M_near hT hS hF hE.right_mem φ)
  have h3 := hE.left
  have h4 := hE.right
  norm_num at h1 h2 h3 h4
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The arithmetic of "`|Δ'(0)| < 5e-39`" in the proof of Lemma `le:M`(a). Here `(V₁, V₂)` is the
tangent vector `V₁` of the critical curve at `c₁`, `m` is the difference of the slopes at `y_*`,
`b` and `β` are the factors with which it enters in `T₁(0)`, `e₁` and `e₂` are the changes that come
from the distance of the points, and `σ = g_s'`. -/
lemma deriv_zero_lt {V₁ V₂ m b β e₁ e₂ σ Ty Tu : ℝ} (hm : |m| ≤ 6e-39 + 1e-78) (hb : |b| ≤ 0.6)
    (hβ : |β| ≤ 7.5e-7) (he₁ : |e₁| ≤ 1e-50) (he₂ : |e₂| ≤ 1e-50) (hσ : |σ| ≤ 10)
    (hV : |V₁ - σ * V₂| < 1e-50) (hTy : Ty = V₁ + b * m + e₁) (hTu : Tu = V₂ + β * m + e₂) :
    |Ty - σ * Tu| < 5e-39 := by
  have e : Ty - σ * Tu = (V₁ - σ * V₂) + b * m - σ * (β * m) + e₁ - σ * e₂ := by
    rw [hTy, hTu]; ring
  have h1 : |b * m| ≤ 0.6 * (6e-39 + 1e-78) := by
    rw [abs_mul]; exact mul_le_mul hb hm (abs_nonneg _) (by norm_num)
  have h2 : |σ * (β * m)| ≤ 10 * (7.5e-7 * (6e-39 + 1e-78)) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul hσ (mul_le_mul hβ hm (abs_nonneg _) (by norm_num)) (by positivity)
      (by norm_num)
  have h3 : |σ * e₂| ≤ 10 * 1e-50 := by
    rw [abs_mul]; exact mul_le_mul hσ he₂ (abs_nonneg _) (by norm_num)
  rw [e]
  rw [abs_le] at h1 h2 h3 he₁
  rw [abs_lt] at hV ⊢
  norm_num at h1 h2 h3 he₁ hV ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, he₁.1, he₁.2, hV.1, hV.2]

/-! ### Lemma `le:dist`, last line, and Proposition `pr:thick` -/

/-- "Finally `e^{-0.06} w/(2.41H) > 3.8e32`", with the factor `0.999` for the slopes. -/
lemma ratio_gt : 3.8e32 * (2.41 * 1e-39) < Real.exp (-0.06) * (0.999 * 1e-6) := by
  have := Real.add_one_le_exp (-0.06 : ℝ)
  norm_num at this ⊢
  linarith

/-- Bounded distortion: if `G` maps `[p', q']` to a segment of length at most `2.41H` and `[p, q]`
to one of length at least `0.999 w`, and if `ln |G'|` varies by at most `0.06`, then
`q - p ≥ 3.8e32 (q' - p')`. This is "So in `S` `|Û \ U| ≥ N |U|`, `N = 3.8e32`" in Lemma
`le:dist`. -/
lemma length_ratio {G G' : ℝ → ℝ} {p q p' q' : ℝ} (hpq : p < q) (hpq' : p' < q')
    (hG : ∀ s ∈ Icc p q ∪ Icc p' q', HasDerivAt G (G' s) s ∧ G' s ≠ 0)
    (hlong : 0.999 * 1e-6 ≤ |G q - G p|) (hshort : |G q' - G p'| ≤ 2.41 * 1e-39)
    (hdist : ∀ s ∈ Icc p q ∪ Icc p' q', ∀ s' ∈ Icc p q ∪ Icc p' q',
      |Real.log (|G' s|) - Real.log (|G' s'|)| ≤ 0.06) :
    3.8e32 * (q' - p') ≤ q - p := by
  have mvt : ∀ {u v : ℝ}, u < v → (∀ s ∈ Icc u v, HasDerivAt G (G' s) s) →
      ∃ c ∈ Icc u v, |G v - G u| = |G' c| * (v - u) := by
    intro u v huv hd
    obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope G G' huv
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => hd s (Ioo_subset_Icc_self hs))
    refine ⟨c, Ioo_subset_Icc_self hc, ?_⟩
    rw [h, abs_div, abs_of_pos (sub_pos.2 huv), div_mul_cancel₀ _ (sub_pos.2 huv).ne']
  obtain ⟨c, hc, h1⟩ := mvt hpq fun s hs => (hG s (Or.inl hs)).1
  obtain ⟨c', hc', h2⟩ := mvt hpq' fun s hs => (hG s (Or.inr hs)).1
  have p1 := abs_pos.2 (hG c (Or.inl hc)).2
  have p2 := abs_pos.2 (hG c' (Or.inr hc')).2
  have h3 := (abs_le.1 (hdist c (Or.inl hc) c' (Or.inr hc'))).2
  rw [← Real.log_div p1.ne' p2.ne', Real.log_le_iff_le_exp (div_pos p1 p2), div_le_iff₀ p2] at h3
  rw [h1] at hlong
  rw [h2] at hshort
  have h4 : Real.exp (-0.06) * Real.exp 0.06 = 1 := by rw [← Real.exp_add]; norm_num
  have h5 := sub_pos.2 hpq
  have h6 := Real.exp_pos (-0.06)
  refine le_of_mul_le_mul_left ?_ p2
  calc |G' c'| * (3.8e32 * (q' - p')) = 3.8e32 * (|G' c'| * (q' - p')) := by ring
    _ ≤ 3.8e32 * (2.41 * 1e-39) := by gcongr
    _ ≤ Real.exp (-0.06) * (0.999 * 1e-6) := ratio_gt.le
    _ ≤ Real.exp (-0.06) * (|G' c| * (q - p)) := by gcongr
    _ ≤ Real.exp (-0.06) * (Real.exp 0.06 * |G' c'| * (q - p)) := by gcongr
    _ = (Real.exp (-0.06) * Real.exp 0.06) * (|G' c'| * (q - p)) := by ring
    _ = |G' c'| * (q - p) := by rw [h4, one_mul]

/-- "But `U` has length at most `2.41H` at its creation, and by the proof of Lemma `le:grow` vectors
are multiplied by at least `1e48` between time 1 and an arrival after `j₀`. So `|U| < 1e-86`." -/
theorem Holes.short (h : D.Holes) {e e' : ℝ} (hU : IsHole D.K e e') : e' - e < 1e-86 := by
  have hsub : Icc e e' ⊆ Icc D.Xm D.Xp := Icc_subset_Icc (h.subset hU.1).1 (h.subset hU.2.1).2
  have hd : ∀ s ∈ Icc e e', HasDerivAt (D.pos (D.birth e e')) (D.vel (D.birth e e') s) s :=
    fun s hs => h.deriv _ s (hsub hs)
  obtain ⟨c, hc, h1⟩ := exists_hasDerivAt_eq_slope _ _ hU.2.2.1
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  have h2 := h.growth e e' hU c (Ioo_subset_Icc_self hc)
  have h3 := h.length e e' hU
  have h4 := sub_pos.2 hU.2.2.1
  rw [h1, abs_div, abs_of_pos h4, le_div_iff₀ h4] at h2
  norm_num at h2 h3 ⊢
  linarith

/-- **Proposition `pr:thick`.** "Let `U ≠ V` be two holes, where `U` was not created before `V`.
At all ordinates in `𝒴` the horizontal distance of their strips is at least `N' = 3.7e32` times
the width of the strip of `U` at any ordinate in `𝒴`." Here `U = (e, e')` is to the left of
`V = (f, f')`. -/
theorem Holes.thick_left (h : D.Holes) {e e' f f' : ℝ} (hU : IsHole D.K e e')
    (hV : IsHole D.K f f') (hUV : e' ≤ f) (hb : D.birth f f' ≤ D.birth e e') {u u' : ℝ}
    (hu : u ∈ strip D.uT) (hu' : u' ∈ strip D.uT) :
    3.7e32 * (D.g e' u' - D.g e u') ≤ D.g f u - D.g e' u := by
  obtain ⟨q, h1, h2, h3, h4, h5⟩ := h.right_arc e e' f f' hU hV hUV hb
  have hsub : Icc e' q ∪ Icc e e' ⊆ Icc e q := union_subset
    (Icc_subset_Icc_left hU.2.2.1.le) (Icc_subset_Icc_right h1.le)
  have hsub' : Icc e q ⊆ Icc D.Xm D.Xp := Icc_subset_Icc (h.subset hU.1).1
    (h2.trans (h.subset hV.1).2)
  -- `T_n^y ≠ 0` on `Û`: it is large on `U`, and its logarithm varies by at most `0.06`
  have hne : ∀ s ∈ Icc e' q ∪ Icc e e', D.vel (D.birth e e') s ≠ 0 := by
    intro s hs h0
    have h6 := h.growth e e' hU e ⟨le_rfl, hU.2.2.1.le⟩
    have h7 := h4 e ⟨le_rfl, (hU.2.2.1.trans h1).le⟩ s (hsub hs)
    rw [h0, abs_zero, Real.log_zero, sub_zero] at h7
    have h8 : (0.06 : ℝ) < Real.log |D.vel (D.birth e e') e| := by
      rw [Real.lt_log_iff_exp_lt (by norm_num at h6; linarith)]
      have := Real.exp_bound_div_one_sub_of_interval (x := 0.06) (by norm_num) (by norm_num)
      norm_num at this h6 ⊢; linarith
    exact absurd ((le_abs_self _).trans h7) (not_le.2 h8)
  have h7 := length_ratio (G := D.pos (D.birth e e')) (G' := D.vel (D.birth e e')) h1 hU.2.2.1
    (fun s hs => ⟨h.deriv _ s (hsub' (hsub hs)), hne s hs⟩) h3 (h.length e e' hU)
    fun s hs s' hs' => h4 s (hsub hs) s' (hsub hs')
  have h8 := h.width e e' hU u' hu'
  have h9 := h5 u hu
  have h10 := sub_pos.2 hU.2.2.1
  norm_num at h7 h8 h9 ⊢
  linarith

/-- **Proposition `pr:thick`**, for `U = (f, f')` to the right of `V = (e, e')`. -/
theorem Holes.thick_right (h : D.Holes) {e e' f f' : ℝ} (hV : IsHole D.K e e')
    (hU : IsHole D.K f f') (hUV : e' ≤ f) (hb : D.birth e e' ≤ D.birth f f') {u u' : ℝ}
    (hu : u ∈ strip D.uT) (hu' : u' ∈ strip D.uT) :
    3.7e32 * (D.g f' u' - D.g f u') ≤ D.g f u - D.g e' u := by
  obtain ⟨q, h1, h2, h3, h4, h5⟩ := h.left_arc e e' f f' hV hU hUV hb
  have hsub : Icc q f ∪ Icc f f' ⊆ Icc q f' := union_subset
    (Icc_subset_Icc_right hU.2.2.1.le) (Icc_subset_Icc_left h1.le)
  have hsub' : Icc q f' ⊆ Icc D.Xm D.Xp := Icc_subset_Icc
    ((h.subset hV.2.1).1.trans h2) (h.subset hU.2.1).2
  have hne : ∀ s ∈ Icc q f ∪ Icc f f', D.vel (D.birth f f') s ≠ 0 := by
    intro s hs h0
    have h6 := h.growth f f' hU f ⟨le_rfl, hU.2.2.1.le⟩
    have h7 := h4 f ⟨h1.le, hU.2.2.1.le⟩ s (hsub hs)
    rw [h0, abs_zero, Real.log_zero, sub_zero] at h7
    have h8 : (0.06 : ℝ) < Real.log |D.vel (D.birth f f') f| := by
      rw [Real.lt_log_iff_exp_lt (by norm_num at h6; linarith)]
      have := Real.exp_bound_div_one_sub_of_interval (x := 0.06) (by norm_num) (by norm_num)
      norm_num at this h6 ⊢; linarith
    exact absurd ((le_abs_self _).trans h7) (not_le.2 h8)
  have h7 := length_ratio (G := D.pos (D.birth f f')) (G' := D.vel (D.birth f f')) h1 hU.2.2.1
    (fun s hs => ⟨h.deriv _ s (hsub' (hsub hs)), hne s hs⟩) h3 (h.length f f' hU)
    fun s hs s' hs' => h4 s (hsub hs) s' (hsub hs')
  have h8 := h.width f f' hU u' hu'
  have h9 := h5 u hu
  have h10 := sub_pos.2 hU.2.2.1
  norm_num at h7 h8 h9 ⊢
  linarith

/-! ### Proposition `pr:tang` -/

/-- The gap lemma applies, with `N = 3.7e32`, `r = 6.7e-29`, `θ₁ = θ(1 - 1e-10)`,
`θ₂ = θ(1 + 1e-10)`. -/
theorem Hyp.linked (H : D.Hyp) : ∃ θ ∈ Icc (0.58 : ℝ) 0.59, Linked D.K D.M (fun φ => D.L φ D.ys)
    D.Xm D.Xp 3.7e32 6.7e-29 (θ * (1 - 1e-10)) (θ * (1 + 1e-10)) := by
  obtain ⟨hT, hS, hH, hF, hE⟩ := H
  obtain ⟨θ, hθ, hslope⟩ := M_sub_leaf hT hS hF
  refine ⟨θ, hθ, ?_⟩
  refine
    { compact := hS.compact
      cont := continuousOn_M hT hS hF
      anti := fun s hs t ht hst φ => M_anti hT hS hF hs ht hst φ
      height_cont := hT.cont_symbol ys_mem_base
      height_inj := fun φ ψ h => by
        by_contra hne; exact hT.disj φ ψ hne _ ys_mem_base h
      slope := hslope
      thin := fun ω n c h => hT.ratio ω n c _ ys_mem_base h
      thick := fun e e' f f' hU hV hUV => ?_
      left_mem := hE.left_mem
      right_mem := hE.right_mem
      left_pos := fun φ => (M_ends hT hS hF hE φ).1
      right_neg := fun φ => (M_ends hT hS hF hE φ).2
      link := ?_ }
  · rcases le_total (D.birth f f') (D.birth e e') with hb | hb
    · refine Or.inl fun φ ψ => ?_
      obtain ⟨⟨u', hu', h1⟩, -⟩ := M_sub_stable hT hS hF hU.1 hU.2.1 φ
      obtain ⟨-, u, hu, h2⟩ := M_sub_stable hT hS hF hU.2.1 hV.1 ψ
      refine le_trans ?_ ((hH.thick_left hU hV hUV hb hu hu').trans h2)
      gcongr
    · refine Or.inr fun φ ψ => ?_
      obtain ⟨⟨u', hu', h1⟩, -⟩ := M_sub_stable hT hS hF hV.1 hV.2.1 φ
      obtain ⟨-, u, hu, h2⟩ := M_sub_stable hT hS hF hU.2.1 hV.1 ψ
      refine le_trans ?_ ((hH.thick_right hU hV hUV hb hu hu').trans h2)
      gcongr
  · -- "`U_φ` is not constant on `𝓛_B`": the size of `𝓛_B` is at least `5.0e-55`
    obtain ⟨φ, -, ψ, -, h1, h2⟩ := exists_extreme (hT.cont_symbol (ys_mem_base (D := D)))
      isCompact_univ ⟨fun _ => false, mem_univ _⟩
    rw [image_univ] at h1 h2
    have h3 := (hT.size _ ys_mem_base).1
    rw [h1.csInf_eq, h2.csSup_eq] at h3
    refine ⟨φ, ψ, ?_, fun e e' hU => ?_⟩
    · norm_num at h3 ⊢; linarith
    · obtain ⟨⟨u, hu, h4⟩, -⟩ := M_sub_stable hT hS hF hU.1 hU.2.1 φ
      have h5 := hH.width e e' hU u hu
      have h6 := hH.short hU
      have h7 : (0.57 : ℝ) * 5.0e-55 ≤ θ * (1 - 1e-10) * (D.L ψ D.ys - D.L φ D.ys) := by
        have : (0.57 : ℝ) ≤ θ * (1 - 1e-10) := by
          have := hθ.1; norm_num at this ⊢; linarith
        exact mul_le_mul this h3 (by norm_num) (by linarith)
      refine le_trans ?_ h7
      norm_num at h5 h6 ⊢
      linarith

/-- The first part of Proposition `pr:tang`: there are `φ ∈ 𝓛_B` and `s ∈ K₁` with `M(s,φ) = 0`. The
product of the thicknesses is `3.7e32 · 6.7e-29 > 2.4e4`. -/
theorem Hyp.exists_M_eq_zero (H : D.Hyp) : ∃ φ : Sym, ∃ s ∈ D.K, D.M s φ = 0 := by
  obtain ⟨θ, hθ, hL⟩ := H.linked
  have h1 := hθ.1
  refine gap_lemma hL (by norm_num) ?_ ?_
  · norm_num at h1 ⊢; linarith
  · norm_num at h1 ⊢; linarith

/-- **Proposition `pr:tang`.** "There are `φ ∈ 𝓛_B` and `s ∈ K₁` such that `P(φ)` has a quadratic
tangency with `g_s`." -/
theorem Hyp.exists_tangency (H : D.Hyp) : ∃ φ : Sym, ∃ s ∈ D.K, D.QuadTangency s φ := by
  obtain ⟨φ, s, hs, h⟩ := H.exists_M_eq_zero
  exact ⟨φ, s, hs, tangency_of_M_eq_zero H.thin H.stable H.fold hs h⟩

end Model

end RosslerNewhouse.Tangency
