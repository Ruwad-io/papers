import Mathlib

open scoped InnerProductSpace RealInnerProductSpace
open Matrix

/-!
# Article J — `lem:odd` (a) et (b), et graphes expanseurs d'ordre impair, preuves complètes

Multigraphe = `Multiset (V × V)`. On retire un sous-multiensemble `R ≤ E` d'arêtes, on ajoute un
sommet `w` (`none` dans `Option V`) et, pour chaque arête `{a,b}` retirée, les arêtes `{a,w}`,
`{b,w}`. Théorème `cut_addVertex` : pour tout `S ⊆ V` (indicatrice `S : V → Bool`) et `w` placé
d'un côté quelconque `c`, `cut_{E'}(S ∪ [c]{w}) ≥ cut_E(S)` — couvre les deux inégalités
`cut_{E'}(S) ≥ cut_E(S)` et `cut_{E'}(S ∪ {w}) ≥ cut_E(S)` de la preuve. Plus général que l'article :
les arêtes retirées n'ont pas besoin d'être disjointes.
`odd_b` : `lem:odd`(b) complet (régularité, absence de boucles, `ε(G') ≥ min(ε(G)/2, d)`, connexité).
`odd_a` : `lem:odd`(a), borne spectrale `ε(G) ≥ (d − θ₂)/2` (θ₂ = 2e valeur propre de la matrice
d'adjacence, théorème spectral de Mathlib), sans écart.
`odd_expanders` : graphes 10-réguliers sans boucle, connexes, `ε ≥ 1`, sur `2k+1` sommets (`k ≥ 5`),
sous l'hypothèse explicite `MSSHyp` (résultat extérieur Marcus–Spielman–Srivastava / Cohen :
graphes de Ramanujan bipartis 10-réguliers, ici seulement `θ₂ ≤ 6`, sur `2k` sommets) — admis.
-/

namespace MonotoneRealSat

/-! ### `lem:odd`(b): adding one vertex does not decrease cuts -/

variable {V : Type*} [DecidableEq V]

/-- Number of edges of the multigraph `E` cut by the side indicator `S`. -/
def cut {α : Type*} (S : α → Bool) (E : Multiset (α × α)) : ℕ :=
  E.countP (fun e => S e.1 ≠ S e.2)

/-- New multigraph on `V ⊔ {w}` (`w = none`): the edges of `R ≤ E` are removed and each removed
edge `{a,b}` is replaced by the two edges `{a,w}`, `{b,w}`. -/
def addVertex (E R : Multiset (V × V)) : Multiset (Option V × Option V) :=
  (E - R).map (fun e => (some e.1, some e.2)) +
    R.bind (fun e => ((some e.1, none) ::ₘ (some e.2, none) ::ₘ 0))

/-- Side of `S` extended to `V ⊔ {w}`, with `w` on side `c`. -/
def extend (S : V → Bool) (c : Bool) : Option V → Bool := fun o => o.elim c S

omit [DecidableEq V] in
lemma cut_bind_ge (S : V → Bool) (c : Bool) (R : Multiset (V × V)) :
    cut S R ≤ cut (extend S c) (R.bind (fun e => ((some e.1, none) ::ₘ (some e.2, none) ::ₘ 0))) := by
  induction R using Multiset.induction_on with
  | empty => simp [cut]
  | cons e R ih =>
    simp only [cut] at ih ⊢
    rw [Multiset.cons_bind, Multiset.countP_add, Multiset.countP_cons]
    have : (if S e.1 ≠ S e.2 then 1 else 0) ≤
        Multiset.countP (fun e => extend S c e.1 ≠ extend S c e.2)
          (((some e.1, none) ::ₘ (some e.2, none) ::ₘ 0) : Multiset (Option V × Option V)) := by
      rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_zero]
      cases h1 : S e.1 <;> cases h2 : S e.2 <;> cases c <;> simp [extend, h1, h2]
    omega

/-- `lem:odd`(b), combinatorial part: for every `S ⊆ V`, both `S` and `S ∪ {w}` cut at least as many
edges of the new multigraph as `S` cuts in `E`. -/
theorem cut_addVertex (E R : Multiset (V × V)) (hR : R ≤ E) (S : V → Bool) (c : Bool) :
    cut S E ≤ cut (extend S c) (addVertex E R) := by
  have hE : E = (E - R) + R := (tsub_add_cancel_of_le hR).symm
  have h1 : cut S (E - R) = cut (extend S c) ((E - R).map (fun e => (some e.1, some e.2))) := by
    unfold cut
    rw [Multiset.countP_map]
    simp only [Multiset.countP_eq_card_filter]
    rfl
  calc cut S E = cut S (E - R) + cut S R := by
        conv_lhs => rw [hE]
        simp [cut, Multiset.countP_add]
    _ ≤ cut (extend S c) ((E - R).map (fun e => (some e.1, some e.2))) +
          cut (extend S c) (R.bind (fun e => ((some e.1, none) ::ₘ (some e.2, none) ::ₘ 0))) := by
        rw [h1]; exact Nat.add_le_add_left (cut_bind_ge S c R) _
    _ = cut (extend S c) (addVertex E R) := by
        simp [cut, addVertex, Multiset.countP_add]


/-! ### `lem:odd`(b), the full statement -/

/-- Degree of `v` in the multigraph `E` (number of edges having `v` as an end; loopless graphs). -/
def deg {α : Type*} [DecidableEq α] (E : Multiset (α × α)) (v : α) : ℕ :=
  E.countP (fun e => e.1 = v ∨ e.2 = v)

/-- `E` is `d`-regular. -/
def Regular {α : Type*} [DecidableEq α] (E : Multiset (α × α)) (d : ℕ) : Prop := ∀ v, deg E v = d

/-- `E` has no loops. -/
def Loopless {α : Type*} (E : Multiset (α × α)) : Prop := ∀ e ∈ E, e.1 ≠ e.2

/-- Size of a vertex set given by its indicator. -/
def sz {α : Type*} [Fintype α] (S : α → Bool) : ℕ := (Finset.univ.filter (fun v => S v = true)).card

/-- `ε(G) ≥ e`, with `ε(G) = min {|Cut(S)|/|S| : 0 < |S| ≤ ⌊|V|/2⌋}` as in the article (for
`|V| ≥ 2` the minimum is over a nonempty finite set, so `ε(G) ≥ e ↔ ExpandsBy E e`). -/
def ExpandsBy {α : Type*} [Fintype α] (E : Multiset (α × α)) (e : ℝ) : Prop :=
  ∀ S : α → Bool, 0 < sz S → sz S ≤ Fintype.card α / 2 → e * sz S ≤ cut S E

/-- Connectedness: every nonempty proper vertex set is left by an edge. -/
def Connected' {α : Type*} (E : Multiset (α × α)) : Prop :=
  ∀ S : α → Bool, (∃ x, S x = true) → (∃ x, S x = false) → 0 < cut S E

lemma deg_map_some (E : Multiset (V × V)) (v : V) :
    deg (E.map (fun e => (some e.1, some e.2))) (some v) = deg E v := by
  rw [deg, deg, Multiset.countP_map, Multiset.countP_eq_card_filter]
  congr 1; apply Multiset.filter_congr; intro e _; simp

lemma deg_bind_some (R : Multiset (V × V)) (hR : Loopless R) (v : V) :
    deg (R.bind (fun e => ((some e.1, none) ::ₘ (some e.2, none) ::ₘ 0)) :
      Multiset (Option V × Option V)) (some v) = deg R v := by
  induction R using Multiset.induction_on with
  | empty => simp [deg]
  | cons e R ih =>
    have he : e.1 ≠ e.2 := hR e (Multiset.mem_cons_self _ _)
    have ih := ih (fun x hx => hR x (Multiset.mem_cons_of_mem hx))
    simp only [deg] at ih ⊢
    rw [Multiset.cons_bind, Multiset.countP_add, ih, Multiset.countP_cons, Multiset.countP_cons,
      Multiset.countP_cons, Multiset.countP_zero]
    by_cases h1 : e.1 = v <;> by_cases h2 : e.2 = v <;> simp [h1, h2] <;>
      first | omega | exact absurd (h1.trans h2.symm) he

lemma deg_bind_none (R : Multiset (V × V)) :
    deg (R.bind (fun e => ((some e.1, none) ::ₘ (some e.2, none) ::ₘ 0)) :
      Multiset (Option V × Option V)) none = 2 * Multiset.card R := by
  induction R using Multiset.induction_on with
  | empty => simp [deg]
  | cons e R ih =>
    simp only [deg] at ih ⊢
    rw [Multiset.cons_bind, Multiset.countP_add, ih, Multiset.countP_cons, Multiset.countP_cons,
      Multiset.countP_zero]
    simp; ring

lemma deg_sub (E R : Multiset (V × V)) (hR : R ≤ E) (v : V) : deg (E - R) v + deg R v = deg E v := by
  simp only [deg]
  rw [← Multiset.countP_add, tsub_add_cancel_of_le hR]

omit [DecidableEq V] in
lemma sz_extend [Fintype V] (S : V → Bool) (c : Bool) :
    sz (extend S c) = sz S + (if c then 1 else 0) := by
  simp only [sz, Finset.card_filter, Fintype.sum_option]
  cases c <;> simp [extend, add_comm] <;> rw [Finset.card_filter] <;> congr

lemma cut_not {α : Type*} (S : α → Bool) (E : Multiset (α × α)) :
    cut (fun v => !S v) E = cut S E := by
  unfold cut; congr 1; funext e; cases h1 : S e.1 <;> cases h2 : S e.2 <;> simp [h1, h2]

/-- `lem:odd`(b). `d` even, `G = (V,E)` a `d`-regular loopless multigraph on an even number of
vertices, `R ≤ E` (the edges `e_1, …, e_{d/2}`, `|R| = d/2`; the article takes them pairwise
disjoint, which is not needed here). `G'` (`addVertex E R` on `Option V`, `w = none`) is
`d`-regular, loopless, on `|V|+1` vertices, and `ε(G) ≥ e ⇒ ε(G') ≥ min(e/2, d)`; if `e > 0`,
`G'` is connected. -/
theorem odd_b [Fintype V] (d : ℕ) (E R : Multiset (V × V)) (hreg : Regular E d) (hloop : Loopless E)
    (heven : Even (Fintype.card V)) (hR : R ≤ E) (hcard : 2 * Multiset.card R = d) :
    Regular (addVertex E R) d ∧ Loopless (addVertex E R) ∧
      Fintype.card (Option V) = Fintype.card V + 1 ∧
      (∀ e : ℝ, ExpandsBy E e → ExpandsBy (addVertex E R) (min (e / 2) d)) ∧
      (∀ e : ℝ, 0 < e → ExpandsBy E e → Connected' (addVertex E R)) := by
  classical
  have hdeg : Regular (addVertex E R) d := by
    intro o
    cases o with
    | none =>
      simp only [addVertex, deg, Multiset.countP_add] at *
      have := deg_bind_none R
      simp only [deg] at this
      rw [this, Multiset.countP_map]
      simp [Multiset.countP_eq_card_filter, hcard]
    | some v =>
      have h1 := deg_map_some (E - R) v
      have h2 := deg_bind_some R (fun x hx => hloop x (Multiset.mem_of_le hR hx)) v
      have h3 := deg_sub E R hR v
      simp only [deg, addVertex, Multiset.countP_add] at *
      rw [h1, h2, h3]; exact hreg v
  have hcut_le : ∀ S : Option V → Bool,
      cut (fun v => S (some v)) E ≤ cut S (addVertex E R) := by
    intro S
    have := cut_addVertex E R hR (fun v => S (some v)) (S none)
    have e : extend (fun v => S (some v)) (S none) = S := by funext o; cases o <;> rfl
    rwa [e] at this
  have hexp : ∀ e : ℝ, ExpandsBy E e → ExpandsBy (addVertex E R) (min (e / 2) d) := by
    intro e he S hS0 hS
    obtain ⟨k, hk⟩ := heven
    have hsz := sz_extend (fun v => S (some v)) (S none)
    have e' : extend (fun v => S (some v)) (S none) = S := by funext o; cases o <;> rfl
    rw [e'] at hsz
    have hcardO : Fintype.card (Option V) / 2 = k := by
      rw [Fintype.card_option, hk]; omega
    rw [hcardO] at hS
    have hc0 : (0 : ℝ) ≤ cut S (addVertex E R) := by positivity
    by_cases hw : S none = true
    · rw [hw] at hsz; simp only [ite_true] at hsz
      by_cases h1 : sz (fun v => S (some v)) = 0
      · -- `S = {w}`: the cut has `d` edges
        have hSv : ∀ v, S (some v) = false := by
          intro v; by_contra h
          have : v ∈ Finset.univ.filter (fun v => S (some v) = true) := by simpa using h
          simp only [sz] at h1; rw [Finset.card_eq_zero] at h1; rw [h1] at this; simp at this
        have hcutw : cut S (addVertex E R) = d := by
          simp only [cut, addVertex, Multiset.countP_add, Multiset.countP_map]
          have : Multiset.countP (fun e : V × V => S (some e.1) ≠ S (some e.2)) (E - R) = 0 := by
            rw [Multiset.countP_eq_zero]; intro a _; simp [hSv]
          rw [← Multiset.countP_eq_card_filter, this, zero_add, ← hcard]
          clear this hreg hR hcard he hdeg hcut_le hc0
          induction R using Multiset.induction_on with
          | empty => simp
          | cons x R ih =>
            rw [Multiset.cons_bind, Multiset.countP_add, ih, Multiset.countP_cons,
              Multiset.countP_cons, Multiset.countP_zero]
            simp [hSv, hw]; ring
        rw [hsz, h1, hcutw]; push_cast; simp only [zero_add, mul_one]; exact min_le_right _ _
      · have hle : sz (fun v => S (some v)) ≤ Fintype.card V / 2 := by rw [hk]; omega
        have := he _ (by omega) hle
        have hc := hcut_le S
        rw [hsz]; push_cast
        rcases le_or_gt 0 e with hepos | heneg
        · calc min (e / 2) d * ((sz fun v => S (some v) : ℕ) + 1 : ℝ)
              ≤ e / 2 * ((sz fun v => S (some v) : ℕ) + 1 : ℝ) := by
                apply mul_le_mul_of_nonneg_right (min_le_left _ _); positivity
            _ ≤ e * (sz fun v => S (some v) : ℕ) := by
                have : (1 : ℝ) ≤ (sz fun v => S (some v) : ℕ) := by
                  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h1
                nlinarith
            _ ≤ _ := this
            _ ≤ _ := by exact_mod_cast hc
        · calc min (e / 2) d * ((sz fun v => S (some v) : ℕ) + 1 : ℝ)
              ≤ e / 2 * ((sz fun v => S (some v) : ℕ) + 1 : ℝ) := by
                apply mul_le_mul_of_nonneg_right (min_le_left _ _); positivity
            _ ≤ 0 := by
                apply mul_nonpos_of_nonpos_of_nonneg (by linarith); positivity
            _ ≤ _ := hc0
    · have hw : S none = false := by simpa using hw
      rw [hw] at hsz; simp only [Bool.false_eq_true, ite_false, add_zero] at hsz
      have hle : sz (fun v => S (some v)) ≤ Fintype.card V / 2 := by rw [hk]; omega
      have := he _ (by omega) hle
      have hc := hcut_le S
      rw [hsz]
      rcases le_or_gt 0 e with hepos | heneg
      · calc min (e / 2) d * ((sz fun v => S (some v) : ℕ) : ℝ)
            ≤ e * (sz fun v => S (some v) : ℕ) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact (min_le_left _ _).trans (by linarith)
          _ ≤ _ := this
          _ ≤ _ := by exact_mod_cast hc
      · calc min (e / 2) d * ((sz fun v => S (some v) : ℕ) : ℝ)
            ≤ e / 2 * ((sz fun v => S (some v) : ℕ) : ℝ) := by
              apply mul_le_mul_of_nonneg_right (min_le_left _ _); positivity
          _ ≤ 0 := by apply mul_nonpos_of_nonpos_of_nonneg (by linarith); positivity
          _ ≤ _ := hc0
  refine ⟨hdeg, ?_, Fintype.card_option, hexp, ?_⟩
  · intro x hx
    simp only [addVertex, Multiset.mem_add, Multiset.mem_map, Multiset.mem_bind] at hx
    rcases hx with ⟨a, ha, rfl⟩ | ⟨a, _, hx⟩
    · exact fun h => hloop a (Multiset.mem_of_le (Multiset.sub_le_self E R) ha)
        (Option.some_injective _ h)
    · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl <;> simp
  · intro e he hE S ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨k, hk⟩ := heven
    by_cases hd : d = 0
    · -- no edges; then `V` is empty, so `Option V` has one point
      exfalso
      obtain ⟨v⟩ : Nonempty V := by
        cases x with
        | some v => exact ⟨v⟩
        | none =>
          cases y with
          | some v => exact ⟨v⟩
          | none => rw [hx] at hy; exact absurd hy (by simp)
      · have hEz : ∀ S, cut S E = 0 := by
          intro S
          simp only [cut, Multiset.countP_eq_zero]
          intro a ha _
          have h := hreg a.1; rw [hd, deg, Multiset.countP_eq_zero] at h
          exact h a ha (Or.inl rfl)
        have h1 : 0 < sz (fun u => decide (u = v)) := by
          simp only [sz]; apply Finset.card_pos.mpr; exact ⟨v, by simp⟩
        have hcV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
        have h2 : sz (fun u => decide (u = v)) ≤ Fintype.card V / 2 := by
          have : sz (fun u => decide (u = v)) = 1 := by
            simp only [sz]; rw [Finset.card_eq_one]; exact ⟨v, by ext; simp⟩
          rw [this]; omega
        have := hE _ h1 h2
        rw [hEz, Nat.cast_zero] at this
        have : (0 : ℝ) < e * sz (fun u => decide (u = v)) := by
          apply mul_pos he; exact_mod_cast h1
        linarith
    have hmin : 0 < min (e / 2) (d : ℝ) := by
      apply lt_min (by linarith); exact_mod_cast Nat.pos_of_ne_zero hd
    have hE' := hexp e hE
    have hcardO : Fintype.card (Option V) / 2 = k := by rw [Fintype.card_option, hk]; omega
    have htot : sz S + sz (fun v => !S v) = Fintype.card (Option V) := by
      simp only [sz]
      rw [← Finset.card_union_of_disjoint]
      · rw [← Finset.card_univ]; congr 1; ext o; cases S o <;> simp
      · rw [Finset.disjoint_left]; intro o; simp
    have hpos1 : 0 < sz S := Finset.card_pos.mpr ⟨x, by simp [hx]⟩
    have hpos2 : 0 < sz (fun v => !S v) := Finset.card_pos.mpr ⟨y, by simp [hy]⟩
    rw [Fintype.card_option, hk] at htot
    by_cases hS : sz S ≤ k
    · have := hE' S hpos1 (by rw [hcardO]; exact hS)
      have : (0 : ℝ) < cut S (addVertex E R) :=
        lt_of_lt_of_le (mul_pos hmin (by exact_mod_cast hpos1)) this
      exact_mod_cast this
    · have := hE' _ hpos2 (by rw [hcardO]; omega)
      rw [cut_not] at this
      have : (0 : ℝ) < cut S (addVertex E R) :=
        lt_of_lt_of_le (mul_pos hmin (by exact_mod_cast hpos2)) this
      exact_mod_cast this

/-! ### `lem:odd`(a), spectral bound -/

section spectral

/-- Second-eigenvalue Rayleigh bound: `T` symmetric, `u ≠ 0` an eigenvector for `d`, and
`⟪x,Tx⟫ ≤ d‖x‖²` for all `x`; then for `x ⊥ u`, `⟪x,Tx⟫ ≤ λ₂‖x‖²`, `λ₂` the second largest
eigenvalue (with multiplicity). -/
theorem rayleigh_second {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) {N : ℕ}
    (hn : Module.finrank ℝ E = N) (h1 : 1 < N) (u : E) (hu0 : u ≠ 0) (d : ℝ) (hu : T u = d • u)
    (hle : ∀ x, ⟪x, T x⟫ ≤ d * ⟪x, x⟫) (x : E) (hx : ⟪u, x⟫ = 0) :
    ⟪x, T x⟫ ≤ hT.eigenvalues hn ⟨1, h1⟩ * ⟪x, x⟫ := by
  set b := hT.eigenvectorBasis hn
  set lam := hT.eigenvalues hn
  set θ := lam ⟨1, h1⟩
  by_cases hθ : d ≤ θ
  · exact (hle x).trans (mul_le_mul_of_nonneg_right hθ real_inner_self_nonneg)
  push Not at hθ
  have hTx : T x = ∑ i, (lam i * ⟪b i, x⟫) • b i := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]; congr 1; funext i
    rw [map_smul, hT.apply_eigenvectorBasis, smul_smul]
    simp [lam, b, mul_comm]
  have hexp : ⟪x, T x⟫ = ∑ i, lam i * ⟪b i, x⟫ ^ 2 := by
    rw [hTx, inner_sum]; congr 1; funext i
    rw [inner_smul_right, real_inner_comm]; ring
  have hnorm : ⟪x, x⟫ = ∑ i, ⟪b i, x⟫ ^ 2 := by
    rw [← b.sum_inner_mul_inner x x]; congr 1; funext i; rw [real_inner_comm]; ring
  -- `u` is a multiple of `b 0`
  have hβ : ∀ i, i ≠ ⟨0, by omega⟩ → ⟪b i, u⟫ = 0 := by
    intro i hi
    have h1' : lam i * ⟪b i, u⟫ = d * ⟪b i, u⟫ := by
      have := hT (b i) u
      rw [hu, hT.apply_eigenvectorBasis, inner_smul_left, inner_smul_right] at this
      simpa [lam, b] using this
    have hli : lam i ≤ θ := hT.eigenvalues_antitone hn (by
      rw [Fin.le_iff_val_le_val]; have : i.val ≠ 0 := fun h => hi (Fin.ext h); simp; omega)
    have : (lam i - d) * ⟪b i, u⟫ = 0 := by rw [sub_mul, h1', sub_self]
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  set i0 : Fin N := ⟨0, by omega⟩
  have hu' : u = ⟪b i0, u⟫ • b i0 := by
    conv_lhs => rw [← b.sum_repr' u]
    rw [Finset.sum_eq_single i0]
    · intro i _ hi; rw [hβ i hi, zero_smul]
    · simp
  have hc0 : ⟪b i0, x⟫ = 0 := by
    have hb0 : ⟪b i0, u⟫ ≠ 0 := by
      intro h; apply hu0; rw [hu', h, zero_smul]
    rw [hu', inner_smul_left] at hx
    simpa [hb0] using hx
  rw [hexp, hnorm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = i0
  · rw [hi, hc0]; simp
  · have hli : lam i ≤ θ := hT.eigenvalues_antitone hn (by
      rw [Fin.le_iff_val_le_val]; have : i.val ≠ 0 := fun h => hi (Fin.ext h); simp; omega)
    exact mul_le_mul_of_nonneg_right hli (sq_nonneg _)


variable [Fintype V]


/-- Adjacency matrix of a multigraph, with multiplicities. -/
noncomputable def adj (E : Multiset (V × V)) : Matrix V V ℝ :=
  fun a b => (E.countP (fun e => (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a)) : ℝ)

omit [Fintype V] in
lemma adj_cons (e : V × V) (E : Multiset (V × V)) (a b : V) :
    adj (e ::ₘ E) a b = adj E a b +
      (if (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a) then 1 else 0) := by
  simp only [adj, Multiset.countP_cons]; push_cast; ring

lemma adj_symm (E : Multiset (V × V)) : (adj E).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, adj]
  congr 1; apply Multiset.countP_congr rfl; intro e _; rw [or_comm]

lemma quad (E : Multiset (V × V)) (hl : Loopless E) (x : V → ℝ) :
    x ⬝ᵥ (adj E *ᵥ x) = (E.map (fun e => 2 * x e.1 * x e.2)).sum := by
  induction E using Multiset.induction_on with
  | empty => simp [adj, dotProduct, Matrix.mulVec]
  | cons e E ih =>
    have he : e.1 ≠ e.2 := hl e (Multiset.mem_cons_self _ _)
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih (fun f hf => hl f (Multiset.mem_cons_of_mem hf))]
    simp only [dotProduct, Matrix.mulVec, adj_cons, add_mul, Finset.sum_add_distrib, mul_add]
    rw [add_comm]; congr 1
    have : ∀ a b : V, (if (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a) then (1 : ℝ) else 0) =
        (if e.1 = a then (if e.2 = b then 1 else 0) else 0) +
        (if e.2 = a then (if e.1 = b then 1 else 0) else 0) := by
      intro a b
      by_cases h1 : e.1 = a <;> by_cases h2 : e.2 = b <;> by_cases h3 : e.1 = b <;>
        by_cases h4 : e.2 = a <;> simp_all
    simp only [this, add_mul, Finset.sum_add_distrib, mul_add, ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const_zero, mul_ite, mul_zero]
    ring

lemma lin (E : Multiset (V × V)) (hl : Loopless E) (x : V → ℝ) :
    ∑ a, (deg E a : ℝ) * x a ^ 2 = (E.map (fun e => x e.1 ^ 2 + x e.2 ^ 2)).sum := by
  induction E using Multiset.induction_on with
  | empty => simp [deg]
  | cons e E ih =>
    have he : e.1 ≠ e.2 := hl e (Multiset.mem_cons_self _ _)
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih (fun f hf => hl f (Multiset.mem_cons_of_mem hf))]
    simp only [deg, Multiset.countP_cons]
    have : ∀ a : V, ((Multiset.countP (fun e => e.1 = a ∨ e.2 = a) E +
        if e.1 = a ∨ e.2 = a then 1 else 0 : ℕ) : ℝ) =
        (Multiset.countP (fun e => e.1 = a ∨ e.2 = a) E : ℝ) +
          ((if e.1 = a then 1 else 0) + (if e.2 = a then 1 else 0)) := by
      intro a
      by_cases h1 : e.1 = a <;> by_cases h2 : e.2 = a <;> simp_all
    simp only [this, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring

lemma rowsum (E : Multiset (V × V)) (hl : Loopless E) (a : V) :
    ∑ b, adj E a b = deg E a := by
  induction E using Multiset.induction_on with
  | empty => simp [deg, adj]
  | cons e E ih =>
    have he : e.1 ≠ e.2 := hl e (Multiset.mem_cons_self _ _)
    simp only [adj_cons, Finset.sum_add_distrib, ih (fun f hf => hl f (Multiset.mem_cons_of_mem hf)),
      deg, Multiset.countP_cons]
    push_cast; congr 1
    have : ∀ b : V, (if (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a) then (1 : ℝ) else 0) =
        (if e.1 = a then (if e.2 = b then 1 else 0) else 0) +
        (if e.2 = a then (if e.1 = b then 1 else 0) else 0) := by
      intro b
      by_cases h1 : e.1 = a <;> by_cases h2 : e.2 = b <;> by_cases h3 : e.1 = b <;>
        by_cases h4 : e.2 = a <;> simp_all
    simp only [this, Finset.sum_add_distrib]
    by_cases h1 : e.1 = a <;> by_cases h2 : e.2 = a <;> simp_all

lemma cut_eq_sum (S : V → Bool) (E : Multiset (V × V)) (x : V → ℝ) (c : ℝ)
    (hx : ∀ a, x a = (if S a then 1 else 0) - c) :
    (cut S E : ℝ) = (E.map (fun e => (x e.1 - x e.2) ^ 2)).sum := by
  induction E using Multiset.induction_on with
  | empty => simp [cut]
  | cons e E ih =>
    simp only [cut, Multiset.countP_cons, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    push_cast; rw [ih, hx, hx]
    cases S e.1 <;> cases S e.2 <;> simp <;> ring



lemma key_identity (E : Multiset (V × V)) (hl : Loopless E) (d : ℕ) (hreg : ∀ v, deg E v = d)
    (x : V → ℝ) :
    d * (x ⬝ᵥ x) - x ⬝ᵥ (adj E *ᵥ x) = (E.map (fun e => (x e.1 - x e.2) ^ 2)).sum := by
  have h1 : (d : ℝ) * (x ⬝ᵥ x) = ∑ a, (deg E a : ℝ) * x a ^ 2 := by
    simp only [hreg, dotProduct, Finset.mul_sum]; congr 1; funext a; ring
  rw [h1, lin E hl, quad E hl]
  clear h1 hreg
  induction E using Multiset.induction_on with
  | empty => simp
  | cons e E ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [← ih (fun f hf => hl f (Multiset.mem_cons_of_mem hf))]; ring

/-- `lem:odd`(a). `G` a `d`-regular loopless multigraph on `|V| ≥ 2` vertices, `θ₂` the second
largest eigenvalue (with multiplicity, `eigenvalues₀` is sorted decreasingly) of its adjacency
matrix (with multiplicities). Then `ε(G) ≥ (d - θ₂)/2`, i.e. `(d-θ₂)/2 · |S| ≤ |Cut(S)|` for all
`0 < |S| ≤ ⌊|V|/2⌋`. -/
theorem odd_a (E : Multiset (V × V)) (d : ℕ) (hreg : ∀ v, deg E v = d) (hl : Loopless E)
    (h2 : 1 < Fintype.card V) (S : V → Bool) (hS0 : 0 < sz S) (hS : sz S ≤ Fintype.card V / 2) :
    (d - (adj_symm E).eigenvalues₀ ⟨1, h2⟩) / 2 * sz S ≤ cut S E := by
  set A := adj E
  have hA := adj_symm E
  set T := Matrix.toEuclideanLin A
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hθ : hA.eigenvalues₀ ⟨1, h2⟩ = hT.eigenvalues finrank_euclideanSpace ⟨1, h2⟩ := rfl
  set θ := hA.eigenvalues₀ ⟨1, h2⟩
  have hinner : ∀ f g : V → ℝ, ⟪WithLp.toLp 2 f, WithLp.toLp 2 g⟫ = f ⬝ᵥ g := by
    intro f g; rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  have hTf : ∀ f : V → ℝ, T (WithLp.toLp 2 f) = WithLp.toLp 2 (A *ᵥ f) := fun f => rfl
  -- the Rayleigh bound on vectors orthogonal to `1`
  have hray : ∀ f : V → ℝ, (fun _ => (1 : ℝ)) ⬝ᵥ f = 0 → f ⬝ᵥ (A *ᵥ f) ≤ θ * (f ⬝ᵥ f) := by
    intro f hf
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v0⟩ := hne
    have := rayleigh_second T hT finrank_euclideanSpace h2 (WithLp.toLp 2 (fun _ => (1 : ℝ)))
      (by
        intro h
        have := congrArg (fun y : EuclideanSpace ℝ V => y v0) h
        simp at this)
      d
      (by
        rw [hTf]; congr 1; funext a
        simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
        rw [rowsum E hl a, hreg a]
        change (d : ℝ) = d * 1; ring)
      (by
        intro y
        obtain ⟨g, rfl⟩ : ∃ g, y = WithLp.toLp 2 g := ⟨y.ofLp, rfl⟩
        rw [hTf, hinner, hinner]
        have := key_identity E hl d hreg g
        have : 0 ≤ (E.map (fun e => (g e.1 - g e.2) ^ 2)).sum :=
          Multiset.sum_nonneg (fun z hz => by
            obtain ⟨e, _, rfl⟩ := Multiset.mem_map.mp hz; positivity)
        linarith)
      (WithLp.toLp 2 f) (by rw [hinner]; exact hf)
    rw [hTf, hinner, hinner, ← hθ] at this
    exact this
  -- the test vector `x = 1_S - (|S|/|V|) 1`
  set s : ℝ := (sz S : ℝ)
  set v : ℝ := (Fintype.card V : ℝ)
  have hv : 0 < v := by simp only [v]; exact_mod_cast (show 0 < Fintype.card V by omega)
  set x : V → ℝ := fun a => (if S a then 1 else 0) - s / v
  have hind : ∑ a, (if S a then (1 : ℝ) else 0) = s := by
    rw [Finset.sum_boole]; simp only [s, sz]
  have hsum : (fun _ => (1 : ℝ)) ⬝ᵥ x = 0 := by
    simp only [dotProduct, one_mul, x, Finset.sum_sub_distrib, hind, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp only [v] at hv ⊢; field_simp; ring
  have hxx : x ⬝ᵥ x = s * (v - s) / v := by
    have : ∀ a, x a * x a = (if S a then (1 : ℝ) else 0) * (1 - 2 * (s / v)) + (s / v) ^ 2 := by
      intro a; simp only [x]; cases S a <;> simp <;> ring
    simp only [dotProduct, this, Finset.sum_add_distrib, ← Finset.sum_mul, hind, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp; ring
  have hcut : (cut S E : ℝ) = d * (x ⬝ᵥ x) - x ⬝ᵥ (A *ᵥ x) := by
    rw [key_identity E hl d hreg x]; exact cut_eq_sum S E x (s / v) (fun a => rfl)
  have hR := hray x hsum
  have hc0 : (0 : ℝ) ≤ cut S E := by positivity
  have hs2 : 2 * s ≤ v := by
    simp only [s, v]; have : 2 * sz S ≤ Fintype.card V := by omega
    exact_mod_cast this
  have hs0 : 0 ≤ s := by positivity
  rcases le_or_gt θ d with h | h
  · have h1 : (d - θ) * (x ⬝ᵥ x) ≤ cut S E := by rw [hcut]; nlinarith
    have h2' : s / 2 ≤ x ⬝ᵥ x := by
      rw [hxx, le_div_iff₀ hv]; nlinarith
    calc (d - θ) / 2 * s = (d - θ) * (s / 2) := by ring
      _ ≤ (d - θ) * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left h2' (by linarith)
      _ ≤ _ := h1
  · have : (d - θ) / 2 * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hs0
    linarith


lemma handshake (E : Multiset (V × V)) (hl : Loopless E) :
    ∑ v, deg E v = 2 * Multiset.card E := by
  induction E using Multiset.induction_on with
  | empty => simp [deg]
  | cons e E ih =>
    have he : e.1 ≠ e.2 := hl e (Multiset.mem_cons_self _ _)
    have ih := ih (fun f hf => hl f (Multiset.mem_cons_of_mem hf))
    simp only [deg, Multiset.countP_cons, Finset.sum_add_distrib] at ih ⊢
    rw [ih, Multiset.card_cons]
    have : ∑ v : V, (if e.1 = v ∨ e.2 = v then 1 else 0) = 2 := by
      rw [Finset.sum_boole]
      have : Finset.univ.filter (fun v => e.1 = v ∨ e.2 = v) = {e.1, e.2} := by
        ext v; simp [eq_comm]
      rw [this, Finset.card_pair he]; rfl
    rw [this]; ring

/-- Bipartite Ramanujan multigraphs (Marcus–Spielman–Srivastava, Thm 1.1; computable in polynomial
time by Cohen): an EXTERNAL theorem, taken as an explicit hypothesis, for degree 10. For every
`k ≥ 1` there is a `10`-regular loopless multigraph on `2k` vertices whose second largest
adjacency eigenvalue is `≤ 2√9 = 6` (the article: all eigenvalues other than `±10` have absolute
value `< 6`; we only use `θ₂ ≤ 6`). -/
def MSSHyp : Prop :=
  ∀ k (hk : 1 ≤ k), ∃ E : Multiset (Fin (2 * k) × Fin (2 * k)), Regular E 10 ∧ Loopless E ∧
    (adj_symm E).eigenvalues₀ ⟨1, by simp; omega⟩ ≤ 6

/-- The graphs of the proof of `thm:formula` (the "small repair" of `PR17`): under `MSSHyp`, for
every odd order `v = 2k+1 ≥ 11` there is a connected `10`-regular loopless multigraph on `v`
vertices with `ε ≥ 1` (`ε(G_k) ≥ 2` by `lem:odd`(a), then `lem:odd`(b)). -/
theorem odd_expanders (hMSS : MSSHyp) (k : ℕ) (hk : 5 ≤ k) :
    ∃ E' : Multiset (Option (Fin (2 * k)) × Option (Fin (2 * k))),
      Fintype.card (Option (Fin (2 * k))) = 2 * k + 1 ∧ Regular E' 10 ∧ Loopless E' ∧
      ExpandsBy E' 1 ∧ Connected' E' := by
  obtain ⟨E, hreg, hl, hθ⟩ := hMSS k (by omega)
  have h2 : 1 < Fintype.card (Fin (2 * k)) := by simp; omega
  have hexp : ExpandsBy E 2 := by
    intro S hS0 hS
    have := odd_a E 10 hreg hl h2 S hS0 hS
    have h' : (2 : ℝ) ≤ ((10 : ℕ) - (adj_symm E).eigenvalues₀ ⟨1, h2⟩) / 2 := by
      push_cast; linarith
    calc (2 : ℝ) * sz S ≤ ((10 : ℕ) - (adj_symm E).eigenvalues₀ ⟨1, h2⟩) / 2 * sz S :=
          mul_le_mul_of_nonneg_right h' (by positivity)
      _ ≤ _ := this
  -- five edges
  have hcard : Multiset.card E = 10 * k := by
    have := handshake E hl
    have hr : ∀ v, deg E v = 10 := hreg
    simp only [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  obtain ⟨l, hlE⟩ := Quot.exists_rep E
  set R : Multiset (Fin (2 * k) × Fin (2 * k)) := ↑(l.take 5)
  have hRE : R ≤ E := by
    rw [← hlE]; exact Multiset.coe_le.mpr (List.take_sublist 5 l).subperm
  have hRc : 2 * Multiset.card R = 10 := by
    have hlen : l.length = 10 * k := by
      have : Multiset.card (Quot.mk _ l : Multiset _) = 10 * k := by rw [hlE]; exact hcard
      simpa using this
    simp only [R, Multiset.coe_card, List.length_take, hlen]; omega
  obtain ⟨hreg', hl', hcardO, hexp', hconn⟩ :=
    odd_b 10 E R hreg hl ⟨k, by simp; ring⟩ hRE hRc
  refine ⟨addVertex E R, by simp, hreg', hl', ?_, hconn 2 (by norm_num) hexp⟩
  have := hexp' 2 hexp
  intro S hS0 hS
  have h := this S hS0 hS
  have : min ((2 : ℝ) / 2) ((10 : ℕ) : ℝ) = 1 := by norm_num
  rwa [this] at h

end spectral

end MonotoneRealSat

#print axioms MonotoneRealSat.cut_addVertex
#print axioms MonotoneRealSat.odd_b
#print axioms MonotoneRealSat.odd_a
#print axioms MonotoneRealSat.odd_expanders
