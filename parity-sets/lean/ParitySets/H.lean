/-
# Article H — admissible sets (`x_v((Ax)_v + ℓ_v) = 0` over `F_2`)

Formalised statements (labels of `dernier-tour/H/main.tex`):

* `sum_N_eq_three_pow` — `cor:max` (ii): `∑_ℓ N_ℓ(G) = 3^n`. Faithful.
* `translate_iff`, `c_eq_N` — `prop:translate`: the map `x ↦ x + 1_W` is a bijection from the sets counted by
  `c_σ(G)` onto `S_ℓ(G)`; hence `c_σ(G) = N_ℓ(G)`. Faithful (proved for any square matrix over `ZMod 2`, a
  fortiori for adjacency matrices). Patterns `σ v` are elements of `ZMod 2 × ZMod 2` different from `I = (0,0)`.
* `lc_adm_iff`, `N_localComplement` — `cor:lcspec`: `N_ℓ(G*i) = N_{ℓ + ℓ_i a}(G)`, through the explicit involution
  `x ↦ x + (aᵀx + ℓ_i + 1) e_i` described after the corollary. Faithful. `adjMatrix_localComplement` is the
  matrix fact `A' = A + a aᵀ + diag(a)` used in the proof of `lem:lc`.
* `multiset_N_localComplement` — `cor:lcspec`: the multiset `{N_ℓ(G)}_ℓ` is invariant under `G ↦ G*i`.
* `corona_adm_iff`, `N_corona` — `lem:coronacount` for `ℓ ≡ 1` and the "if" direction of `thm:corona`:
  in the corona `H ∘ K_1` (concrete model on `W ⊕ W`; every corona is isomorphic to one of these), an admissible
  set is determined by its trace on the core, and `N_1(H ∘ K_1) = 2^{|W|}`. Special case `ℓ ≡ 1` of
  `lem:coronacount` (the general-`ℓ` formula is not formalised).
* `rankone` — `lem:rankone`, "only if" direction, from condition `eq:twins`: a connected graph on `n ≥ 3`
  vertices such that, for all `u ≠ v`, `N(u)∖{v} = N(v)∖{u}` whenever both are nonempty, is complete or a star.
  The step `ρ_G({u,v}) = 1 ⟹ eq:twins` (rank of a 0/1 matrix over `F_2`) and the "if" direction are not
  formalised.
* `lcPresc_involutive` — the map `ℓ ↦ ℓ + ℓ_i a` is an involution (part of `cor:lcspec`).

The vector form `Adm` of admissibility is the paper's equation `eq:system`; `adm_ind_iff` proves that, for an
indicator vector `1_S`, it is the set condition `|N(v) ∩ S| ≡ ℓ_v (mod 2)` for all `v ∈ S` (definition of
`ℓ`-admissible in the introduction).
-/
import Mathlib

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ParitySets

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `x` is `ℓ`-admissible for the matrix `A` (equation `eq:system`). -/
def Adm (A : Matrix V V (ZMod 2)) (ℓ x : V → ZMod 2) : Prop :=
  ∀ v, x v * ((A *ᵥ x) v + ℓ v) = 0

instance (A : Matrix V V (ZMod 2)) (ℓ : V → ZMod 2) : DecidablePred (Adm A ℓ) :=
  fun x => by unfold Adm; infer_instance

/-- `N_ℓ` for a matrix. -/
def NM (A : Matrix V V (ZMod 2)) (ℓ : V → ZMod 2) : ℕ := Fintype.card {x // Adm A ℓ x}

/-- `N_ℓ(G)`: the number of `ℓ`-admissible vertex sets of `G`. -/
def N (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : V → ZMod 2) : ℕ :=
  NM (G.adjMatrix (ZMod 2)) ℓ

/-! ## Set form of admissibility -/

/-- Indicator vector of `S ⊆ V`. -/
def ind (S : Finset V) : V → ZMod 2 := fun v => if v ∈ S then 1 else 0

lemma mulVec_ind (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    (G.adjMatrix (ZMod 2) *ᵥ ind S) v = ((G.neighborFinset v ∩ S).card : ZMod 2) := by
  simp only [mulVec, dotProduct, ind, SimpleGraph.adjMatrix_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  have : G.neighborFinset v ∩ S = Finset.univ.filter (fun i => G.Adj v i ∧ i ∈ S) := by
    ext; simp
  rw [this, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h1 : u ∈ S <;> by_cases h2 : G.Adj v u <;> simp [h1, h2]

/-- `eq:system` is the set condition `deg_{G[S]}(v) ≡ ℓ_v (mod 2)` for every `v ∈ S`. -/
theorem adm_ind_iff (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : V → ZMod 2) (S : Finset V) :
    Adm (G.adjMatrix (ZMod 2)) ℓ (ind S) ↔
      ∀ v ∈ S, ((G.neighborFinset v ∩ S).card : ZMod 2) = ℓ v := by
  unfold Adm
  refine forall_congr' fun v => ?_
  rw [mulVec_ind]
  generalize ((G.neighborFinset v ∩ S).card : ZMod 2) = c
  by_cases hv : v ∈ S
  · simp only [ind, hv, if_true, one_mul, true_implies]
    revert c; generalize ℓ v = l; revert l; decide
  · simp [ind, hv]

/-! ## `cor:max` (ii) : `∑_ℓ N_ℓ(G) = 3^n` -/

lemma local_count (a c : ZMod 2) :
    (∑ b : ZMod 2, if a * (c + b) = 0 then (1 : ℕ) else 0) = if a = 0 then 2 else 1 := by
  fin_cases a <;> fin_cases c <;> decide

/-- Holds for every square matrix over `F_2`, in particular for `G.adjMatrix`. -/
theorem sum_NM_eq_three_pow (A : Matrix V V (ZMod 2)) :
    ∑ ℓ : V → ZMod 2, NM A ℓ = 3 ^ Fintype.card V := by
  have h1 : ∀ ℓ, NM A ℓ = ∑ x : V → ZMod 2, ∏ v, (if x v * ((A *ᵥ x) v + ℓ v) = 0 then (1 : ℕ) else 0) := by
    intro ℓ
    rw [NM, Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.prod_boole]; rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x : V → ZMod 2,
      ∑ ℓ : V → ZMod 2, ∏ v, (if x v * ((A *ᵥ x) v + ℓ v) = 0 then (1 : ℕ) else 0)
        = ∏ v, (if x v = 0 then (2 : ℕ) else 1) := by
    intro x
    rw [← Fintype.prod_sum (fun v b => if x v * ((A *ᵥ x) v + b) = 0 then (1 : ℕ) else 0)]
    refine Finset.prod_congr rfl fun v _ => local_count _ _
  simp_rw [h2]
  rw [← Fintype.prod_sum (fun (_ : V) (a : ZMod 2) => if a = 0 then (2 : ℕ) else 1)]
  have : (∑ a : ZMod 2, if a = 0 then (2 : ℕ) else 1) = 3 := by decide
  simp [this]

/-- `cor:max` (ii). -/
theorem sum_N_eq_three_pow (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ ℓ : V → ZMod 2, N G ℓ = 3 ^ Fintype.card V :=
  sum_NM_eq_three_pow _

/-! ## `prop:translate` -/

/-- Pattern `π_S(v) = (x_v, (Ax)_v)`. -/
def pat (A : Matrix V V (ZMod 2)) (x : V → ZMod 2) (v : V) : ZMod 2 × ZMod 2 := (x v, (A *ᵥ x) v)

/-- `c_σ`: number of `x` whose pattern avoids `σ` everywhere. -/
def cM (A : Matrix V V (ZMod 2)) (σ : V → ZMod 2 × ZMod 2) : ℕ :=
  Fintype.card {x : V → ZMod 2 // ∀ v, pat A x v ≠ σ v}

/-- Indicator of `W = {v | σ v = Z}`, `Z = (0,1)`. -/
def wZ (σ : V → ZMod 2 × ZMod 2) : V → ZMod 2 := fun v => if σ v = (0, 1) then 1 else 0

/-- The prescription of `prop:translate`: `ℓ_v = ν_W(v) + [σ_v = X]`, `X = (1,0)`. -/
def presc (A : Matrix V V (ZMod 2)) (σ : V → ZMod 2 × ZMod 2) : V → ZMod 2 :=
  fun v => (A *ᵥ wZ σ) v + if σ v = (1, 0) then 1 else 0

lemma translate_local (a b n : ZMod 2) (s : ZMod 2 × ZMod 2) (hs : s ≠ (0, 0)) :
    ((a, b) ≠ s) ↔
      (a + if s = (0, 1) then 1 else 0) * ((b + n) + (n + if s = (1, 0) then 1 else 0)) = 0 := by
  obtain ⟨s1, s2⟩ := s
  revert hs
  fin_cases a <;> fin_cases b <;> fin_cases n <;> fin_cases s1 <;> fin_cases s2 <;> decide

/-- `prop:translate`, pointwise form: `x` avoids `σ` iff `x + 1_W` is `ℓ`-admissible. -/
theorem translate_iff (A : Matrix V V (ZMod 2)) (σ : V → ZMod 2 × ZMod 2) (hσ : ∀ v, σ v ≠ (0, 0))
    (x : V → ZMod 2) :
    (∀ v, pat A x v ≠ σ v) ↔ Adm A (presc A σ) (x + wZ σ) := by
  unfold Adm
  refine forall_congr' fun v => ?_
  rw [mulVec_add]
  simp only [pat, presc, wZ, Pi.add_apply]
  exact translate_local _ _ _ _ (hσ v)

/-- `prop:translate`: `c_σ(G) = N_ℓ(G)`. -/
theorem c_eq_N (A : Matrix V V (ZMod 2)) (σ : V → ZMod 2 × ZMod 2) (hσ : ∀ v, σ v ≠ (0, 0)) :
    cM A σ = NM A (presc A σ) :=
  Fintype.card_congr ((Equiv.addRight (wZ σ)).subtypeEquiv fun x => translate_iff A σ hσ x)

/-! ## Local complementation, `cor:lcspec` -/

/-- Local complement `G*i`: `u ~ v` iff `u ≠ v` and exactly one of `u ~_G v`, `u,v ∈ N(i)` holds. -/
def lc (G : SimpleGraph V) (i : V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((G.Adj u v ∧ ¬(G.Adj i u ∧ G.Adj i v)) ∨ (¬G.Adj u v ∧ (G.Adj i u ∧ G.Adj i v)))
  symm := ⟨fun u v h => ⟨h.1.symm, by
    rcases h with ⟨_, h⟩
    rw [G.adj_comm v u, and_comm (a := G.Adj i v)]; exact h⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : DecidableRel (lc G i).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((G.Adj u v ∧ ¬(G.Adj i u ∧ G.Adj i v)) ∨ (¬G.Adj u v ∧ (G.Adj i u ∧ G.Adj i v)))))

/-- Adjacency matrix of `G*i`: `A' = A + a aᵀ + diag(a)` with `a = 1_{N(i)}`. -/
theorem adjMatrix_localComplement (G : SimpleGraph V) [DecidableRel G.Adj] (i u v : V) :
    (lc G i).adjMatrix (ZMod 2) u v =
      G.adjMatrix (ZMod 2) u v + G.adjMatrix (ZMod 2) i u * G.adjMatrix (ZMod 2) i v
        + if u = v then G.adjMatrix (ZMod 2) i u else 0 := by
  simp only [SimpleGraph.adjMatrix_apply, lc]
  by_cases huv : u = v
  · subst huv
    by_cases h : G.Adj i u <;> simp [h] <;> decide
  · by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj i u <;> by_cases h3 : G.Adj i v <;>
      simp [huv, h1, h2, h3] <;> decide

/-- The new prescription `ℓ + ℓ_i a`. -/
def lcPresc (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (ℓ : V → ZMod 2) : V → ZMod 2 :=
  fun v => ℓ v + ℓ i * G.adjMatrix (ZMod 2) i v

theorem lcPresc_involutive (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    Function.Involutive (lcPresc G i) := by
  intro ℓ
  funext v
  have hi : G.adjMatrix (ZMod 2) i i = 0 := by simp
  simp only [lcPresc, hi, mul_zero, add_zero, add_assoc]
  rw [← two_mul, (by decide : (2 : ZMod 2) = 0), zero_mul, add_zero]

/-- The involution `Φ x = x + (aᵀx + ℓ_i + 1) e_i`. -/
def lcMap (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (ℓ : V → ZMod 2) (x : V → ZMod 2) :
    V → ZMod 2 :=
  x + Pi.single i ((G.adjMatrix (ZMod 2) *ᵥ x) i + ℓ i + 1)

lemma mulVec_single_apply (A : Matrix V V (ZMod 2)) (i v : V) (t : ZMod 2) :
    (A *ᵥ Pi.single i t) v = A v i * t := by
  simp [mulVec, dotProduct, Pi.single_apply]

theorem lcMap_involutive (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (ℓ : V → ZMod 2) :
    Function.Involutive (lcMap G i ℓ) := by
  intro x
  have hii : G.adjMatrix (ZMod 2) i i = 0 := by simp
  have hs : (G.adjMatrix (ZMod 2) *ᵥ lcMap G i ℓ x) i = (G.adjMatrix (ZMod 2) *ᵥ x) i := by
    rw [lcMap, mulVec_add, Pi.add_apply, mulVec_single_apply, hii, zero_mul, add_zero]
  unfold lcMap at hs ⊢
  rw [hs, add_assoc, ← Pi.single_add, ← two_mul, (by decide : (2 : ZMod 2) = 0), zero_mul,
    Pi.single_zero, add_zero]

lemma lc_local_i (x s l : ZMod 2) :
    x * (s + l) = 0 ↔ (x + (s + l + 1)) * (s + l) = 0 := by
  fin_cases x <;> fin_cases s <;> fin_cases l <;> decide

lemma lc_local_v (x b a s l li : ZMod 2) (ha : a = 0 ∨ a = 1) :
    x * ((b + a * s + a * x) + l) = 0 ↔ x * ((b + a * (s + li + 1)) + (l + li * a)) = 0 := by
  fin_cases x <;> fin_cases b <;> fin_cases s <;> fin_cases l <;> fin_cases li <;>
    rcases ha with rfl | rfl <;> decide

/-- `cor:lcspec`, pointwise form: `x` is `ℓ`-admissible in `G*i` iff `Φ x` is `(ℓ + ℓ_i a)`-admissible in `G`. -/
theorem lc_adm_iff (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (ℓ x : V → ZMod 2) :
    Adm ((lc G i).adjMatrix (ZMod 2)) ℓ x ↔ Adm (G.adjMatrix (ZMod 2)) (lcPresc G i ℓ) (lcMap G i ℓ x) := by
  set A := G.adjMatrix (ZMod 2) with hA
  have hii : A i i = 0 := by simp [hA]
  have hsym : ∀ u v, A u v = A v u := fun u v => by simp [hA, SimpleGraph.adjMatrix_apply, G.adj_comm]
  have h01 : ∀ v, A i v = 0 ∨ A i v = 1 := fun v => by
    simp only [hA, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  -- `A' x` in terms of `A x`
  have hA' : ∀ v, ((lc G i).adjMatrix (ZMod 2) *ᵥ x) v
      = (A *ᵥ x) v + A i v * (A *ᵥ x) i + A i v * x v := by
    intro v
    simp only [mulVec, dotProduct, adjMatrix_localComplement, ← hA, add_mul, Finset.sum_add_distrib]
    congr 1
    · simp_rw [mul_assoc]; rw [← Finset.mul_sum]
    · simp [Finset.sum_ite_eq, ite_mul]
  have hAy : ∀ v, (A *ᵥ lcMap G i ℓ x) v = (A *ᵥ x) v + A i v * ((A *ᵥ x) i + ℓ i + 1) := by
    intro v
    rw [lcMap, ← hA, mulVec_add, Pi.add_apply, mulVec_single_apply, hsym v i]
  unfold Adm
  refine forall_congr' fun v => ?_
  rw [hA', hAy]
  simp only [lcMap, lcPresc, ← hA, Pi.add_apply, Pi.single_apply]
  by_cases hv : v = i
  · subst hv
    simp only [hii, zero_mul, add_zero, mul_zero, ite_true]
    exact lc_local_i _ _ _
  · simp only [hv, ite_false, add_zero]
    exact lc_local_v _ _ _ _ _ _ (h01 v)

/-- `cor:lcspec`: `N_ℓ(G*i) = N_{ℓ + ℓ_i a}(G)`. -/
theorem N_localComplement (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (ℓ : V → ZMod 2) :
    N (lc G i) ℓ = N G (lcPresc G i ℓ) :=
  Fintype.card_congr (((lcMap_involutive G i ℓ).toPerm _).subtypeEquiv fun x => lc_adm_iff G i ℓ x)

/-- `cor:lcspec`: the multiset `{N_ℓ(G) : ℓ ∈ F_2^V}` is invariant under local complementation. -/
theorem multiset_N_localComplement (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    (Finset.univ : Finset (V → ZMod 2)).val.map (N (lc G i)) = Finset.univ.val.map (N G) := by
  have : N (lc G i) = N G ∘ ((lcPresc_involutive G i).toPerm _) := by
    funext ℓ; exact N_localComplement G i ℓ
  rw [this, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-! ## Coronas, `lem:coronacount` with `ℓ ≡ 1` (the "if" direction of `thm:corona`) -/

section Corona

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The corona `H ∘ K_1` on `W ⊕ W`: `inl` is the core (a copy of `H`), `inr u` is a pendant vertex
attached to `inl u`. -/
def corona (H : SimpleGraph W) : SimpleGraph (W ⊕ W) where
  Adj a b := match a, b with
    | .inl u, .inl u' => H.Adj u u'
    | .inl u, .inr u' => u = u'
    | .inr u, .inl u' => u = u'
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact H.adj_symm h
    · exact (show u = v from h).symm
    · exact (show u = v from h).symm
    · exact h⟩
  loopless := ⟨by
    rintro (u | u) h
    · exact H.loopless.irrefl u h
    · exact h⟩

instance (H : SimpleGraph W) [DecidableRel H.Adj] : DecidableRel (corona H).Adj :=
  fun a b => match a, b with
    | .inl u, .inl u' => inferInstanceAs (Decidable (H.Adj u u'))
    | .inl u, .inr u' => inferInstanceAs (Decidable (u = u'))
    | .inr u, .inl u' => inferInstanceAs (Decidable (u = u'))
    | .inr _, .inr _ => inferInstanceAs (Decidable False)

lemma corona_mulVec_inl (H : SimpleGraph W) [DecidableRel H.Adj] (x : W ⊕ W → ZMod 2) (u : W) :
    ((corona H).adjMatrix (ZMod 2) *ᵥ x) (.inl u)
      = (H.adjMatrix (ZMod 2) *ᵥ (x ∘ Sum.inl)) u + x (.inr u) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, SimpleGraph.adjMatrix_apply]
  congr 1
  rw [Finset.sum_eq_single u
    (fun b _ hb => by
      rw [if_neg (show ¬(corona H).Adj (.inl u) (.inr b) from fun h => hb (Eq.symm h)), zero_mul])
    (by simp),
    if_pos (show (corona H).Adj (.inl u) (.inr u) from rfl), one_mul]

lemma corona_mulVec_inr (H : SimpleGraph W) [DecidableRel H.Adj] (x : W ⊕ W → ZMod 2) (u : W) :
    ((corona H).adjMatrix (ZMod 2) *ᵥ x) (.inr u) = x (.inl u) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, SimpleGraph.adjMatrix_apply]
  rw [Finset.sum_eq_single u
    (fun b _ hb => by
      rw [if_neg (show ¬(corona H).Adj (.inr u) (.inl b) from fun h => hb (Eq.symm h)), zero_mul])
    (by simp),
    if_pos (show (corona H).Adj (.inr u) (.inl u) from rfl), one_mul]
  rw [Finset.sum_eq_zero (fun b _ => by
      rw [if_neg (show ¬(corona H).Adj (.inr u) (.inr b) from id), zero_mul]), add_zero]

lemma corona_local (p h q : ZMod 2) :
    (p * ((h + q) + 1) = 0 ∧ q * (p + 1) = 0) ↔ q = p * (h + 1) := by
  revert p h q; decide

/-- For `ℓ ≡ 1`: `x` is admissible in the corona iff its pendant part is determined by its core part,
`x(inr u) = x(inl u) · ((A_H x|_core)_u + 1)` (`lem:coronacount`, case `ℓ ≡ 1`). -/
theorem corona_adm_iff (H : SimpleGraph W) [DecidableRel H.Adj] (x : W ⊕ W → ZMod 2) :
    Adm ((corona H).adjMatrix (ZMod 2)) 1 x ↔
      ∀ u, x (.inr u) = x (.inl u) * ((H.adjMatrix (ZMod 2) *ᵥ (x ∘ Sum.inl)) u + 1) := by
  unfold Adm
  rw [Sum.forall]
  simp only [corona_mulVec_inl, corona_mulVec_inr, Pi.one_apply]
  rw [← forall_and]
  refine forall_congr' fun u => ?_
  exact corona_local _ _ _

/-- "If" direction of `thm:corona`: `N_1(H ∘ K_1) = 2^{|V(H)|} = F(2|V(H)|)`. -/
theorem N_corona (H : SimpleGraph W) [DecidableRel H.Adj] :
    N (corona H) 1 = 2 ^ Fintype.card W := by
  have e : {x // Adm ((corona H).adjMatrix (ZMod 2)) 1 x} ≃ (W → ZMod 2) :=
    { toFun := fun x => x.1 ∘ Sum.inl
      invFun := fun p => ⟨Sum.elim p (fun u => p u * ((H.adjMatrix (ZMod 2) *ᵥ p) u + 1)), by
        rw [corona_adm_iff]; intro u; rfl⟩
      left_inv := by
        rintro ⟨x, hx⟩
        rw [corona_adm_iff] at hx
        apply Subtype.ext
        funext a
        rcases a with u | u
        · rfl
        · exact (hx u).symm
      right_inv := fun p => rfl }
  rw [N, NM, Fintype.card_congr e, Fintype.card_fun, ZMod.card]

end Corona

/-! ## `lem:rankone`, rank-free form -/

section RankOne

variable {U : Type*}

/-- `lem:rankone` (rank-free form): a connected graph on at least 3 vertices in which, for all `u ≠ v`,
`N(u)∖{v}` and `N(v)∖{u}` are equal as soon as both are nonempty, is complete or a star. -/
theorem rankone (G : SimpleGraph U) (hconn : G.Connected) (h3 : ∃ a b c : U, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hstar : ∀ u v, u ≠ v → (∃ w, G.Adj u w ∧ w ≠ v) → (∃ w, G.Adj v w ∧ w ≠ u) →
      ∀ w, (G.Adj u w ∧ w ≠ v ↔ G.Adj v w ∧ w ≠ u)) :
    G = ⊤ ∨ ∃ c, ∀ x y, G.Adj x y ↔ (x = c ∧ y ≠ c) ∨ (y = c ∧ x ≠ c) := by
  -- every vertex has a neighbour
  have hnb : ∀ v, ∃ w, G.Adj v w := by
    intro v
    obtain ⟨a, b, c, hab, hac, hbc⟩ := h3
    obtain ⟨w, hw⟩ : ∃ w, w ≠ v := by
      by_cases ha : a = v
      · exact ⟨b, fun h => hab (ha.trans h.symm)⟩
      · exact ⟨a, ha⟩
    obtain ⟨p⟩ := hconn.preconnected v w
    cases p with
    | nil => exact absurd rfl hw
    | cons h _ => exact ⟨_, h⟩
  by_cases hdeg1 : ∃ u c, G.Adj u c ∧ ∀ w, G.Adj u w → w = c
  · -- a vertex of degree one: star
    obtain ⟨u, c, huc, hu⟩ := hdeg1
    have hall : ∀ v, v ≠ c → ∀ w, (G.Adj v w ↔ w = c) := by
      intro v hvc w
      by_cases hvu : v = u
      · subst hvu; exact ⟨hu w, fun h => h ▸ huc⟩
      · have hnuv : ¬ G.Adj u v := fun h => hvc (hu v h)
        have key := hstar u v (Ne.symm hvu) ⟨c, huc, Ne.symm hvc⟩
          (by obtain ⟨w', hw'⟩ := hnb v; exact ⟨w', hw', fun h => hnuv (h ▸ hw'.symm)⟩) w
        constructor
        · intro h
          have hwu : w ≠ u := fun h' => hnuv (h' ▸ h.symm)
          exact hu w (key.mpr ⟨h, hwu⟩).1
        · rintro rfl
          exact (key.mp ⟨huc, Ne.symm hvc⟩).1
    right
    refine ⟨c, fun x y => ?_⟩
    by_cases hxc : x = c
    · subst hxc
      by_cases hyc : y = x
      · subst hyc; simp
      · simp only [hyc, true_and, false_and, or_false, ne_eq, not_false_eq_true]
        exact iff_true_intro (G.adj_symm ((hall y hyc x).mpr rfl))
    · rw [hall x hxc y]
      simp [hxc]
  · -- all degrees at least two: complete
    push_neg at hdeg1
    have hnb2 : ∀ u v, ∃ w, G.Adj u w ∧ w ≠ v := by
      intro u v
      by_contra hcon
      push_neg at hcon
      obtain ⟨w1, hw1⟩ := hnb u
      obtain ⟨w, hw, hwne⟩ := hdeg1 u v (hcon w1 hw1 ▸ hw1)
      exact hwne (hcon w hw)
    left
    ext x y
    simp only [SimpleGraph.top_adj]
    constructor
    · exact G.ne_of_adj
    · intro hxy
      obtain ⟨z, hxz, hzy⟩ := hnb2 x y
      have hyz : G.Adj y z ∧ z ≠ x :=
        (hstar x y hxy (hnb2 x y) (hnb2 y x) z).mp ⟨hxz, hzy⟩
      have := (hstar z x hyz.2 (hnb2 z x) (hnb2 x z) y).mp ⟨G.adj_symm hyz.1, Ne.symm hxy⟩
      exact this.1

end RankOne

end ParitySets

#print axioms ParitySets.adm_ind_iff
#print axioms ParitySets.sum_N_eq_three_pow
#print axioms ParitySets.c_eq_N
#print axioms ParitySets.adjMatrix_localComplement
#print axioms ParitySets.lcPresc_involutive
#print axioms ParitySets.N_localComplement
#print axioms ParitySets.multiset_N_localComplement
#print axioms ParitySets.corona_adm_iff
#print axioms ParitySets.N_corona
#print axioms ParitySets.rankone
