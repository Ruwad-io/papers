import ParitySets.H
import ParitySets.H_main

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ParitySets

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The adjacency function of `G` over `F_2`. -/
def adjF (G : SimpleGraph V) [DecidableRel G.Adj] : V → V → ZMod 2 :=
  fun u v => G.adjMatrix (ZMod 2) u v

lemma adjF_isGraph (G : SimpleGraph V) [DecidableRel G.Adj] : Fs.IsGraph (adjF G) where
  symm u v := by simp [adjF, SimpleGraph.adjMatrix_apply, G.adj_comm]
  diag v := by simp [adjF]

lemma mulVec_ind_eq_sdeg (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (v : V) :
    (G.adjMatrix (ZMod 2) *ᵥ ind T) v = Fs.sdeg (adjF G) T v := by
  simp only [Matrix.mulVec, dotProduct, ind, mul_ite, mul_one, mul_zero, Fs.sdeg, adjF]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma Adm_ind_iff_adm (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : V → ZMod 2) (T : Finset V) :
    Adm (G.adjMatrix (ZMod 2)) ℓ (ind T) ↔ Fs.adm (adjF G) ℓ T := by
  unfold Adm Fs.adm
  simp only [mulVec_ind_eq_sdeg]
  refine ⟨fun h v hv => ?_, fun h v => ?_⟩
  · have := h v; simp only [ind, hv, if_true, one_mul] at this
    revert this; generalize Fs.sdeg (adjF G) T v = a; generalize ℓ v = b; revert a b; decide
  · by_cases hv : v ∈ T
    · simp only [ind, hv, if_true, one_mul, h v hv]
      generalize ℓ v = b; revert b; decide
    · simp [ind, hv]

/-- The two counts agree: `N_ℓ(G)` (vector form of `H.lean`) is `NS` on `S = V`. -/
theorem N_eq_NS (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : V → ZMod 2) :
    N G ℓ = Fs.NS (adjF G) ℓ univ := by
  classical
  have e : {x // Adm (G.adjMatrix (ZMod 2)) ℓ x} ≃ {T : Finset V // Fs.adm (adjF G) ℓ T} :=
    { toFun := fun x => ⟨univ.filter (fun v => x.1 v = 1), by
        rw [← Adm_ind_iff_adm]
        have : ind (univ.filter (fun v => x.1 v = 1)) = x.1 := by
          funext v; simp only [ind, mem_filter, mem_univ, true_and]
          rcases Fs.zmod2_cases (x.1 v) with h | h <;> simp [h]
        rw [this]; exact x.2⟩
      invFun := fun T => ⟨ind T.1, (Adm_ind_iff_adm G ℓ T.1).2 T.2⟩
      left_inv := fun x => by
        apply Subtype.ext; funext v; simp only [ind, mem_filter, mem_univ, true_and]
        rcases Fs.zmod2_cases (x.1 v) with h | h <;> simp [h]
      right_inv := fun T => by
        apply Subtype.ext; ext v; simp [ind] }
  rw [N, NM, Fintype.card_congr e, Fintype.card_subtype, Fs.NS, Fs.Sol, powerset_univ]

/-- `thm:main` (lower bound): every graph on `n` vertices without isolated vertices has
`N_ℓ(G) ≥ F(n)` for every prescription `ℓ`. Faithful. -/
theorem thm_main (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ v, ∃ u, G.Adj v u)
    (ℓ : V → ZMod 2) : Fs.F (Fintype.card V) ≤ N G ℓ := by
  rw [N_eq_NS, ← card_univ]
  refine Fs.main_bound (adjF G) (adjF_isGraph G) univ (fun v _ => ?_) ℓ
  obtain ⟨u, hu⟩ := hG v
  exact ⟨u, mem_univ u, by simp [adjF, hu]⟩

/-- `cor:odd`, first sentence: at least `F(n)` vertex sets induce a subgraph with all degrees odd. -/
theorem cor_odd (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ v, ∃ u, G.Adj v u) :
    Fs.F (Fintype.card V) ≤ N G 1 :=
  thm_main G hG 1

/-- `thm:patterns` (= `thm:patterns-intro`): if `G` has no isolated vertex, then for every choice of
one forbidden non-identity pattern `σ_v ∈ {X, Y, Z}` per vertex, `c_σ(G) ≥ F(n)`. Faithful. -/
theorem thm_patterns (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ v, ∃ u, G.Adj v u)
    (σ : V → ZMod 2 × ZMod 2) (hσ : ∀ v, σ v ≠ (0, 0)) :
    Fs.F (Fintype.card V) ≤ cM (G.adjMatrix (ZMod 2)) σ := by
  rw [c_eq_N _ σ hσ]
  exact thm_main G hG _

/-- the pattern word encoding `ℓ` on `{X, Y}`: `X = (1,0)` where `ℓ_v = 1`, `Y = (1,1)` elsewhere. -/
def sigmaOf (ℓ : V → ZMod 2) : V → ZMod 2 × ZMod 2 := fun v => if ℓ v = 1 then (1, 0) else (1, 1)

lemma presc_sigmaOf (A : Matrix V V (ZMod 2)) (ℓ : V → ZMod 2) : presc A (sigmaOf ℓ) = ℓ := by
  have hw : wZ (sigmaOf ℓ) = 0 := by
    funext v; simp only [wZ, sigmaOf, Pi.zero_apply]; split_ifs with h1 h2 <;> simp_all
  funext v
  simp only [presc, hw, mulVec_zero, Pi.zero_apply, zero_add, sigmaOf]
  rcases Fs.zmod2_cases (ℓ v) with h | h <;> simp [h]

/-- `obs:lcmin` (first assertion, and the last sentence of `prop:translate`): the set of values
`{c_σ(G) : σ ∈ {X,Y,Z}^V}` equals `{N_ℓ(G) : ℓ ∈ F_2^V}`; hence the two minima coincide. -/
theorem obs_lcmin_values (G : SimpleGraph V) [DecidableRel G.Adj] :
    {k | ∃ σ : V → ZMod 2 × ZMod 2, (∀ v, σ v ≠ (0, 0)) ∧ cM (G.adjMatrix (ZMod 2)) σ = k}
      = Set.range (N G) := by
  ext k
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨_, (c_eq_N _ σ hσ).symm⟩
  · rintro ⟨ℓ, rfl⟩
    refine ⟨sigmaOf ℓ, fun v => ?_, ?_⟩
    · unfold sigmaOf; split_ifs <;> simp
    · rw [c_eq_N _ _ (fun v => by unfold sigmaOf; split_ifs <;> simp), presc_sigmaOf]; rfl

/-- `obs:lcmin` (second assertion) / `cor:lcspec`: the set of values of `ℓ ↦ N_ℓ(G)` is invariant
under local complementation (so is its minimum). -/
theorem range_N_localComplement (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    Set.range (N (lc G i)) = Set.range (N G) := by
  ext k
  constructor
  · rintro ⟨ℓ, rfl⟩; exact ⟨_, (N_localComplement G i ℓ).symm⟩
  · rintro ⟨ℓ, rfl⟩
    refine ⟨lcPresc G i ℓ, ?_⟩
    rw [N_localComplement, lcPresc_involutive G i ℓ]

/-- `thm:avoid` / `thm:alg-intro` (combinatorial content only): for `G` without isolated vertices and
a list `L` of fewer than `F(n)` vertex sets, some `ℓ`-admissible set is not in `L`. -/
theorem avoid_exists (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ v, ∃ u, G.Adj v u)
    (ℓ : V → ZMod 2) (L : Finset (Finset V)) (hL : L.card < Fs.F (Fintype.card V)) :
    ∃ T : Finset V, Fs.adm (adjF G) ℓ T ∧ T ∉ L := by
  have h := thm_main G hG ℓ
  rw [N_eq_NS] at h
  obtain ⟨T, hT, hTL⟩ := exists_mem_notMem_of_card_lt_card (lt_of_lt_of_le hL h)
  exact ⟨T, (mem_filter.1 hT).2, hTL⟩

/-- `cor:list` (combinatorial content only): `K ≤ F(n)` distinct admissible sets exist. -/
theorem list_exists (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ v, ∃ u, G.Adj v u)
    (ℓ : V → ZMod 2) (K : ℕ) (hK : K ≤ Fs.F (Fintype.card V)) :
    ∃ L : Finset (Finset V), L.card = K ∧ ∀ T ∈ L, Fs.adm (adjF G) ℓ T := by
  have h := thm_main G hG ℓ
  rw [N_eq_NS] at h
  obtain ⟨L, hL, hc⟩ := exists_subset_card_eq (hK.trans h)
  exact ⟨L, hc, fun T hT => (mem_filter.1 (hL hT)).2⟩

/-- `thm:main` (b), even `n`: the all-ones prescription on a perfect matching on `2m` vertices
(the corona of the empty graph) attains `F(2m) = 2^m`. -/
theorem tight_matching {W : Type*} [Fintype W] [DecidableEq W] :
    N (corona (⊥ : SimpleGraph W)) 1 = Fs.F (Fintype.card (W ⊕ W)) := by
  rw [N_corona, Fintype.card_sum, Fs.F, if_pos (by omega)]
  congr 1; omega

/-- the map `S ↦ S Δ {i}` if `|N(i) ∩ S|` is odd, `S` otherwise (`lem:lc`), on indicator vectors. -/
def lcS (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (x : V → ZMod 2) : V → ZMod 2 :=
  x + Pi.single i ((G.adjMatrix (ZMod 2) *ᵥ x) i)

/-- the letter maps `φ_v` of `lem:lc`: `φ_i` fixes `I, X` and swaps `Y, Z`; for `v ∈ N(i)`, `φ_v`
fixes `I, Z` and swaps `X, Y`; otherwise `φ_v` is the identity. -/
def phi (G : SimpleGraph V) [DecidableRel G.Adj] (i v : V) (pq : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  if v = i then (pq.1 + pq.2, pq.2) else if G.Adj i v then (pq.1, pq.2 + pq.1) else pq

/-- `lem:lc`: `S ↦ S'` is an involution, and `π^{G*i}_{S'}(v) = φ_v(π^G_S(v))` for all `v`.
Faithful. -/
theorem lem_lc (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    Function.Involutive (lcS G i) ∧
      ∀ x v, pat ((lc G i).adjMatrix (ZMod 2)) (lcS G i x) v
        = phi G i v (pat (G.adjMatrix (ZMod 2)) x v) := by
  set A := G.adjMatrix (ZMod 2) with hA
  have hii : A i i = 0 := by simp [hA]
  have hsym : ∀ u v, A u v = A v u := fun u v => by simp [hA, SimpleGraph.adjMatrix_apply, G.adj_comm]
  have hAx' : ∀ x, (A *ᵥ lcS G i x) i = (A *ᵥ x) i := by
    intro x; rw [lcS, mulVec_add, Pi.add_apply, mulVec_single_apply, hii, zero_mul, add_zero]
  refine ⟨fun x => ?_, fun x v => ?_⟩
  · unfold lcS at hAx' ⊢
    rw [hAx', add_assoc, ← Pi.single_add, ← two_mul, (by decide : (2 : ZMod 2) = 0), zero_mul,
      Pi.single_zero, add_zero]
  · -- `A'y = Ay + a (aᵀy) + diag(a) y`
    have hA' : ∀ y : V → ZMod 2, ∀ v, ((lc G i).adjMatrix (ZMod 2) *ᵥ y) v
        = (A *ᵥ y) v + A i v * (A *ᵥ y) i + A i v * y v := by
      intro y v
      simp only [mulVec, dotProduct, adjMatrix_localComplement, ← hA, add_mul, Finset.sum_add_distrib]
      congr 1
      · simp_rw [mul_assoc]; rw [← Finset.mul_sum]
      · simp [Finset.sum_ite_eq, ite_mul]
    have hy : ∀ v, (A *ᵥ lcS G i x) v = (A *ᵥ x) v + A v i * (A *ᵥ x) i := by
      intro v; rw [lcS, mulVec_add, Pi.add_apply, mulVec_single_apply]
    simp only [pat, phi]
    rw [hA', hy, hAx']
    have h01 : A i v = 0 ∨ A i v = 1 := by
      simp only [hA, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
    rw [hsym v i]
    by_cases hv : v = i
    · subst hv
      simp only [lcS, Pi.add_apply, Pi.single_eq_same, hii, zero_mul, add_zero, if_true]
      rfl
    · simp only [hv, if_false, lcS, Pi.add_apply, Pi.single_eq_of_ne hv, add_zero]
      by_cases hadj : G.Adj i v
      · have : A i v = 1 := by simp [hA, hadj]
        simp only [hadj, if_true, this, one_mul]
        ext
        · rfl
        · simp only; ring_nf; rw [show (2 : ZMod 2) = 0 by decide]; ring
      · have : A i v = 0 := by simp [hA, hadj]
        simp [hadj, this]

end ParitySets

#print axioms ParitySets.Fs.three_branches
#print axioms ParitySets.Fs.main_bound
#print axioms ParitySets.thm_main
#print axioms ParitySets.cor_odd
#print axioms ParitySets.thm_patterns
#print axioms ParitySets.obs_lcmin_values
#print axioms ParitySets.range_N_localComplement
#print axioms ParitySets.avoid_exists
#print axioms ParitySets.list_exists
#print axioms ParitySets.tight_matching
#print axioms ParitySets.lem_lc
