import MonotoneRealSat.J_gates
import MonotoneRealSat.J_subspace

/-!
# Article J — évaluation de tous les symboles par la transformée additive (§4, « remainder tree »)

`K` corps de caractéristique 2 muni d'une base `bs` sur `𝔽₂` (indices `Fin d`) ; un élément de `K`
est codé par ses `d` coordonnées (`enc`, `dec`). Résultat principal `eval_all` : l'application
« bits des coefficients de `P` (degré `< h ≤ 2^d = |K|`) ↦ bits de `P(a)` pour tout `a ∈ K` » est
calculée par un système de portes XOR (et portes nulles) d'au plus `2^d·d + 2^d·d²·d(2d+1)` portes
(l'article : `qd⁴`, avec la même arithmétique de multiplications par constantes en `d²` XOR).

Arbre des restes : au niveau `j` les nœuds sont les classes `c + V_j`, `V_j = ⟨u_1,…,u_j⟩`, indexées
par les `d - j` bits de poids fort ; le polynôme d'un nœud est le reste de `P` modulo
`∏_{a ∈ c+V_j}(T - a) = L_j(T) + L_j(c)` (`lem:subspace`), obtenu à partir de celui du parent par
`2^j` pas de division par un polynôme unitaire de degré `2^j` ayant au plus `j+1` coefficients
inférieurs non nuls.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.deprecated false

namespace MonotoneRealSat

open Finset Polynomial

noncomputable section

section enc

variable {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] {d : ℕ}
  (bs : Module.Basis (Fin d) (ZMod 2) K)

/-- Bits of an element of `K`. -/
def enc (y : K) (k : Fin d) : Bool := zb (bs.repr y k)

/-- The element of `K` with the given bits. -/
def dec (x : Fin d → Bool) : K := ∑ k, toZ (x k) • bs k

lemma repr_dec (x : Fin d → Bool) : bs.repr (dec bs x) = fun k => toZ (x k) := by
  unfold dec; exact bs.repr_sum_self _

@[simp] lemma enc_dec (x : Fin d → Bool) : enc bs (dec bs x) = x := by
  funext k; simp [enc, repr_dec]

@[simp] lemma dec_enc (y : K) : dec bs (enc bs y) = y := by
  unfold dec enc; simp only [toZ_zb]; exact bs.sum_repr y

/-- Bits of a vector. -/
def encV {A : Type} (v : A → K) : A × Fin d → Bool := fun p => enc bs (v p.1) p.2

/-- The vector with the given bits. -/
def decV {A : Type} (x : A × Fin d → Bool) : A → K := fun a => dec bs (fun k => x (a, k))

@[simp] lemma decV_encV {A : Type} (v : A → K) : decV bs (encV bs v) = v := by
  funext a; simp [decV, encV]

@[simp] lemma encV_decV {A : Type} (x : A × Fin d → Bool) : encV bs (decV bs x) = x := by
  funext p; simp [decV, encV]

/-- A map of `K`-vectors computed, on the bits, with at most `S` gates. -/
def KComp {A B : Type} (Φ : (A → K) → (B → K)) (S : ℕ) : Prop :=
  Comp (fun x => encV bs (Φ (decV bs x))) S

lemma kcomp_congr {A B : Type} {Φ Ψ : (A → K) → (B → K)} {S S' : ℕ} (h : KComp bs Φ S)
    (hΦ : ∀ v b, Φ v b = Ψ v b) (hS : S ≤ S') : KComp bs Ψ S' := by
  refine comp_congr h ?_ hS
  intro x k
  have : Φ (decV bs x) = Ψ (decV bs x) := funext (hΦ _)
  rw [this]

lemma kcomp_comp {A B C' : Type} [Fintype A] [Fintype B] {Φ : (A → K) → (B → K)}
    {Ψ : (B → K) → (C' → K)} {S₁ S₂ : ℕ} (h₁ : KComp bs Φ S₁) (h₂ : KComp bs Ψ S₂) :
    KComp bs (fun v => Ψ (Φ v)) (S₁ + S₂) := by
  refine comp_congr (comp_comp h₁ h₂) ?_ le_rfl
  intro x k; simp

lemma kcomp_reindex {A B B' : Type} {Φ : (A → K) → (B → K)} {S : ℕ} (h : KComp bs Φ S)
    (e : B' → B) : KComp bs (fun v b' => Φ v (e b')) S := by
  refine comp_congr (comp_reindex h (fun p : B' × Fin d => (e p.1, p.2))) ?_ le_rfl
  intro x k; rfl

/-- Elementary outputs: a copy of an input coordinate, zero, or `v a + γ v a'`. -/
inductive Kd (A K : Type) | copy (a : A) | zero | lin (a a' : A) (γ : K)

/-- Value of an elementary output. -/
def Kd.apply {A : Type} (v : A → K) : Kd A K → K
  | .copy a => v a
  | .zero => 0
  | .lin a a' γ => v a + γ * v a'

/-- Cost of an elementary output: `0`, `d`, `d(2d+1)`. -/
def Kd.cost {A : Type} (d : ℕ) : Kd A K → ℕ
  | .copy _ => 0
  | .zero => d
  | .lin _ _ _ => d * (2 * d + 1)

lemma comp_lin2 (γ : K) :
    Comp (fun (y : Bool × Fin d → Bool) (k : Fin d) =>
      enc bs (dec bs (fun j => y (true, j)) + γ * dec bs (fun j => y (false, j))) k)
      (d * (2 * d + 1)) := by
  have := comp_linear (ι := Bool × Fin d) (κ := Fin d) (fun (y : Bool × Fin d → Bool) (k : Fin d) =>
      enc bs (dec bs (fun j => y (true, j)) + γ * dec bs (fun j => y (false, j))) k)
    (fun k p => if p.1 then bs.repr (bs p.2) k else bs.repr (γ * bs p.2) k) ?_
  · refine comp_congr this (fun _ _ => rfl) ?_
    simp [Fintype.card_prod]
  · intro y k
    simp only [enc, toZ_zb, dec, map_add, Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    congr 1 <;> rw [sum_apply] <;> apply sum_congr rfl <;> intro j _ <;> simp only [Finsupp.smul_apply, smul_eq_mul] <;> ring

/-- A map whose outputs are elementary costs the sum of their costs. -/
theorem kcomp_kinds {A B : Type} [Fintype A] [Fintype B] (κd : B → Kd A K) :
    KComp bs (fun v b => (κd b).apply v) (∑ b, (κd b).cost d) := by
  have key : ∀ b, Comp (fun x (k : Fin d) => enc bs ((κd b).apply (decV bs x)) k)
      ((κd b).cost d) := by
    intro b
    cases hb : κd b with
    | copy a =>
      refine comp_congr (comp_proj (fun k : Fin d => (a, k))) ?_ (le_refl _)
      intro x k; simp [Kd.apply, decV]
    | zero =>
      have := comp_pi (κ := fun _ : Fin d => Unit) (fun _ (x : A × Fin d → Bool) _ => false)
        (fun _ => 1) (fun _ => comp_zero)
      refine comp_congr (comp_reindex this (fun k => ⟨k, ()⟩)) ?_ (by simp [Kd.cost])
      intro x k; simp [Kd.apply, enc, zb]
    | lin a a' γ =>
      have := comp_comp (comp_proj (fun p : Bool × Fin d => (if p.1 then a else a', p.2)))
        (comp_lin2 bs γ)
      refine comp_congr this ?_ (by simp [Kd.cost])
      intro x k; simp [Kd.apply, decV]
  have := comp_pi (κ := fun _ : B => Fin d) _ _ key
  refine comp_congr (comp_reindex this (fun p : B × Fin d => ⟨p.1, p.2⟩)) ?_ le_rfl
  intro x p; rfl

end enc

section polybasic

variable {K : Type} [Field K]

/-- The polynomial `∑_k v_k T^k` of a coefficient vector. -/
def poly {E : ℕ} (v : Fin E → K) : K[X] := ∑ k : Fin E, C (v k) * X ^ (k : ℕ)

lemma coeff_poly {E : ℕ} (v : Fin E → K) (n : ℕ) :
    (poly v).coeff n = if h : n < E then v ⟨n, h⟩ else 0 := by
  unfold poly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro b _ hb; rw [if_neg]; intro hnb; apply hb; ext; simp [hnb]
    · simp
  · apply sum_eq_zero; intro b _; rw [if_neg]; intro hnb; apply h; rw [hnb]; exact b.2

/-- The monic polynomial `T^D + ∑_{i<D} g_i T^i`. -/
def gpoly (D : ℕ) (gl : ℕ → K) : K[X] := X ^ D + ∑ i ∈ range D, C (gl i) * X ^ i

lemma coeff_gpoly (D : ℕ) (gl : ℕ → K) (n : ℕ) :
    (gpoly D gl).coeff n = (if n = D then 1 else 0) + (if n < D then gl n else 0) := by
  simp only [gpoly, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
  congr 1
  rw [Finset.sum_ite_eq]; simp

/-- One step of long division by `gpoly D gl`: the top coefficient (at `T^{D+m}`) is eliminated. -/
def dstep (D m : ℕ) (gl : ℕ → K) (v : Fin (D + m + 1) → K) : Fin (D + m) → K :=
  fun k => v k.castSucc - (if m ≤ (k : ℕ) then gl ((k : ℕ) - m) else 0) * v (Fin.last _)

lemma poly_dstep (D m : ℕ) (gl : ℕ → K) (v : Fin (D + m + 1) → K) :
    poly v = poly (dstep D m gl v) + C (v (Fin.last _)) * (X ^ m * gpoly D gl) := by
  ext n
  rw [coeff_add, coeff_C_mul, coeff_X_pow_mul', coeff_poly, coeff_poly, coeff_gpoly]
  simp only [dstep]
  by_cases h1 : n < D + m
  · rw [dif_pos (by omega), dif_pos h1]
    have e : (⟨n, by omega⟩ : Fin (D + m + 1)) = Fin.castSucc ⟨n, h1⟩ := rfl
    rw [e]
    by_cases h2 : m ≤ n
    · simp only [if_pos h2, if_neg (show n - m ≠ D by omega), if_pos (show n - m < D by omega)]
      ring
    · simp only [if_neg h2]; ring
  · by_cases h3 : n = D + m
    · subst h3
      rw [dif_pos (by omega), dif_neg (by omega)]
      simp only [if_pos (show m ≤ D + m by omega), show D + m - m = D by omega, if_true,
        lt_irrefl, if_false]
      have e : (⟨D + m, by omega⟩ : Fin (D + m + 1)) = Fin.last _ := rfl
      rw [e]; ring
    · rw [dif_neg (by omega), dif_neg h1]
      split_ifs <;> first | (exfalso; omega) | ring

end polybasic

section poly

variable {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] {d : ℕ}
  (bs : Module.Basis (Fin d) (ZMod 2) K)

/-- Iterated division of `N` vectors of length `D + m` by monic polynomials `gpoly D (gl ν)` with at
most `t` nonzero lower coefficients: `m` steps, each costing `|N| t d(2d+1)` gates. -/
theorem div_iter (N : Type) [Fintype N] (D t : ℕ) (gl : N → ℕ → K)
    (ht : ∀ ν, ((range D).filter (fun i => gl ν i ≠ 0)).card ≤ t) :
    ∀ m, ∃ Φ : (N × Fin (D + m) → K) → (N × Fin D → K),
      KComp bs Φ (m * (Fintype.card N * t * (d * (2 * d + 1)))) ∧
      ∀ v ν, gpoly D (gl ν) ∣ poly (fun k => v (ν, k)) - poly (fun k => Φ v (ν, k))
  | 0 => by
    refine ⟨fun v => v, ?_, fun v ν => by simp⟩
    exact kcomp_congr bs (kcomp_kinds bs (fun b : N × Fin D => Kd.copy b)) (fun v b => rfl)
      (by simp [Kd.cost])
  | m + 1 => by
    classical
    obtain ⟨Φ, hΦ, hdiv⟩ := div_iter N D t gl ht m
    let Ψ : (N × Fin (D + m + 1) → K) → (N × Fin (D + m) → K) :=
      fun v p => dstep D m (gl p.1) (fun k => v (p.1, k)) p.2
    let κd : N × Fin (D + m) → Kd (N × Fin (D + m + 1)) K := fun p =>
      if m ≤ (p.2 : ℕ) ∧ gl p.1 ((p.2 : ℕ) - m) ≠ 0 then
        .lin (p.1, p.2.castSucc) (p.1, Fin.last _) (-(gl p.1 ((p.2 : ℕ) - m)))
      else .copy (p.1, p.2.castSucc)
    have hΨ : KComp bs Ψ (Fintype.card N * t * (d * (2 * d + 1))) := by
      refine kcomp_congr bs (kcomp_kinds bs κd) ?_ ?_
      · intro v p
        simp only [κd, Ψ, dstep]
        split_ifs with h h'
        · simp [Kd.apply]; ring
        · exact absurd h.1 h'
        · simp only [Kd.apply]
          have : gl p.1 (↑p.2 - m) = 0 := by tauto
          rw [this]; ring
        · simp [Kd.apply]
      · have hc : ∀ p, (κd p).cost d =
            if m ≤ (p.2 : ℕ) ∧ gl p.1 ((p.2 : ℕ) - m) ≠ 0 then d * (2 * d + 1) else 0 := by
          intro p; simp only [κd]; split_ifs <;> rfl
        simp only [hc]
        rw [Fintype.sum_prod_type]
        rw [show Fintype.card N * t * (d * (2 * d + 1)) = ∑ _ν : N, t * (d * (2 * d + 1)) by
          simp [mul_assoc]]
        apply sum_le_sum; intro ν _
        rw [← sum_filter, sum_const, smul_eq_mul]
        apply Nat.mul_le_mul_right
        refine le_trans ?_ (ht ν)
        apply card_le_card_of_injOn (fun k : Fin (D + m) => (k : ℕ) - m)
        · intro k hk
          simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hk
          simp only [coe_filter, mem_range, Set.mem_setOf_eq]
          exact ⟨by have := k.2; omega, hk.2⟩
        · intro a ha b hb hab
          simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at ha hb
          exact Fin.ext (by simp only at hab; omega)
    refine ⟨fun v => Φ (Ψ v), ?_, ?_⟩
    · refine kcomp_congr bs (kcomp_comp bs hΨ hΦ) (fun _ _ => rfl) ?_
      exact le_of_eq (by ring)
    · intro v ν
      have h1 : poly (fun k => v (ν, k)) = poly (fun k => Ψ v (ν, k)) +
          C (v (ν, Fin.last _)) * (X ^ m * gpoly D (gl ν)) := poly_dstep D m (gl ν) (fun k => v (ν, k))
      have h2 := hdiv (Ψ v) ν
      have e : poly (fun k => v (ν, k)) - poly (fun k => Φ (Ψ v) (ν, k)) =
          C (v (ν, Fin.last _)) * (X ^ m * gpoly D (gl ν)) +
            (poly (fun k => Ψ v (ν, k)) - poly (fun k => Φ (Ψ v) (ν, k))) := by
        rw [h1]; ring
      rw [e]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) h2

end poly

section tree

variable {K : Type} [Field K] [DecidableEq K] [CharP K 2] [Algebra (ZMod 2) K] {d : ℕ}
  (bs : Module.Basis (Fin d) (ZMod 2) K)

/-- `u_k = b_{k-1}` (`1 ≤ k ≤ d`): the basis used for the subspaces `V_j = ⟨u_1, …, u_j⟩`. -/
def ub (k : ℕ) : K := if h : 0 < k ∧ k ≤ d then bs ⟨k - 1, by omega⟩ else 0

lemma ub_succ (j : ℕ) (hj : j < d) : ub bs (j + 1) = bs ⟨j, hj⟩ := by
  rw [ub, dif_pos (by omega)]; rfl

/-- Nodes of level `j` of the remainder tree: the `d - j` high bits of a coset `c + V_j`. -/
abbrev Node (d j : ℕ) := Fin (d - j) → Bool

/-- The representative `c = ∑_{k ≥ j} t_{k-j} b_k` of the coset of the node `t`. -/
def rep (j : ℕ) (t : Node d j) : K :=
  ∑ k : Fin d, (if h : j ≤ (k : ℕ) then toZ (t ⟨k - j, by omega⟩) else 0) • bs k

/-- The parent of a node. -/
def parent (j : ℕ) (t : Node d j) : Node d (j + 1) := fun i => t ⟨i + 1, by omega⟩

lemma rep_parent (j : ℕ) (hj : j < d) (t : Node d j) :
    rep bs j t = rep bs (j + 1) (parent j t) + toZ (t ⟨0, by omega⟩) • ub bs (j + 1) := by
  rw [ub_succ bs j hj, rep, rep]
  have : ∀ k : Fin d, (if h : j ≤ (k : ℕ) then toZ (t ⟨k - j, by omega⟩) else 0) =
      (if h : j + 1 ≤ (k : ℕ) then toZ (parent j t ⟨k - (j + 1), by omega⟩) else 0) +
        (if k = ⟨j, hj⟩ then toZ (t ⟨0, by omega⟩) else 0) := by
    intro k
    by_cases h1 : (k : ℕ) < j
    · rw [dif_neg (by omega), dif_neg (by omega), if_neg (by intro e; rw [e] at h1; simp at h1)]
      simp
    · by_cases h2 : (k : ℕ) = j
      · have : k = ⟨j, hj⟩ := Fin.ext h2
        subst this
        rw [dif_pos le_rfl, dif_neg (by simp), if_pos rfl]; simp
      · rw [dif_pos (by omega), dif_pos (by omega), if_neg (by intro e; apply h2; rw [e])]
        simp only [parent, add_zero]
        congr 3; omega
  simp_rw [this, add_smul, sum_add_distrib, ite_smul, zero_smul, sum_ite_eq' univ]
  simp

/-- `∏_{a ∈ c + V_j} (T - a)` for the coset of the node `t`. -/
def modulus (j : ℕ) (t : Node d j) : K[X] :=
  ∏ a ∈ (Vs (ub bs) j).image (· + rep bs j t), (X - C a)

lemma Vs_repr : ∀ j ≤ d, ∀ a ∈ Vs (ub bs) j, ∀ k : Fin d, j ≤ (k : ℕ) → bs.repr a k = 0 := by
  intro j
  induction j with
  | zero => intro _ a ha k _; simp [Vs] at ha; simp [ha]
  | succ j ih =>
    intro hj a ha k hk
    simp only [Vs, mem_union, mem_image] at ha
    rcases ha with ha | ⟨b, hb, rfl⟩
    · exact ih (by omega) a ha k (by omega)
    · rw [map_add, Finsupp.add_apply, ih (by omega) b hb k (by omega), ub_succ bs j (by omega),
        bs.repr_self, Finsupp.single_apply, if_neg]
      · simp
      · intro e; have := congrArg Fin.val e; simp at this; omega

lemma hind_ub : ∀ j < d, ub bs (j + 1) ∉ Vs (ub bs) j := by
  intro j hj hmem
  have := Vs_repr bs j hj.le _ hmem ⟨j, hj⟩ le_rfl
  rw [ub_succ bs j hj, bs.repr_self, Finsupp.single_apply, if_pos rfl] at this
  exact one_ne_zero this

lemma modulus_eq (j : ℕ) (hj : j ≤ d) (t : Node d j) :
    modulus bs j t = Lsub (ub bs) j + C ((Lsub (ub bs) j).eval (rep bs j t)) :=
  (subspace (ub bs) d (hind_ub bs)).2.2.2 j hj _

/-- The modulus of a node is monic of degree `2^j`, with at most `j + 1` nonzero lower
coefficients (`lem:subspace`: `L_j(T) + L_j(c) = ∑_{i ≤ j} c_{j,i} T^{2^i} + L_j(c)`). -/
lemma modulus_sparse (j : ℕ) (hj : j ≤ d) (t : Node d j) :
    modulus bs j t = gpoly (2 ^ j) (fun i => (modulus bs j t).coeff i) ∧
      ((range (2 ^ j)).filter (fun i => (modulus bs j t).coeff i ≠ 0)).card ≤ j + 1 := by
  obtain ⟨c, hc, hL⟩ := (subspace (ub bs) d (hind_ub bs)).2.2.1 j hj
  set κ := (Lsub (ub bs) j).eval (rep bs j t)
  have hM : modulus bs j t = ∑ i ∈ range (j + 1), C (c i) * X ^ (2 ^ i) + C κ := by
    rw [modulus_eq bs j hj]; exact congrArg (· + C κ) hL
  have hco : ∀ n, (modulus bs j t).coeff n =
      ∑ i ∈ range (j + 1), (if n = 2 ^ i then c i else 0) + (if n = 0 then κ else 0) := by
    intro n; rw [hM, coeff_add, finsetSum_coeff, coeff_C]
    simp only [coeff_C_mul_X_pow]
  have hinj : ∀ a b : ℕ, 2 ^ a = 2 ^ b → a = b := fun a b h =>
    Nat.pow_right_injective (le_refl 2) h
  have hnz : ∀ n, (modulus bs j t).coeff n ≠ 0 → n = 0 ∨ ∃ i ∈ range (j + 1), n = 2 ^ i := by
    intro n hn
    rw [hco] at hn
    by_cases h0 : n = 0
    · exact Or.inl h0
    · rw [if_neg h0, add_zero] at hn
      obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hn
      refine Or.inr ⟨i, hi, ?_⟩
      by_contra hni; exact hne (if_neg hni)
  have htop : (modulus bs j t).coeff (2 ^ j) = 1 := by
    rw [hco, sum_eq_single j, if_pos rfl, hc, if_neg (pow_ne_zero _ two_ne_zero), add_zero]
    · intro b _ hb; rw [if_neg]; intro e; exact hb (hinj _ _ e).symm
    · intro h; simp at h
  have habove : ∀ n, 2 ^ j < n → (modulus bs j t).coeff n = 0 := by
    intro n hn
    by_contra hne
    rcases hnz n hne with h0 | ⟨i, hi, rfl⟩
    · subst h0; exact absurd hn (by simp)
    · have : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by simp at hi; omega)
      omega
  constructor
  · ext n
    rw [coeff_gpoly]
    rcases lt_trichotomy n (2 ^ j) with h | h | h
    · rw [if_neg (by omega), if_pos h, zero_add]
    · subst h; rw [if_pos rfl, if_neg (lt_irrefl _), add_zero, htop]
    · rw [if_neg (by omega), if_neg (by omega), add_zero, habove n h]
  · calc ((range (2 ^ j)).filter (fun i => (modulus bs j t).coeff i ≠ 0)).card
        ≤ (insert 0 ((range j).image (fun i => 2 ^ i))).card := by
          apply card_le_card
          intro n hn
          simp only [mem_filter, mem_range] at hn
          rcases hnz n hn.2 with h0 | ⟨i, hi, rfl⟩
          · simp [h0]
          · have : i ≠ j := by rintro rfl; omega
            simp only [mem_insert, mem_image, mem_range]
            right; exact ⟨i, by simp at hi; omega, rfl⟩
      _ ≤ (range j).card + 1 := (card_insert_le _ _).trans (by
          have := card_image_le (s := range j) (f := fun i => 2 ^ i); omega)
      _ = j + 1 := by simp

lemma modulus_dvd (j : ℕ) (hj : j < d) (t : Node d j) :
    modulus bs j t ∣ modulus bs (j + 1) (parent j t) := by
  apply prod_dvd_prod_of_subset
  intro a ha
  simp only [mem_image] at ha ⊢
  obtain ⟨v, hv, rfl⟩ := ha
  rw [rep_parent bs j hj t]
  refine ⟨v + toZ (t ⟨0, by omega⟩) • ub bs (j + 1), ?_, by ring⟩
  simp only [Vs, mem_union, mem_image]
  cases t ⟨0, by omega⟩
  · left; simpa [toZ] using hv
  · right; exact ⟨v, hv, by simp [toZ]⟩

lemma modulus_zero (t : Node d 0) : modulus bs 0 t = X - C (rep bs 0 t) := by
  simp [modulus, Vs]

/-- The leaf of `a ∈ K`. -/
def leafOf (a : K) : Node d 0 := fun i => enc bs a ⟨i, by omega⟩

lemma rep_leafOf (a : K) : rep bs 0 (leafOf bs a) = a := by
  rw [rep]
  conv_rhs => rw [← dec_enc bs a]
  unfold dec
  apply sum_congr rfl; intro k _
  rw [dif_pos (Nat.zero_le _)]
  rfl

/-- Cost of one level of the tree. -/
def lvlCost (d i : ℕ) : ℕ := 2 ^ d * ((i + 1) * (d * (2 * d + 1)))

theorem tree_claim (h : ℕ) (hh : h ≤ 2 ^ d) : ∀ j (hj : j ≤ d),
    ∃ Φ : (Fin h → K) → (Node d j × Fin (2 ^ j) → K),
      KComp bs Φ (2 ^ d * d + ∑ i ∈ Ico j d, lvlCost d i) ∧
      ∀ c t, modulus bs j t ∣ poly (fun k => Φ c (t, k)) - poly c := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    classical
    refine ⟨fun c p => if hi : (p.2 : ℕ) < h then c ⟨p.2, hi⟩ else 0, ?_, ?_⟩
    · refine kcomp_congr bs (kcomp_kinds bs (fun p : Node d d × Fin (2 ^ d) =>
        if hi : (p.2 : ℕ) < h then Kd.copy ⟨p.2, hi⟩ else Kd.zero)) ?_ ?_
      · intro v p; split_ifs <;> rfl
      · simp only [Ico_self, sum_empty, add_zero]
        refine le_trans (sum_le_sum (g := fun _ => d) (fun p _ => ?_)) ?_
        · split_ifs <;> simp [Kd.cost]
        · simp [Node]
    · intro c t
      have : poly (fun k => (fun c p => if hi : (p.2 : ℕ) < h then c ⟨p.2, hi⟩ else 0 :
          (Fin h → K) → (Node d d × Fin (2 ^ d) → K)) c (t, k)) = poly c := by
        ext n; rw [coeff_poly, coeff_poly]
        by_cases hn : n < h
        · rw [dif_pos (by omega), dif_pos hn]; simp [hn]
        · rw [dif_neg hn]; split_ifs <;> simp_all
      rw [this, sub_self]; exact dvd_zero _
  | of_succ j hj ih =>
    classical
    obtain ⟨Φ, hΦ, hdiv⟩ := ih
    have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    let Cp : (Node d (j + 1) × Fin (2 ^ (j + 1)) → K) → (Node d j × Fin (2 ^ j + 2 ^ j) → K) :=
      fun w p => w (parent j p.1, ⟨p.2, by rw [h2]; exact p.2.2⟩)
    have hCp : KComp bs Cp 0 := by
      refine kcomp_congr bs (kcomp_kinds bs (fun p : Node d j × Fin (2 ^ j + 2 ^ j) =>
        Kd.copy (parent j p.1, ⟨p.2, by rw [h2]; exact p.2.2⟩))) (fun v p => rfl) ?_
      simp [Kd.cost]
    obtain ⟨Φd, hΦd, hdd⟩ := div_iter bs (Node d j) (2 ^ j) (j + 1)
      (fun t i => (modulus bs j t).coeff i) (fun t => (modulus_sparse bs j hj.le t).2) (2 ^ j)
    refine ⟨fun c => Φd (Cp (Φ c)), ?_, ?_⟩
    · refine kcomp_congr bs (kcomp_comp bs (kcomp_comp bs hΦ hCp) hΦd) (fun _ _ => rfl) ?_
      rw [sum_eq_sum_Ico_succ_bot hj, lvlCost]
      have hc : Fintype.card (Node d j) = 2 ^ (d - j) := by simp [Node]
      rw [hc]
      have : 2 ^ j * (2 ^ (d - j) * (j + 1) * (d * (2 * d + 1))) =
          2 ^ d * ((j + 1) * (d * (2 * d + 1))) := by
        rw [show 2 ^ d = 2 ^ j * 2 ^ (d - j) by rw [← pow_add]; congr 1; omega]; ring
      rw [this]; omega
    · intro c t
      have e1 : poly (fun k => Cp (Φ c) (t, k)) = poly (fun k => Φ c (parent j t, k)) := by
        ext n; rw [coeff_poly, coeff_poly]
        by_cases hn : n < 2 ^ j + 2 ^ j
        · rw [dif_pos hn, dif_pos (by rw [h2]; exact hn)]
        · rw [dif_neg hn, dif_neg (by rw [h2]; exact hn)]
      have hA := hdd (Cp (Φ c)) t
      rw [← (modulus_sparse bs j hj.le t).1] at hA
      have hB : modulus bs j t ∣ poly (fun k => Cp (Φ c) (t, k)) - poly c := by
        rw [e1]; exact (modulus_dvd bs j hj t).trans (hdiv c (parent j t))
      have := dvd_sub hB hA
      rwa [sub_sub_sub_cancel_left] at this

/-- All the symbols at once: the map `(coefficients of P) ↦ (P(a))_{a ∈ K}`, `deg P < h ≤ 2^d`,
is computed on the bits with at most `2^d d + ∑_{i<d} 2^d (i+1) d(2d+1)` gates. -/
theorem eval_all (h : ℕ) (hh : h ≤ 2 ^ d) :
    KComp bs (fun (c : Fin h → K) (a : K) => ∑ i : Fin h, c i * a ^ (i : ℕ))
      (2 ^ d * d + ∑ i ∈ range d, lvlCost d i) := by
  obtain ⟨Φ, hΦ, hdiv⟩ := tree_claim bs h hh 0 (Nat.zero_le _)
  rw [← Nat.Ico_zero_eq_range]
  refine kcomp_congr bs (kcomp_reindex bs hΦ (fun a : K => (leafOf bs a, (0 : Fin (2 ^ 0)))))
    ?_ le_rfl
  intro c a
  have hd := hdiv c (leafOf bs a)
  rw [modulus_zero, rep_leafOf, dvd_iff_isRoot, IsRoot, eval_sub] at hd
  have e1 : (poly (fun k => Φ c (leafOf bs a, k))).eval a = Φ c (leafOf bs a, 0) := by
    simp [poly]
  have e2 : (poly c).eval a = ∑ i : Fin h, c i * a ^ (i : ℕ) := by
    simp [poly, eval_finsetSum]
  rw [e1, e2, sub_eq_zero] at hd
  exact hd

end tree

end

end MonotoneRealSat
