import Mathlib

/-!
# Article J — `lem:subspace` (polynômes de sous-espaces, transformée additive)

Cadre : `K` corps de caractéristique 2, `u : ℕ → K` ; `V_0 = {0}`,
`V_{j+1} = V_j ∪ (u_{j+1} + V_j)` (l'espace engendré par `u_1, …, u_{j+1}`), sous l'hypothèse
d'indépendance `u_{j+1} ∉ V_j` ; `L_j = ∏_{a ∈ V_j} (T - a)`.
Énoncés : `L_0 = T` ; `L_{j+1} = L_j (L_j + L_j(u_{j+1}))` ; `L_j = ∑_{i ≤ j} c_{j,i} T^{2^i}` avec
`c_{j,j} = 1` ; pour tout `c`, `∏_{a ∈ c + V_j} (T - a) = L_j(T) + L_j(c)`.
L'article prend `K = 𝔽_{2^d} = 𝔽₂[T]/(irréductible)` et `u_k = T^{k-1}` (`subspace_powers`).
-/

open Polynomial Finset

namespace MonotoneRealSat

section subspace

variable {K : Type*} [Field K] [CharP K 2] [DecidableEq K] (u : ℕ → K)

/-- `V_j`, the `𝔽₂`-span of `u_1, …, u_j`, as a finite set. -/
def Vs : ℕ → Finset K
  | 0 => {0}
  | j + 1 => Vs j ∪ (Vs j).image (· + u (j + 1))

/-- `L_j(T) = ∏_{a ∈ V_j} (T - a)`. -/
noncomputable def Lsub (j : ℕ) : K[X] := ∏ a ∈ Vs u j, (X - C a)

lemma Vs_add_closed : ∀ j, ∀ a ∈ Vs u j, ∀ b ∈ Vs u j, a + b ∈ Vs u j := by
  intro j
  induction j with
  | zero => intro a ha b hb; simp [Vs] at ha hb; simp [Vs, ha, hb]
  | succ j ih =>
    intro a ha b hb
    simp only [Vs, mem_union, mem_image] at ha hb ⊢
    have h2 : u (j + 1) + u (j + 1) = 0 := CharTwo.add_self_eq_zero _
    rcases ha with ha | ⟨a', ha', rfl⟩ <;> rcases hb with hb | ⟨b', hb', rfl⟩
    · exact Or.inl (ih a ha b hb)
    · exact Or.inr ⟨a + b', ih a ha b' hb', by ring⟩
    · exact Or.inr ⟨a' + b, ih a' ha' b hb, by ring⟩
    · left
      have : a' + u (j + 1) + (b' + u (j + 1)) = a' + b' := by
        linear_combination h2
      rw [this]; exact ih a' ha' b' hb'

lemma Vs_disjoint (j : ℕ) (hind : u (j + 1) ∉ Vs u j) :
    Disjoint (Vs u j) ((Vs u j).image (· + u (j + 1))) := by
  rw [disjoint_left]
  intro a ha ha'
  obtain ⟨b, hb, rfl⟩ := mem_image.mp ha'
  apply hind
  have := Vs_add_closed u j _ ha b hb
  have e : b + u (j + 1) + b = u (j + 1) := by linear_combination (CharTwo.add_self_eq_zero b)
  rwa [e] at this

/-- Linearized form: `L = ∑_{i ≤ j} c_i T^{2^i}`. -/
def IsLin (L : K[X]) (j : ℕ) : Prop :=
  ∃ c : ℕ → K, c j = 1 ∧ L = ∑ i ∈ range (j + 1), C (c i) * X ^ (2 ^ i)

lemma comp_X_add_C_of_lin (L : K[X]) (j : ℕ) (hL : IsLin L j) (b : K) :
    L.comp (X + C b) = L + C (L.eval b) := by
  obtain ⟨c, -, rfl⟩ := hL
  simp only [Polynomial.sum_comp, mul_comp, C_comp, X_pow_comp, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_X, map_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro i _
  rw [add_pow_char_pow (p := 2), ← C_pow, C_mul]; ring

lemma lin_add (L : K[X]) (j : ℕ) (hL : IsLin L j) (x y : K) :
    L.eval (x + y) = L.eval x + L.eval y := by
  obtain ⟨c, -, rfl⟩ := hL
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, ← sum_add_distrib]
  apply sum_congr rfl; intro i _
  rw [add_pow_char_pow (p := 2)]; ring

/-- `lem:subspace`, the recursion, the linearized form and the coset formula. -/
theorem subspace (n : ℕ) (hind : ∀ j < n, u (j + 1) ∉ Vs u j) :
    Lsub u 0 = X ∧
    (∀ j < n, Lsub u (j + 1) = Lsub u j * (Lsub u j + C ((Lsub u j).eval (u (j + 1))))) ∧
    (∀ j ≤ n, IsLin (Lsub u j) j) ∧
    (∀ j ≤ n, ∀ c : K, ∏ a ∈ (Vs u j).image (· + c), (X - C a) =
      Lsub u j + C ((Lsub u j).eval c)) := by
  -- the coset product is a composition
  have hcoset : ∀ j (c : K), ∏ a ∈ (Vs u j).image (· + c), (X - C a) = (Lsub u j).comp (X + C c) := by
    intro j c
    rw [prod_image (fun a _ b _ h => add_right_cancel h), Lsub, Polynomial.prod_comp]
    apply prod_congr rfl; intro a _
    simp only [sub_comp, X_comp, C_comp, C_add]
    rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add]; ring
  have hrec : ∀ j < n, Lsub u (j + 1) = Lsub u j * (Lsub u j).comp (X + C (u (j + 1))) := by
    intro j hj
    rw [← hcoset, Lsub, Lsub, Vs, prod_union (Vs_disjoint u j (hind j hj))]
  have hlin : ∀ j ≤ n, IsLin (Lsub u j) j := by
    intro j
    induction j with
    | zero => intro _; exact ⟨fun _ => 1, rfl, by simp [Lsub, Vs]⟩
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      rw [hrec j (by omega), comp_X_add_C_of_lin _ j ih]
      obtain ⟨c, hc, hL⟩ := ih
      set e := (Lsub u j).eval (u (j + 1))
      refine ⟨fun i => (if i = 0 then 0 else c (i - 1) ^ 2) + (if i ≤ j then e * c i else 0),
        by simp [hc], ?_⟩
      rw [mul_add, ← sq, hL, sum_pow_char (p := 2), mul_comm, mul_sum]
      simp only [C_add, add_mul, sum_add_distrib]
      congr 1
      · conv_rhs => rw [sum_range_succ']
        have h0 : C ((if (0 : ℕ) = 0 then (0 : K) else c (0 - 1) ^ 2)) * X ^ 2 ^ 0 = 0 := by simp
        rw [h0, add_zero]
        apply sum_congr rfl; intro i _
        rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel, mul_pow, ← C_pow, ← pow_mul,
          pow_succ 2 i]
      · conv_rhs => rw [sum_range_succ]
        rw [if_neg (show ¬ (j + 1 ≤ j) from by omega), C_0, zero_mul, add_zero]
        apply sum_congr rfl; intro i hi
        have : i ≤ j := by simp at hi; omega
        rw [if_pos this, C_mul]; ring
  refine ⟨by simp [Lsub, Vs], fun j hj => ?_, hlin, fun j hj c => ?_⟩
  · rw [hrec j hj, comp_X_add_C_of_lin _ j (hlin j hj.le)]
  · rw [hcoset, comp_X_add_C_of_lin _ j (hlin j hj)]

end subspace

section powers

open AdjoinRoot

/-- Independence for the article's basis: in `𝔽₂[T]/(f)`, `f` irreducible of degree `d`, with
`u_k = T^{k-1}`, `u_{j+1} ∉ V_j` for `j < d`. -/
theorem powers_indep (f : (ZMod 2)[X]) [Fact (Irreducible f)] [DecidableEq (AdjoinRoot f)] :
    ∀ j < f.natDegree,
      (root f ^ j) ∉ Vs (fun k => root f ^ (k - 1)) j := by
  have hf : f ≠ 0 := (Fact.out : Irreducible f).ne_zero
  set pb := AdjoinRoot.powerBasis hf
  have hdim : pb.dim = f.natDegree := AdjoinRoot.powerBasis_dim hf
  have hv : ∀ i : Fin pb.dim, pb.basis i = root f ^ (i : ℕ) := by
    intro i; rw [PowerBasis.coe_basis]; simp [pb, AdjoinRoot.powerBasis_gen]
  have hsub : ∀ j ≤ pb.dim, ∀ a ∈ Vs (fun k => root f ^ (k - 1)) j,
      a ∈ Submodule.span (ZMod 2) (pb.basis '' {i : Fin pb.dim | (i : ℕ) < j}) := by
    intro j
    induction j with
    | zero => intro _ a ha; simp [Vs] at ha; subst ha; exact Submodule.zero_mem _
    | succ j ih =>
      intro hj a ha
      have hmono : Submodule.span (ZMod 2) (pb.basis '' {i : Fin pb.dim | (i : ℕ) < j}) ≤
          Submodule.span (ZMod 2) (pb.basis '' {i : Fin pb.dim | (i : ℕ) < j + 1}) :=
        Submodule.span_mono (Set.image_mono (fun i hi => by simp at hi ⊢; omega))
      have hu : root f ^ j ∈
          Submodule.span (ZMod 2) (pb.basis '' {i : Fin pb.dim | (i : ℕ) < j + 1}) := by
        apply Submodule.subset_span
        exact ⟨⟨j, by omega⟩, by simp, by rw [hv]⟩
      simp only [Vs, mem_union, mem_image] at ha
      rcases ha with ha | ⟨b, hb, rfl⟩
      · exact hmono (ih (by omega) a ha)
      · simp only [Nat.add_sub_cancel]
        exact Submodule.add_mem _ (hmono (ih (by omega) b hb)) hu
  intro j hj hmem
  have hj' : j < pb.dim := by rw [hdim]; exact hj
  have := hsub j hj'.le _ hmem
  have hli := pb.basis.linearIndependent
  have hnot := hli.notMem_span_image (s := {i : Fin pb.dim | (i : ℕ) < j}) (x := ⟨j, hj'⟩)
    (by simp)
  rw [hv] at hnot
  exact hnot this

/-- `lem:subspace` as stated: `𝔽_q = 𝔽₂[T]/(f)`, `f` irreducible of degree `d`, `u_k = T^{k-1}`,
`L_j = ∏_{a ∈ V_j}(T - a)`: `L_0 = T`, `L_{j+1} = L_j (L_j + L_j(u_{j+1}))` (`j < d`),
`L_j = ∑_{i ≤ j} c_{j,i} T^{2^i}` with `c_{j,j} = 1`, and `∏_{a ∈ c+V_j}(T - a) = L_j(T) + L_j(c)`
(`j ≤ d`). -/
theorem subspace_article (f : (ZMod 2)[X]) [Fact (Irreducible f)]
    [DecidableEq (AdjoinRoot f)] :
    haveI : CharP (AdjoinRoot f) 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot f)).injective 2
    let u : ℕ → AdjoinRoot f := fun k => root f ^ (k - 1)
    Lsub u 0 = X ∧
    (∀ j < f.natDegree, Lsub u (j + 1) = Lsub u j * (Lsub u j + C ((Lsub u j).eval (u (j + 1))))) ∧
    (∀ j ≤ f.natDegree, IsLin (Lsub u j) j) ∧
    (∀ j ≤ f.natDegree, ∀ c : AdjoinRoot f, ∏ a ∈ (Vs u j).image (· + c), (X - C a) =
      Lsub u j + C ((Lsub u j).eval c)) := by
  haveI : CharP (AdjoinRoot f) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot f)).injective 2
  exact subspace _ f.natDegree (fun j hj => by simpa using powers_indep f j hj)

end powers

end MonotoneRealSat

#print axioms MonotoneRealSat.subspace
#print axioms MonotoneRealSat.subspace_article
