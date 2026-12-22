import ArithmeticProofs.RealProofs
/-! An arithmetical `Σ₁` formula which expresses the Paris–Harrington statement.
The proof of `exists_expresses` is adapted from the file `ProvablyTotal/Growth` of AlphaCentauri
(FormalizedFormalLogic, Apache License 2.0). -/
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace GPalette
open FFL (Exp ORingStructure)
open FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Uniform

open Classical in
/-- The finite set coded by `s`. -/
noncomputable def decode (s : ℕ) : Finset ℕ := (Finset.range s).filter fun x ↦ x ∈ s

lemma mem_decode {s x : ℕ} : x ∈ decode s ↔ x ∈ s := by
  simp only [decode, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  exact fun h ↦ lt_of_mem (V := ℕ) h

lemma exists_decode {N : ℕ} {S : Finset ℕ} (h : S ⊆ Finset.range N) :
    ∃ s < 2 ^ N, decode s = S := by
  obtain ⟨s, hs, H⟩ := exists_code N (· ∈ S)
  refine ⟨s, hs, Finset.ext fun x ↦ mem_decode.trans ((H x).trans ?_)⟩
  exact ⟨fun h ↦ h.2, fun hx ↦ ⟨Finset.mem_range.mp (h hx), hx⟩⟩

lemma decode_subset {N s : ℕ} (h : s < 2 ^ N) : decode s ⊆ Finset.range N := by
  intro x hx
  rw [← exp_nat] at h
  exact Finset.mem_range.mpr (lt_exp_iff.mp h x (mem_decode.mp hx))

open Classical in
lemma card_decode (s : ℕ) : (decode s).card = FFL.FirstOrder.Arithmetic.card s := by
  have H : ∀ b : ℕ, ((Finset.range b).filter fun x ↦ x ∈ s).card = cardBelow s b := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [cardBelow_succ, Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp), ih]
      · exact ih
  exact H s

lemma decode_sub_iff {a s : ℕ} : decode a ⊆ decode s ↔ ∀ x ∈ a, x ∈ s := by
  simp only [Finset.subset_iff, mem_decode]

/-- The Paris–Harrington statement on codes. A colouring is a set `g` of pairs
(set, colour). -/
def CodedPH (c m n N : ℕ) : Prop :=
  ∀ g < Exp.exp (⟪(Exp.exp N : ℕ), c⟫ : ℕ),
    (∃ a < (Exp.exp N : ℕ), ∀ i < c, (⟪a, i⟫ : ℕ) ∉ g) ∨
    ∃ s < (Exp.exp N : ℕ), m ≤ FFL.FirstOrder.Arithmetic.card s ∧
      (∃ i < N, i ∈ s ∧ i ≤ FFL.FirstOrder.Arithmetic.card s) ∧
      ∃ i < c, ∀ a < (Exp.exp N : ℕ), (∃ x < N, x ∈ a ∧ x ∉ s) ∨
        FFL.FirstOrder.Arithmetic.card a ≠ n ∨ (⟪a, i⟫ : ℕ) ∈ g

lemma pair_lt {a b x y : ℕ} (h : a < x) (h' : b < y) : (⟪a, b⟫ : ℕ) < ⟪x, y⟫ :=
  pair_lt_pair h h'

theorem codedPH_iff (c m n N : ℕ) : CodedPH c m n N ↔ PH c m n N := by
  classical
  constructor
  · intro h f
    obtain ⟨g, hg, Hg⟩ := exists_code (⟪(Exp.exp N : ℕ), c⟫ : ℕ) fun z ↦
      ∃ a, ∃ i : Fin c, z = (⟪a, (i : ℕ)⟫ : ℕ) ∧ f (decode a) = i
    have key {a i : ℕ} (ha : a < (Exp.exp N : ℕ)) (hi : i < c) :
        (⟪a, i⟫ : ℕ) ∈ g ↔ f (decode a) = ⟨i, hi⟩ := by
      rw [Hg]
      constructor
      · rintro ⟨-, a', i', e, h'⟩
        obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp e
        exact h'
      · exact fun h' ↦ ⟨pair_lt ha hi, a, ⟨i, hi⟩, rfl, h'⟩
    rw [← exp_nat] at hg
    rcases h g hg with ⟨a, ha, h'⟩ | ⟨s, hs, hm, ⟨j, -, hjs, hj⟩, i, hi, H⟩
    · exact absurd ((key ha (f (decode a)).2).mpr rfl) (h' _ (f (decode a)).2)
    · rw [exp_nat] at hs
      refine ⟨decode s, decode_subset hs, ?_, ⟨j, mem_decode.mpr hjs, ?_⟩, ⟨i, hi⟩, ?_⟩
      · rw [card_decode]; exact hm
      · rw [card_decode]; exact hj
      · intro A hA hAn
        obtain ⟨a, ha, rfl⟩ := exists_decode (hA.trans (decode_subset hs))
        rw [← exp_nat] at ha
        rcases H a ha with ⟨x, -, hxa, hxs⟩ | hc | hg
        · exact absurd (mem_decode.mp (hA (mem_decode.mpr hxa))) hxs
        · exact absurd (card_decode a ▸ hAn) hc
        · exact (key ha hi).mp hg
  · intro h g _
    by_cases hc : ∃ a < (Exp.exp N : ℕ), ∀ i < c, (⟪a, i⟫ : ℕ) ∉ g
    · exact .inl hc
    push Not at hc
    right
    have hc₀ : 0 < c := by
      obtain ⟨i, hi, -⟩ := hc 0 (by rw [exp_nat]; positivity)
      exact Nat.zero_lt_of_lt hi
    let f : Paint c := fun A ↦ if hA : A ⊆ Finset.range N then
        ⟨(hc (exists_decode hA).choose (by
            rw [exp_nat]; exact (exists_decode hA).choose_spec.1)).choose,
          (hc (exists_decode hA).choose (by
            rw [exp_nat]; exact (exists_decode hA).choose_spec.1)).choose_spec.1⟩
      else ⟨0, hc₀⟩
    have hf {a : ℕ} (ha : a < (Exp.exp N : ℕ)) : (⟪a, (f (decode a) : ℕ)⟫ : ℕ) ∈ g := by
      have hA := decode_subset (by rw [← exp_nat]; exact ha : a < 2 ^ N)
      have e : (exists_decode hA).choose = a := by
        have := (exists_decode hA).choose_spec.2
        exact mem_ext fun x ↦ by rw [← mem_decode, this, mem_decode]
      have := (hc (exists_decode hA).choose (by
            rw [exp_nat]; exact (exists_decode hA).choose_spec.1)).choose_spec.2
      simp only [f, dite_eq_left hA]
      convert this using 2
      exact e.symm
    obtain ⟨S, hS, hm, ⟨j, hj, hjc⟩, i, H⟩ := h f
    obtain ⟨s, hs, rfl⟩ := exists_decode hS
    rw [card_decode] at hm hjc
    refine ⟨s, by rw [exp_nat]; exact hs, hm, ⟨j, Finset.mem_range.mp (hS hj),
      mem_decode.mp hj, hjc⟩, i, i.2, fun a ha ↦ ?_⟩
    by_cases h₁ : ∃ x < N, x ∈ a ∧ x ∉ s
    · exact .inl h₁
    right
    by_cases h₂ : FFL.FirstOrder.Arithmetic.card a = n
    · right
      have hsub : decode a ⊆ decode s := by
        intro x hx
        by_contra hxs
        have hx' := mem_decode.mp hx
        exact h₁ ⟨x, Finset.mem_range.mp (decode_subset (by rw [← exp_nat]; exact ha) hx), hx',
          fun h ↦ hxs (mem_decode.mpr h)⟩
      have := H (decode a) hsub (by rw [card_decode]; exact h₂)
      rw [← this]
      exact hf ha
    · exact .inl h₂

/-- The explicit formula `phFormula c (N, m, n)`. -/
noncomputable def phFormula (c : ℕ) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “N m n. ∃ E, !expDef E N ∧ ∃ P, !pairDef P E ↑c ∧ ∃ G, !expDef G P ∧ ∀ g < G,
    (∃ a < E, ∀ i < ↑c, ∃ q, !pairDef q a i ∧ q ∉ g) ∨
    ∃ s < E, ∃ k, !cardDef k s ∧ m ≤ k ∧ (∃ i < N, i ∈ s ∧ i ≤ k) ∧
      ∃ i < ↑c, ∀ a < E, (∃ x < N, x ∈ a ∧ x ∉ s) ∨
        (∃ l, !cardDef l a ∧ l ≠ n) ∨ ∃ q, !pairDef q a i ∧ q ∈ g”

theorem phFormula_iff (c N m n : ℕ) :
    (phFormula c).val.Evalb ![N, m, n] ↔ PH c m n N := by
  rw [← codedPH_iff]
  simp [phFormula, CodedPH]

lemma PH_mono {c m n N M : ℕ} (h : PH c m n N) (hNM : N ≤ M) : PH c m n M := by
  intro f
  obtain ⟨S, hS, r⟩ := h f
  exact ⟨S, hS.trans (Finset.range_mono hNM), r⟩

/-- The prenex formula required by the main theorem exists. It is equivalent, provably in `𝗜𝚺₁`,
to the explicit sentence form `∃ N, phFormula c (N, m, n)`. -/
theorem exists_expresses (c : ℕ) : ∃ φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty 2, Expresses c φ ∧
    (∀ m n N, PH c m n N → ℕ ⊧/![m, n] φ.val) ∧
    𝗜𝚺₁ ⊢ ∀¹* (φ.val 🡘 ∃¹ (phFormula c).val) := by
  have : 𝗕𝚺₁ ⪯ 𝗜𝚺₁ := BSigma_weakerThan_ISigma
  obtain ⟨φ, hprov⟩ := exists_prenex_of_hierarchy 𝗜𝚺₁ (phFormula c).sigma_prop
  set θ : ArithmeticSemisentence (2 + 1 + 1) := φ.sigmaInv.val
  have hθ : ℬ[<, ℒₒᵣ].Closure θ :=
    Bounding.Hierarchy.zero_iff_bounded.mp Bounding.Prenex.val_deltaZero
  have heval : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin (2 + 1) → V),
      (phFormula c).val.Evalb v ↔ ∃ w, θ.Evalb (w :> v) := by
    intro V _ _ v
    have := Semiformula.eval_allClosure.mp
      (models_iff.mp (consequence_iff'.mp (Theory.Proof.sound hprov) V)) v
    simpa [θ, Bounding.Prenex.val_sigmaInv] using this
  let ρ : ArithmeticSemisentence (2 + 1 + 1 + 1) :=
    Rew.subst (#0 :> #1 :> fun i ↦ #i.succ.succ.succ) ▹ θ
  let χ : ArithmeticSemisentence (2 + 1) := (ρ.bexsLT #1).bexsLT #0
  have hχ : ℬ[<, ℒₒᵣ].Closure χ := by simpa [χ, ρ] using hθ
  let ψ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty 2 := ⟨⟨χ, hχ⟩⟩
  have hsem : ∀ (V : Type) [ORingStructure V] (v : Fin 2 → V) (a : V),
      V ⊧/(a :> v) ψ.sigmaInv.val ↔ ∃ y < a, ∃ w < a, θ.Evalb (w :> y :> v) := by
    intro V _ v a
    simp [ψ, χ, ρ, Bounding.Prenex.sigmaInv, Bounding.Prenex.val, Function.comp_def,
      Matrix.comp_vecCons']
  have hall : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin 2 → V),
      V ⊧/v ψ.val ↔ ∃ y, (phFormula c).val.Evalb (y :> v) := by
    intro V _ _ v
    rw [Bounding.Prenex.models_sigmaInv]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨y, -, w, -, hw⟩ := (hsem V v a).mp ha
      exact ⟨y, (heval V _).mpr ⟨w, hw⟩⟩
    · rintro ⟨y, hy⟩
      obtain ⟨w, hw⟩ := (heval V _).mp hy
      have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_ISigma (n := 1)
      have hyw : y ≤ y + w := le_add_of_nonneg_right zero_le
      have hy' : y < y + w + 1 := lt_of_le_of_lt hyw (lt_add_one _)
      have hw' : w < y + w + 1 := lt_of_le_of_lt (le_add_self (a := w) (b := y)) (lt_add_one _)
      exact ⟨y + w + 1, (hsem V v _).mpr ⟨y, hy', w, hw', hw⟩⟩
  refine ⟨ψ, ⟨⟨_, rfl⟩, fun N m n h ↦ ?_⟩, fun m n N h ↦ ?_, ?_⟩
  · obtain ⟨y, hy, w, -, hw⟩ := (hsem ℕ ![m, n] N).mp h
    exact PH_mono ((phFormula_iff c y m n).mp ((heval ℕ _).mpr ⟨w, hw⟩)) (Nat.le_of_lt hy)
  · exact (hall ℕ _).mpr ⟨N, (phFormula_iff c N m n).mpr h⟩
  · apply Arithmetic.complete
    intro V _ _
    apply models_iff.mpr
    apply Semiformula.eval_allClosure.mpr
    intro v
    simpa using hall V v

/-- True instances have proofs, so the main theorem is not vacuous. -/
theorem exists_realProof {c : ℕ} {φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty 2}
    (hφ : ∀ m n N, PH c m n N → ℕ ⊧/![m, n] φ.val) {m n N : ℕ} (h : PH c m n N) :
    ∃ p, RealProof φ n m p := by
  have hs : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (instanceOf φ m n) := by
    have h₀ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ.sigmaInv.val :=
      Bounding.Hierarchy.of_zero Bounding.Prenex.val_deltaZero
    simpa [instanceOf] using h₀
  have ht : ℕ↓[ℒₒᵣ] ⊧ instanceOf φ m n := by
    have := hφ m n N h
    unfold instanceOf
    generalize φ.val = ψ at this ⊢
    simpa [models_iff, Semiformula.eval_substs, Function.comp_def, Matrix.empty_eq]
      using this
  have : 𝗥₀ ⪯ 𝗜𝚺(n - 2) := inferInstance
  obtain ⟨p, hp⟩ := internalize_provability (V := ℕ) (T := 𝗜𝚺(n - 2)) (sigma_one_completeness hs ht)
  exact ⟨p, 𝗜𝚺(n - 2), inferInstance, fun σ hσ ↦ .inl hσ, hp⟩

/-- **Main theorem, with the existence of the formula included.** For each `c ≥ 3` there is a
prenex `Σ₁` form `φ` of the Paris–Harrington statement such that true instances have proofs and, for each `J` provably total
in `𝗣𝗔`, all codes of proofs of `φ(m,n)` in `𝗜𝚺 (n - 2)` with true `Π₁` axioms exceed `J (v n m)`
for all large `n`. -/
theorem genuine_price (c : ℕ) (hc : 3 ≤ c) :
    ∃ φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty 2,
      𝗜𝚺₁ ⊢ ∀¹* (φ.val 🡘 ∃¹ (phFormula c).val) ∧
      (∀ n m N, PH c m n N → ∃ p, RealProof φ n m p) ∧
      ∀ J : ℕ → ℕ, 𝗣𝗔.IsProvablyTotalFunction₁ J →
        ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n + 1, ∀ p, RealProof φ n m p → J (v n m) < p := by
  obtain ⟨φ, hφ, ht, he⟩ := exists_expresses c
  refine ⟨φ, he, fun n m N h ↦ exists_realProof ht h, fun J hJ ↦ ?_⟩
  obtain ⟨n₀, h⟩ := real_price hc hφ hJ
  exact ⟨n₀, fun n hn m hm p hp ↦ h n hn m hm p hp _ le_rfl⟩

end GPalette
