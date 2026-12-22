import ArithmeticProofs.UniformBound
import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof.Reflection
/-! Fast-growing witness bound for a proof code, uniform in the rank of induction.
Adapted from the reflection argument of AlphaCentauri (Apache License 2.0). -/
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof
open PeanoMinus ISigma0 ISigma1
open OrdinalNotation StepDownArgument PreProof Uniform
open Arithmetic (numeral substNumerals)

section general
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `e` is the negation of the closure of a true bounded formula with at most `N` quantifiers. -/
def FalseClosure (N : ℕ) (e : V) : Prop :=
  ∃ m ≤ N, ∃ θ : ArithmeticSemisentence m, ℬ[<, ℒₒᵣ].Closure θ ∧
    V↓[ℒₒᵣ] ⊧ (∀¹* θ : ArithmeticSentence) ∧ e = neg ℒₒᵣ (⌜∀¹* θ⌝ : V)

lemma isTrue_of_isProper {N : ℕ} {p K B M : V} (hp : IsProper p)
    (hpc : cutRank p ≤ 1)
    (hK : FastGrowing (ordinalTag p) (threePow (natBound (endSequent p) + 1)) K)
    (hB : IsSigma1Formula N B)
    (hcl : ∀ A ∈ endSequent p, (∃ a ≤ M, A = natNotMem a) ∨ A = B ∨
      ∃ m ≤ N, ∃ θ : ArithmeticSemisentence m, ℬ[<, ℒₒᵣ].Closure θ ∧
        V↓[ℒₒᵣ] ⊧ (∀¹* θ : ArithmeticSentence) ∧ A = nf (neg ℒₒᵣ (⌜∀¹* θ⌝ : V))) :
    IsTrueFormulaAt (N + 1) K B := by
  by_contra hf
  apply not_isBadPair (j := N) p K
  and_intros
  · exact hp
  · exact hpc
  · intro A hA
    rcases hcl A hA with (⟨a, -, rfl⟩ | rfl | ⟨m, hm, θ, hθ, -, rfl⟩)
    · exact isSigma1Formula_natNotMem a
    · exact hB
    · exact isSigma1Formula_nf_neg_quote_allClosure hθ (by omega)
  · exact hK
  · rintro ⟨A, hA, hT⟩
    rcases hcl A hA with (⟨a, -, rfl⟩ | rfl | ⟨m, -, θ, hθ, hσ, rfl⟩)
    · exact not_isTrueFormulaAt_natNotMem _ K a hT
    · exact hf hT
    · exact not_isTrueFormulaAt_nf_neg_quote_allClosure hθ hσ _ K hT

/-- From a pure atomic derivation to a proper infinitary proof of cut rank at most one. -/
theorem exists_proper {i N : ℕ} {a d D : V} (hD : (ℒₒᵣ).IsSentence D)
    (ha : ∀ e ∈ a, FalseClosure N e ∨ ∃ m Z : V, IsInductionMatrix (i + 2) m Z ∧
      e = neg ℒₒᵣ (prenexInductionAxiom m Z))
    (hd : CutFreeDerivation (∅ : Theory ℒₒᵣ) d)
    (hat : HasAtomicAxioms d) (hds : fstIdx d = ({D} : V) ∪ a) :
    ∃ p : V, IsProper p ∧ cutRank p ≤ 1 ∧
      ordinalTag p = (fun x ↦ oadd x 1 0)^[i] (oadd (oadd 0 (2 * d + 1) 0) 1 0) ∧
      ∀ A ∈ endSequent p, (∃ a ≤ d, A = natNotMem a) ∨ A = nf D ∨
        ∃ m ≤ N, ∃ θ : ArithmeticSemisentence m, ℬ[<, ℒₒᵣ].Closure θ ∧
          V↓[ℒₒᵣ] ⊧ (∀¹* θ : ArithmeticSentence) ∧ A = nf (neg ℒₒᵣ (⌜∀¹* θ⌝ : V)) := by
  obtain ⟨X, hX, hXa⟩ := exists_inductionEntrySet (i + 2) a
  set e : V := repeatVec (numeral 0) d with he
  have hemb : IsEmbeddingCondition d d e X ((i + 1 + 1 : ℕ) : V) := by
    have hne : ∀ j < len e, ∃ b ≤ d, e.[j] = numeral b := by
      intro j hj
      use 0, zero_le, nth_repeatVec _ _ (by simpa [he] using hj)
    exact ⟨hd, hat, le_rfl, hne, by simp [he], hX⟩
  have hc : (1 : V) < ((i + 1 + 1 : ℕ) : V) := by
    exact_mod_cast (by omega : 1 < i + 1 + 1)
  have he₂ : embeddingOrdinal d ((i + 1 + 1 : ℕ) : V) = oadd (oadd 0 1 0) (2 * d + 1) 0 := by
    rw [embeddingOrdinal_of_not_le hc.not_ge, omegaMulAdd_of_ne_zero (by simp),
      addTerm_zero_right]
  have hlt : Lt (oadd (oadd 0 1 0) (2 * d + 1) 0 : V) (oadd (oadd 0 2 0) 1 0) := by
    rw [lt_iff (oadd_ne_zero _ _ _) (oadd_ne_zero _ _ _), exponent_oadd, exponent_oadd,
      lt_iff (oadd_ne_zero _ _ _) (oadd_ne_zero _ _ _), exponent_oadd, exponent_oadd,
      coefficient_oadd _ _ one_ne_zero, coefficient_oadd _ _ two_ne_zero]
    exact Or.inl (Or.inr ⟨rfl, Or.inl one_lt_two⟩)
  refine ⟨cutElimination^[i] (cutEliminationZero (embedding d d e X ((i + 1 + 1 : ℕ) : V))),
    ?_, ?_, ordinalTag_iterate_cutElimination_embedding i hc d d e X, ?_⟩
  · rw [isProper_iterate_cutElimination, isProper_cutEliminationZero]
    exact ⟨⟨accumulationRank_embedding _ _ _ _ _, by rwa [ordinalTag_embedding, he₂]⟩,
      isProper_embedding.mpr hemb⟩
  · rw [cutRank_iterate_cutElimination, cutRank_cutEliminationZero, cutRank_embedding,
      tsub_tsub, tsub_le_iff_right]
    exact_mod_cast (by omega : i + 1 + 1 ≤ 1 + (1 + i))
  intro A hA
  rw [endSequent_iterate_cutElimination, endSequent_cutEliminationZero, endSequent_embedding,
    mem_embeddingEndSequent_iff] at hA
  rcases hA with (rfl | ⟨ψ, hψ, rfl⟩)
  · left
    use d, le_rfl
  rw [hds, mem_cup_iff, mem_singleton_iff] at hψ
  have hψs : (ℒₒᵣ).IsSentence ψ := by
    rcases hψ with (rfl | hψ)
    · exact hD
    · rcases ha ψ hψ with ⟨m, -, θ, -, -, rfl⟩ | ⟨m, Z, hM, rfl⟩
      · exact Language.IsSemisentence.neg_iff.mpr (Language.IsSentence.quote _)
      · exact isSentence_neg_axiom hM
  rw [embeddedFormula, hψs.fvSubst_eq_self]
  unfold hide
  split_ifs with hh
  · left
    use d, le_rfl
  rcases hψ with (rfl | hψ)
  · exact Or.inr (Or.inl rfl)
  rcases ha ψ hψ with ⟨m, hm, θ, hθ, ht, rfl⟩ | ⟨m, Z, hM, rfl⟩
  · exact Or.inr (Or.inr ⟨m, hm, θ, hθ, ht, rfl⟩)
  · exact absurd (hXa m Z hM hψ) hh

/-- The witness of a proved `Σ₁` instance lies below the fast-growing value read off `d`. -/
theorem exists_witness {i N k : ℕ} (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty k)
    (hφ : ∃ ρ, φ.sigmaInv.val = ∃¹ ρ) (v : Fin k → V) {a d K : V}
    (ha : ∀ e ∈ a, FalseClosure N e ∨ ∃ m Z : V, IsInductionMatrix (i + 2) m Z ∧
      e = neg ℒₒᵣ (prenexInductionAxiom m Z))
    (hd : CutFreeDerivation (∅ : Theory ℒₒᵣ) d) (hat : HasAtomicAxioms d)
    (hds : fstIdx d = ({substNumerals (⌜φ.val⌝ : V) v} : V) ∪ a)
    (hK : FastGrowing ((fun x ↦ oadd x 1 0)^[i] (oadd (oadd 0 (2 * d + 1) 0) 1 0))
      (threePow (d + 1 + 1)) K) :
    ∃ w < K, V ⊧/(w :> v) φ.sigmaInv.val := by
  have hs := isSentence_substNumerals φ v
  obtain ⟨p, hp, hpc, htag, hcl⟩ := exists_proper hs ha hd hat hds
  have hbound : natBound (endSequent p) ≤ d + 1 := by
    apply natBound_le_iff.mpr
    use le_add_self
    intro b hb
    rcases hcl _ hb with (⟨c, hc, h⟩ | h | ⟨m, -, θ, -, -, h⟩)
    · rw [natNotMem_inj.mp h]
      exact le_trans hc le_self_add
    · exact absurd (h ▸ hs.nf.isSemiformula.isUFormula) (natNotMem_not_isUFormula b)
    · have hs : (ℒₒᵣ).IsSentence (neg ℒₒᵣ (⌜∀¹* θ⌝ : V)) :=
        Language.IsSemisentence.neg_iff.mpr (Language.IsSentence.quote _)
      exact absurd (h ▸ hs.nf.isSemiformula.isUFormula) (natNotMem_not_isUFormula b)
  rw [← htag] at hK
  obtain ⟨K', hK'K, hK'⟩ := FastGrowing.mono hp.nf_ordinalTag
    (threePow_le_threePow (add_le_add hbound le_rfl)) hK
  obtain ⟨w, hw, h⟩ := exists_lt_models_of_isTrueFormulaAt_nf_substNumerals φ hφ v
    (isTrue_of_isProper hp hpc hK' (isSigma1Formula_nf_substNumerals φ v) hcl)
  exact ⟨w, lt_of_lt_of_le hw hK'K, h⟩

end general

/-- The ordinal attached to a pure derivation `d` in rank `i + 2`. -/
def proofNote (i d : ℕ) : ONote :=
  ONote.omegaTower i (ONote.oadd (ONote.oadd 0 (2 * d).succPNat 0) 1 0)

lemma quote_proofNote (i d : ℕ) : (⌜proofNote i d⌝ : ℕ) =
    (fun x ↦ oadd x 1 0)^[i] (oadd (oadd 0 (2 * d + 1) 0) 1 0) := by
  rw [proofNote, quote_omegaTower, quote_oadd, quote_oadd]
  simp

lemma negAxiom_cases {n a : ℕ} (ha : ∀ e ∈ a, NegAxiom n e) :
    ∃ N : ℕ, ∀ e ∈ a, FalseClosure N e ∨ ∃ m Z : ℕ, IsInductionMatrix n m Z ∧
      e = neg ℒₒᵣ (prenexInductionAxiom m Z) := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_bound_allClosure_closure_of_peanoMinus
  have H : ∀ e : ℕ, ∃ M, NegAxiom n e → FalseClosure M e ∨ ∃ m Z : ℕ,
      IsInductionMatrix n m Z ∧ e = neg ℒₒᵣ (prenexInductionAxiom m Z) := by
    intro e
    by_cases h : NegAxiom n e
    · rcases h with ⟨σ, hσ | ⟨m, θ, hθ, ht, rfl⟩, he⟩ | h
      · obtain ⟨m, hm, θ, rfl, hθ⟩ := hN₀ σ hσ
        exact ⟨m, fun _ ↦ .inl ⟨m, le_rfl, θ, hθ, Semantics.ModelsSet.models _ hσ, he⟩⟩
      · exact ⟨m, fun _ ↦ .inl ⟨m, le_rfl, θ, hθ, ht, he⟩⟩
      · exact ⟨0, fun _ ↦ .inr h⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose M hM using H
  refine ⟨(Finset.range a).sup M, fun e he ↦ ?_⟩
  rcases hM e (ha e he) with ⟨m, hm, r⟩ | h
  · exact .inl ⟨m, hm.trans (Finset.le_sup (f := M) (Finset.mem_range.mpr (lt_of_mem he))), r⟩
  · exact .inr h

/-- **Uniform extraction.** `G` is primitive recursive and does not depend on the rank `i + 2`,
on the theory `T`, or on the formula `φ`. -/
theorem exists_uniform_bound : ∃ G : ℕ → ℕ, Primrec G ∧ Monotone G ∧
    ∀ (i : ℕ) (T : ArithmeticTheory) [T.Δ₁], (∀ σ ∈ T, σ ∈ 𝗜𝚺(i + 2) ∨ TruePi σ) →
      ∀ (k : ℕ) (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty k), (∃ ρ, φ.sigmaInv.val = ∃¹ ρ) →
        ∀ (v : Fin k → ℕ) (p : ℕ),
          DerivationOf T p ({substNumerals (⌜φ.val⌝ : ℕ) v} : ℕ) →
            ∃ d < G p, ∃ w < (proofNote i d).fastGrowing (3 ^ (d + 2)),
              ℕ ⊧/(w :> v) φ.sigmaInv.val := by
  obtain ⟨G, hG, mG, H⟩ := exists_pure_bound
  refine ⟨G, hG, mG, fun i T _ hT k φ hφ v p hp ↦ ?_⟩
  obtain ⟨d, hdG, a, ha, hd, hat, hds⟩ := H (i + 2) T hT p hp.2
  rw [hp.1] at hds
  obtain ⟨N, hN⟩ := negAxiom_cases ha
  have hthree : ∀ x : ℕ, threePow x = 3 ^ x := by
    intro x
    induction x with
    | zero => simp
    | succ x ih => simp [threePow_succ, ih, pow_succ, mul_comm]
  refine ⟨d, hdG, exists_witness φ hφ v hN hd hat hds ?_⟩
  have hK := (fastGrowing_quote_iff (V := ℕ) (proofNote i d) (3 ^ (d + 2))).mpr rfl
  have hK' : FastGrowing (⌜proofNote i d⌝ : ℕ) (threePow (d + 1 + 1))
      ((proofNote i d).fastGrowing (3 ^ (d + 2))) := by
    rw [hthree]
    simpa using hK
  rw [quote_proofNote] at hK'
  exact hK'

end FFL.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof
