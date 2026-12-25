import ArithmeticProofs.UniformCut
/-! Prenex replacement of induction axioms, uniformly in the rank.
Several private lemmas are adapted from AlphaCentauri (FormalizedFormalLogic, Apache License 2.0);
the rank hypothesis on the matrix is removed. -/
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Arithmetic.Bootstrapping
open PeanoMinus ISigma0 ISigma1
open Arithmetic (numeral numeral_semiterm numeralGraph qqAddGraph)
namespace Uniform
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {m Z : V}

private lemma isSemitermVec_cons_bvarVec {t : V} (ht : IsSemiterm ℒₒᵣ (m + 2) t) :
    IsSemitermVec ℒₒᵣ (m + 1) (m + 2) (t ∷ bvarVec 2 m) :=
  IsSemitermVec.cons_iff.mpr ⟨ht, IsSemitermVec.bvarVec (by rw [add_comm])⟩

private lemma isSemiformula_prenexInductionAtom (hZ : IsSemiformula ℒₒᵣ (m + 1) Z) {t : V}
    (ht : IsSemiterm ℒₒᵣ (m + 2) t) : IsSemiformula ℒₒᵣ (m + 2) (prenexInductionAtom m Z t) :=
  hZ.subst (isSemitermVec_cons_bvarVec ht)

private lemma isSemiterm_bvar_zero : IsSemiterm ℒₒᵣ (m + 2) (^#0 : V) := by simp

private lemma isSemiterm_bvar_one : IsSemiterm ℒₒᵣ (m + 2) (^#1 : V) :=
  IsSemiterm.bvar.mpr <| lt_of_lt_of_le one_lt_two le_add_self

private lemma isSemiterm_succ_bvar_zero : IsSemiterm ℒₒᵣ (m + 2) (^#0 ^+ numeral 1 : V) := by
  simp [Arithmetic.qqAdd]

private lemma subst_qVec_qVec_prenexInductionAtom {t : V} (hZ : IsSemiformula ℒₒᵣ (m + 1) Z)
    (ht : IsSemiterm ℒₒᵣ 2 t) :
    subst ℒₒᵣ (qVec ℒₒᵣ (qVec ℒₒᵣ (fvarVec m))) (prenexInductionAtom m Z t) =
      subst ℒₒᵣ (t ∷ fvarVec m) Z := by
  have ht' : IsSemiterm ℒₒᵣ (m + 2) t :=
    IsSemiterm.def.mpr ⟨ht.isUTerm, (IsSemiterm.def.mp ht).2.trans le_add_self⟩
  have hv : IsSemitermVec ℒₒᵣ (m + 2) 2 (qVec ℒₒᵣ (qVec ℒₒᵣ (fvarVec m))) := by
    simpa [add_assoc, one_add_one_eq_two] using (isSemitermVec_fvarVec (L := ℒₒᵣ) m 0).qVec.qVec
  have hb : IsSemitermVec ℒₒᵣ m (m + 2) (bvarVec 2 m) := IsSemitermVec.bvarVec (by rw [add_comm])
  have h₂ : IsUTermVec ℒₒᵣ (m + 1) (qVec ℒₒᵣ (fvarVec m)) :=
    (isSemitermVec_fvarVec (L := ℒₒᵣ) m 0).qVec.isUTerm
  rw [prenexInductionAtom, substs_substs hZ hv (isSemitermVec_cons_bvarVec ht'),
    termSubstVec_cons ht'.isUTerm hb.isUTerm]
  congr 2
  · apply termSubst_eq_self ht
    intro i hi
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · simp [qVec]
    · have hi' : i + 1 < 1 + 1 := by rwa [one_add_one_eq_two]
      obtain rfl : i = 0 := lt_one_iff_eq_zero.mp (lt_of_add_lt_add_right hi')
      rw [nth_qVec_succ h₂ (by simp : (0 : V) < m + 1)]
      simp [qVec]
  · apply nth_ext' m (hv.termSubstVec hb).lh (by simp)
    intro i hi
    rw [nth_termSubstVec hb.isUTerm hi, nth_bvarVec 2 m i hi, termSubst_bvar,
      show (2 + i : V) = i + 1 + 1 by rw [add_comm, add_assoc, one_add_one_eq_two],
      nth_qVec_qVec_fvarVec hi, nth_fvarVec m i hi]

section typed
variable (K : Semiformula V ℒₒᵣ 1)

private noncomputable def prenexIndFormula : Formula V ℒₒᵣ :=
  ∀¹ ∃¹ (∼K.subst ![Arithmetic.typedNumeral 0] ⋎
    ((K.subst ![Semiterm.bvar 0] ⋏ ∼K.subst ![Semiterm.bvar 0 + Arithmetic.typedNumeral 1]) ⋎
      K.subst ![Semiterm.bvar 1]))

private lemma derivable_prenexIndFormula :
    Derivable (∅ : Theory ℒₒᵣ)
      (insert (neg ℒₒᵣ (prenexIndFormula K).val) ({(indFormula K).val} : V)) := by
  have d : (∅ : Theory ℒₒᵣ).internalize V ⊢!ᵈᵉʳ indFormula K ⫽ ∼prenexIndFormula K ⫽ ∅ := by
    simp only [indFormula, Semiformula.imp_def]
    apply TDerivation.or
    apply TDerivation.rotate₁
    apply TDerivation.or
    apply TDerivation.rotate₁
    apply TDerivation.all
    simp only [Sequent.shift_insert, Sequent.shift_empty]
    apply TDerivation.rotate₃
    simp only [prenexIndFormula, Semiformula.shift_neg, Semiformula.shift_all,
      Semiformula.shift_exs, Semiformula.neg_all, Semiformula.neg_ex]
    apply TDerivation.exs (Semiterm.fvar 0)
    simp only [Semiformula.substs_all]
    apply TDerivation.all
    simp only [Semiformula.free, Semiformula.shift_substs, Semiformula.substs_substs,
      SemitermVec.q, Fin.isValue, Semiformula.shift_or, Semiformula.shift_neg,
      Semiformula.shift_and,
      LogicalConnective.DeMorgan.or, TildeInvolutive.tilde_involutive,
      LogicalConnective.DeMorgan.and, Semiformula.substs_and, Semiformula.substs_or,
      Semiformula.substs_neg, Sequent.shift_insert, Semiformula.shift_exs, Sequent.shift_empty]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.Fin1.eq_one, Fin.isValue,
      Matrix.vecMap_cons', Matrix.head_cons, Semiterm.bShift_fvar, Matrix.tail_cons,
      Matrix.vecMap_nil, Arithmetic.shift_numeral, Arithmetic.subst_numeral, Semiterm.shift_bvar,
      Semiterm.substs_bvar, Matrix.cons_val_zero, Matrix.cons_val_fin_one, Arithmetic.shift_add,
      Arithmetic.subst_add, Matrix.cons_val_one, Semiterm.shift_fvar, zero_add,
      Semiterm.substs_fvar]
    generalize K.shift.shift = K
    apply TDerivation.and (TDerivation.em (K.subst ![Arithmetic.typedNumeral 0]))
    apply TDerivation.and ?_ (TDerivation.em (K.subst ![Semiterm.fvar 1]))
    apply TDerivation.or
    apply TDerivation.rotate₂
    apply TDerivation.exs (Semiterm.fvar 0)
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Semiformula.substs_and,
      Semiformula.substs_neg, Semiformula.substs_substs, Matrix.vecMap_cons', Matrix.head_cons,
      Arithmetic.subst_add, Semiterm.substs_bvar, Matrix.cons_val_fin_one,
      Arithmetic.subst_numeral, Matrix.tail_cons, Matrix.vecMap_nil]
    exact TDerivation.and (TDerivation.em (K.subst ![Semiterm.fvar 0]))
      (TDerivation.em (K.subst ![Semiterm.fvar 0 + Arithmetic.typedNumeral 1]))
  exact d.toDerivable.ofSetEq fun x ↦ by simp; tauto

private lemma prenexIndFormula_val (h : (ℒₒᵣ).IsSemisentence (m + 1) Z)
    (hK : K.val = subst ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) Z) :
    (prenexIndFormula K).val = subst ℒₒᵣ (fvarVec m) (^∀ ^∃ prenexInductionMatrix m Z) := by
  simp only [prenexIndFormula, Nat.reduceAdd, Nat.succ_eq_add_one, Fin.isValue,
    Semiformula.val_all, Semiformula.val_exs, Semiformula.val_or, Semiformula.val_neg,
    Semiformula.val_substs, SemitermVec.val_succ, Matrix.head_cons, Arithmetic.val_numeral,
    Matrix.tail_cons, SemitermVec.val_nil, Semiformula.val_and, Semiterm.bvar_val,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, Arithmetic.val_add, Nat.mod_succ,
    Nat.cast_one]
  have hv : IsSemitermVec ℒₒᵣ (m + 2) 2 (qVec ℒₒᵣ (qVec ℒₒᵣ (fvarVec m))) := by
    simpa [add_assoc, one_add_one_eq_two] using (isSemitermVec_fvarVec (L := ℒₒᵣ) m 0).qVec.qVec
  have hB := isSemiformula_prenexInductionMatrix h.isSemiformula
  have h₀ := isSemiformula_prenexInductionAtom h.isSemiformula (numeral_semiterm _ 0)
  have h₁ := isSemiformula_prenexInductionAtom h.isSemiformula isSemiterm_bvar_zero
  have h₂ := isSemiformula_prenexInductionAtom h.isSemiformula isSemiterm_succ_bvar_zero
  have h₃ := isSemiformula_prenexInductionAtom h.isSemiformula isSemiterm_bvar_one
  have hY := IsUFormula.and.mpr ⟨h₁.isUFormula, h₂.isUFormula.neg⟩
  rw [substs_all (by simpa using hB.isUFormula), substs_ex hB.isUFormula, prenexInductionMatrix,
    substs_or h₀.isUFormula.neg (IsUFormula.or.mpr ⟨hY, h₃.isUFormula⟩), substs_neg h₀ hv,
    substs_or hY h₃.isUFormula, substs_and h₁.isUFormula h₂.isUFormula.neg, substs_neg h₂ hv,
    subst_qVec_qVec_prenexInductionAtom h.isSemiformula (numeral_semiterm _ 0),
    subst_qVec_qVec_prenexInductionAtom h.isSemiformula (by simp),
    subst_qVec_qVec_prenexInductionAtom h.isSemiformula (by simp [Arithmetic.qqAdd]),
    subst_qVec_qVec_prenexInductionAtom h.isSemiformula (IsSemiterm.bvar.mpr one_lt_two), hK,
    subst_subst_qVec_fvarVec h.isSemiformula (numeral_semiterm _ 0),
    subst_subst_qVec_fvarVec h.isSemiformula (by simp),
    subst_subst_qVec_fvarVec h.isSemiformula (by simp [Arithmetic.qqAdd]),
    subst_subst_qVec_fvarVec h.isSemiformula (IsSemiterm.bvar.mpr one_lt_two)]

end typed

private lemma derivable_neg_prenexInductionAxiom {m b K Z : V}
    (hM : (ℒₒᵣ).IsSemisentence (m + 1) Z) (hb : (ℒₒᵣ).IsSemisentence m b)
    (hKs : IsSemiformula ℒₒᵣ 1 K) (hZK : subst ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) Z = K)
    (hsub : subst ℒₒᵣ (fvarVec m) b = indBodyVal K) :
    Derivable (∅ : Theory ℒₒᵣ)
      (insert (neg ℒₒᵣ (prenexInductionAxiom m Z)) ({qqAlls b m} : V)) := by
  have hq : (ℒₒᵣ).IsSemisentence m (^∀ ^∃ prenexInductionMatrix m Z) := by
    simpa [add_assoc, one_add_one_eq_two] using isSemisentence_prenexInductionMatrix hM
  let Kt : Semiformula V ℒₒᵣ 1 := ⟨K, by simpa using hKs⟩
  have d := derivable_prenexIndFormula Kt
  rw [prenexIndFormula_val Kt hM hZK.symm, ← indBodyVal_val Kt, ← hsub] at d
  exact Derivable.neg_qqAlls_qqAlls hb hq d

/-- `q` is an induction axiom built from the matrix `Z` with `m` parameters. No rank is recorded. -/
def IndMatrix (q m Z : V) : Prop :=
  ∃ b ≤ q, q = qqAlls b m ∧ IsUFormula ℒₒᵣ b ∧ shift ℒₒᵣ b = b ∧ bv ℒₒᵣ b = m ∧
    IsSemiformula ℒₒᵣ (m + 1) Z ∧ shift ℒₒᵣ Z = Z ∧
    IsSemiformula ℒₒᵣ 1 (subst ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) Z) ∧
    subst ℒₒᵣ (fvarVec m) b = indBodyVal (subst ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) Z)

noncomputable def indMatrixDef : 𝚷ᴬ₁.Semisentence 3 := .mkPi
  “q m Z. ∃ b < q + 1, (∀ y, !qqAllsDef y b m → y = q) ∧ !(isUFormula ℒₒᵣ).pi b ∧
    (∀ y, !(shiftGraph ℒₒᵣ) y b → y = b) ∧ (∀ y, !(bvGraph ℒₒᵣ) y b → y = m) ∧
    !(isSemiformula ℒₒᵣ).pi (m + 1) Z ∧ (∀ y, !(shiftGraph ℒₒᵣ) y Z → y = Z) ∧
    ∀ f, !fvarVecDef f m → ∀ w, !(qVecGraph ℒₒᵣ) w f → ∀ K, !(substsGraph ℒₒᵣ) K w Z →
      !(isSemiformula ℒₒᵣ).pi 1 K ∧ ∀ s, !(substsGraph ℒₒᵣ) s f b →
        ∀ y, !indBodyValGraph y K → s = y”

lemma indMatrix_iff (v : Fin 3 → V) :
    indMatrixDef.val.Evalb v ↔ IndMatrix (v 0) (v 1) (v 2) := by
  simp [indMatrixDef, IndMatrix, lt_succ_iff_le,
    eq_comm]

theorem IndMatrix.derivable {q : V} (h : IndMatrix q m Z) :
    Derivable (∅ : Theory ℒₒᵣ)
      (insert (neg ℒₒᵣ (prenexInductionAxiom m Z)) ({q} : V)) := by
  obtain ⟨b, -, rfl, hU, hsh, hbv, hZ, hZs, hK, hsub⟩ := h
  exact derivable_neg_prenexInductionAxiom (.of_shift_eq hZ hZs)
    (.of_shift_eq (hbv ▸ hU.isSemiformula) hsh) hK rfl hsub

noncomputable def atomGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y m Z t. ∃ b, !bvarVecDef b 2 m ∧ ∃ w, !adjoinDef w t b ∧ !(substsGraph ℒₒᵣ) y w Z”

noncomputable def axiomGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y m Z. ∃ o, !numeralGraph o 0 ∧ ∃ i, !numeralGraph i 1 ∧ ∃ b₀, !qqBvarDef b₀ 0 ∧
    ∃ b₁, !qqBvarDef b₁ 1 ∧ ∃ s, !qqAddGraph s b₀ i ∧
    ∃ A₀, !atomGraph A₀ m Z o ∧ ∃ A₁, !atomGraph A₁ m Z b₀ ∧ ∃ A₂, !atomGraph A₂ m Z s ∧
    ∃ A₃, !atomGraph A₃ m Z b₁ ∧ ∃ n₀, !(negGraph ℒₒᵣ) n₀ A₀ ∧ ∃ n₂, !(negGraph ℒₒᵣ) n₂ A₂ ∧
    ∃ c, !qqAndDef c A₁ n₂ ∧ ∃ d, !qqOrDef d c A₃ ∧ ∃ e, !qqOrDef e n₀ d ∧
    ∃ x, !qqExsDef x e ∧ ∃ a, !qqAllDef a x ∧ !qqAllsDef y a m”

instance atom_defined : 𝚺ᴬ₁-Function₃ (prenexInductionAtom : V → V → V → V) via atomGraph :=
  .mk fun v ↦ by simp [atomGraph, prenexInductionAtom]

instance axiom_defined : 𝚺ᴬ₁-Function₂ (prenexInductionAxiom : V → V → V) via axiomGraph :=
  .mk fun v ↦ by simp [axiomGraph, prenexInductionAxiom, prenexInductionMatrix]

noncomputable def replDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y q m Z. !indMatrixDef q m Z → !(derivation (∅ : Theory ℒₒᵣ)).sigma y ∧ ∃ a, !axiomGraph a m Z ∧
    ∃ e, !(negGraph ℒₒᵣ) e a ∧ ∃ s, !insertDef s q 0 ∧ ∃ t, !insertDef t e s ∧ !fstIdxDef t y”

lemma repl_iff (v : Fin 4 → V) : replDef.val.Evalb v ↔
    (IndMatrix (v 1) (v 2) (v 3) → DerivationOf (∅ : Theory ℒₒᵣ) (v 0)
      (insert (neg ℒₒᵣ (prenexInductionAxiom (v 2) (v 3))) ({v 1} : V))) := by
  have h := fun a b c : V ↦ indMatrix_iff ![a, b, c]
  have e : ({v 1} : V) = insert (v 1) 0 := by simp [← emptyset_def]
  simp only [e]
  simp [replDef, h, DerivationOf, Bounding.HierarchySymbol.Semiformula.val_sigma, eq_comm,
    and_comm]

/-- The replacement derivation of an induction axiom has primitive recursive size,
independently of the rank of the axiom. -/
theorem exists_primrec_repl : ∃ g : List ℕ → ℕ, Primrec g ∧ ∀ q m Z : ℕ, IndMatrix q m Z →
    ∃ y < g [q, m, Z], DerivationOf (∅ : Theory ℒₒᵣ) y
      (insert (neg ℒₒᵣ (prenexInductionAxiom m Z)) ({q} : ℕ)) := by
  obtain ⟨g, hg, H⟩ := exists_primrec_bound_of_models replDef fun V _ _ v ↦ by
    by_cases h : IndMatrix (v 0) (v 1) (v 2)
    · obtain ⟨y, hy⟩ := h.derivable
      exact ⟨y, (repl_iff _).mpr fun _ ↦ hy⟩
    · exact ⟨0, (repl_iff _).mpr fun h' ↦ absurd h' h⟩
  refine ⟨g, hg, fun q m Z h ↦ ?_⟩
  obtain ⟨y, hy, h'⟩ := H ![q, m, Z]
  exact ⟨y, by simpa using hy, (repl_iff _).mp h' h⟩

end Uniform
end FFL.FirstOrder.Arithmetic.Bootstrapping
