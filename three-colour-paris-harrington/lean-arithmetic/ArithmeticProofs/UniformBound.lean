import ArithmeticProofs.UniformAxiom
import Mathlib.Computability.Ackermann
/-! A proof in `𝗜𝚺 n` plus true `Π₁` axioms becomes a pure atomic cut-free derivation.
Its size is a primitive recursive function of the proof, the same for all `n`. -/
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Arithmetic.Bootstrapping
open PeanoMinus ISigma0 ISigma1
namespace Uniform

/-- `σ` is a true universal closure of a bounded formula. -/
def TruePi (σ : ArithmeticSentence) : Prop :=
  ∃ (m : ℕ) (θ : ArithmeticSemisentence m), ℬ[<, ℒₒᵣ].Closure θ ∧
    ℕ↓[ℒₒᵣ] ⊧ (∀¹* θ : ArithmeticSentence) ∧ σ = ∀¹* θ

/-- The negated axioms which may remain in the end-sequent. -/
def NegAxiom (n : ℕ) (e : ℕ) : Prop :=
  (∃ σ : ArithmeticSentence, (σ ∈ 𝗣𝗔⁻ ∨ TruePi σ) ∧ e = neg ℒₒᵣ (⌜σ⌝ : ℕ)) ∨
    ∃ m Z : ℕ, IsInductionMatrix n m Z ∧ e = neg ℒₒᵣ (prenexInductionAxiom m Z)

section general
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma isSentence_neg_axiom {n : ℕ} {m Z : V} (hM : IsInductionMatrix n m Z) :
    (ℒₒᵣ).IsSentence (neg ℒₒᵣ (prenexInductionAxiom m Z)) := by
  apply Language.IsSemisentence.neg_iff.mpr
  have hq : (ℒₒᵣ).IsSemisentence m (^∀ ^∃ prenexInductionMatrix m Z) := by
    simpa [add_assoc, one_add_one_eq_two] using isSemisentence_prenexInductionMatrix hM.1
  apply Language.IsSemisentence.of_shift_eq (IsSemiformula.qqAlls (by simpa using hq.1))
  rw [shift_qqAlls hq.1.isUFormula, hq.shift_eq]

lemma exists_indMatrix {n : ℕ} {q : V} (h : InductionR (IsPrenexHierarchy 𝚺 n) q) :
    ∃ m ≤ q, ∃ Z ≤ q, IsInductionMatrix n m Z ∧ IndMatrix q m Z := by
  obtain ⟨m, hm, b, hb, rfl, hU, hsh, hbv, K, hK, hKs, hKS, hsub⟩ := h
  have hbs : (ℒₒᵣ).IsSemisentence m b := .of_shift_eq (hbv ▸ hU.isSemiformula) hsh
  have hfv := isSemitermVec_fvarVec (L := ℒₒᵣ) m 0
  have hsub₀ := hsub
  rw [show indBodyVal K = _ ^⋎ (_ ^⋎ ^∀ K) from rfl] at hsub
  obtain ⟨b₁, b₂, rfl, -, h₂⟩ := exists_eq_or_of_subst_eq hU hsub
  obtain ⟨b₃, b₄, rfl, -, h₄⟩ := exists_eq_or_of_subst_eq (IsUFormula.or.mp hU).2 h₂
  obtain ⟨Z, rfl, hZK⟩ := exists_eq_all_of_subst_eq (IsUFormula.or.mp (IsUFormula.or.mp hU).2).2 h₄
  have hZs : (ℒₒᵣ).IsSemisentence (m + 1) Z := by
    exact Language.IsSemisentence.all_iff.mp (Language.IsSemisentence.or_iff.mp
      (Language.IsSemisentence.or_iff.mp hbs).2).2
  have hZp : IsPrenexHierarchy 𝚺 n Z :=
    IsPrenexHierarchy.of_subst hfv.qVec hZs.isSemiformula (hZK ▸ hKS)
  have hZle : Z ≤ qqAlls (b₁ ^⋎ b₃ ^⋎ ^∀ Z) m :=
    (le_qqAll Z).trans <| (lt_or_right b₃ _).le.trans <| (lt_or_right b₁ _).le.trans hb
  exact ⟨m, hm, Z, hZle, ⟨hZs, hZp⟩, _, hb, rfl, hU, hsh, hbv, hZs.isSemiformula, hZs.shift_eq,
    hZK ▸ hKs, hZK ▸ hsub₀⟩

end general

lemma NegAxiom.isSentence {n e : ℕ} (h : NegAxiom n e) : (ℒₒᵣ).IsSentence e := by
  rcases h with ⟨σ, -, rfl⟩ | ⟨m, Z, hM, rfl⟩
  · exact Language.IsSemisentence.neg_iff.mpr (Language.IsSentence.quote σ)
  · exact isSentence_neg_axiom hM

noncomputable def emDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y q. !(isSemiformula ℒₒᵣ).pi 0 q → !(derivation (∅ : Theory ℒₒᵣ)).sigma y ∧
    ∃ e, !(negGraph ℒₒᵣ) e q ∧ ∃ s, !insertDef s q 0 ∧ ∃ t, !insertDef t e s ∧ !fstIdxDef t y”

lemma em_iff {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin 2 → V) :
    emDef.val.Evalb v ↔ (IsFormula ℒₒᵣ (v 1) → DerivationOf (∅ : Theory ℒₒᵣ) (v 0)
      (insert (neg ℒₒᵣ (v 1)) ({v 1} : V))) := by
  have e : ({v 1} : V) = insert (v 1) 0 := by simp [← emptyset_def]
  simp only [e]
  simp [emDef, DerivationOf, Bounding.HierarchySymbol.Semiformula.val_sigma, eq_comm, and_comm]

theorem exists_primrec_em : ∃ g : List ℕ → ℕ, Primrec g ∧ ∀ q : ℕ, IsFormula ℒₒᵣ q →
    ∃ y < g [q], DerivationOf (∅ : Theory ℒₒᵣ) y (insert (neg ℒₒᵣ q) ({q} : ℕ)) := by
  obtain ⟨g, hg, H⟩ := exists_primrec_bound_of_models emDef fun V _ _ v ↦ by
    by_cases h : IsFormula ℒₒᵣ (v 0)
    · obtain ⟨y, hy⟩ := Derivable.em (T := (∅ : Theory ℒₒᵣ)) (s := insert (neg ℒₒᵣ (v 0)) {v 0})
        (by simp [h]) (v 0) (by simp) (by simp)
      exact ⟨y, (em_iff _).mpr fun _ ↦ hy⟩
    · exact ⟨0, (em_iff _).mpr fun h' ↦ absurd h' h⟩
  refine ⟨g, hg, fun q h ↦ ?_⟩
  obtain ⟨y, hy, h'⟩ := H ![q]
  exact ⟨y, by simpa using hy, (em_iff _).mp h' h⟩

/-- A primitive recursive function has a monotone primitive recursive bound. -/
theorem exists_mono {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ G : ℕ → ℕ, Primrec G ∧ Monotone G ∧ ∀ x, f x ≤ G x := by
  refine ⟨fun x ↦ Nat.rec (f 0) (fun n r ↦ max r (f (n + 1))) x,
    Primrec.nat_rec₁ (f := fun n r ↦ max r (f (n + 1))) _
      (Primrec.nat_max.comp .snd (hf.comp (Primrec.succ.comp .fst))),
    monotone_nat_of_le_succ fun n ↦ le_max_left _ _, fun x ↦ ?_⟩
  cases x with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

lemma pair_mono {a b x y : ℕ} (h : a ≤ x) (h' : b ≤ y) : Nat.pair a b ≤ Nat.pair x y := by
  rcases h.eq_or_lt with rfl | h
  · rcases h'.eq_or_lt with rfl | h'
    · exact le_rfl
    · exact (Nat.pair_lt_pair_right _ h').le
  · refine (Nat.pair_lt_pair_left _ h).le.trans ?_
    rcases h'.eq_or_lt with rfl | h'
    · exact le_rfl
    · exact (Nat.pair_lt_pair_right _ h').le

/-- The same for a list of four entries (shorter lists are padded by the caller). -/
theorem exists_mono₄ {g : List ℕ → ℕ} (hg : Primrec g) :
    ∃ G : ℕ → ℕ, Primrec G ∧ Monotone G ∧
      ∀ a b c d x, a ≤ x → b ≤ x → c ≤ x → d ≤ x → g [a, b, c, d] ≤ G x := by
  have u₁ : Primrec fun z : ℕ ↦ z.unpair.1 := Primrec.fst.comp .unpair
  have u₂ : Primrec fun z : ℕ ↦ z.unpair.2 := Primrec.snd.comp .unpair
  obtain ⟨G, hG, hm, hb⟩ := exists_mono (f := fun z ↦ g [z.unpair.1, z.unpair.2.unpair.1,
      z.unpair.2.unpair.2.unpair.1, z.unpair.2.unpair.2.unpair.2]) <|
    hg.comp <| Primrec.list_cons.comp u₁ <| Primrec.list_cons.comp (u₁.comp u₂) <|
      Primrec.list_cons.comp (u₁.comp (u₂.comp u₂)) <|
        Primrec.list_cons.comp (u₂.comp (u₂.comp u₂)) (.const [])
  refine ⟨fun x ↦ G (Nat.pair x (Nat.pair x (Nat.pair x x))), hG.comp ?_, ?_, ?_⟩
  · exact Primrec₂.natPair.comp .id (Primrec₂.natPair.comp .id (Primrec₂.natPair.comp .id .id))
  · intro x y h
    exact hm (pair_mono h (pair_mono h (pair_mono h h)))
  · intro a b c d x ha hb' hc hd
    have := hb (Nat.pair a (Nat.pair b (Nat.pair c d)))
    simp only [Nat.unpair_pair] at this
    exact this.trans (hm (pair_mono ha (pair_mono hb' (pair_mono hc hd))))

lemma nle {a b : ℕ} (h : @LE.le ℕ instLE_foundation a b) : a ≤ b := by
  rcases h with rfl | h
  · exact le_rfl
  · exact Nat.le_of_lt h

lemma exp_nat (b : ℕ) : (Exp.exp b : ℕ) = 2 ^ b := by
  induction b with
  | zero => simp
  | succ b ih => rw [exp_succ, ih, pow_succ, mul_comm]; rfl

/-- Every decidable or undecidable part of `[0, b)` has a code below `2 ^ b`. -/
lemma exists_code (b : ℕ) (P : ℕ → Prop) : ∃ s < 2 ^ b, ∀ x, x ∈ s ↔ x < b ∧ P x := by
  classical
  have H : ∃ s : ℕ, ∀ x, x ∈ s ↔ x < b ∧ P x := by
    induction b with
    | zero => exact ⟨∅, by simp⟩
    | succ b ih =>
      obtain ⟨s, hs⟩ := ih
      by_cases h : P b
      · refine ⟨insert b s, fun x ↦ ?_⟩
        rw [mem_bitInsert_iff, hs]
        constructor
        · rintro (rfl | h') <;> [exact ⟨by omega, h⟩; exact ⟨by omega, h'.2⟩]
        · rintro ⟨h₁, h₂⟩
          by_cases e : x = b
          · exact .inl e
          · exact .inr ⟨by omega, h₂⟩
      · refine ⟨s, fun x ↦ (hs x).trans ⟨fun h' ↦ ⟨by omega, h'.2⟩, fun h' ↦ ⟨?_, h'.2⟩⟩⟩
        have : x ≠ b := by rintro rfl; exact h h'.2
        omega
  obtain ⟨s, hs⟩ := H
  exact ⟨s, by rw [← exp_nat]; exact lt_exp_iff.mpr fun x hx ↦ ((hs x).mp hx).1, hs⟩

/-- One bound for all replacement derivations. -/
theorem exists_replacement_bound : ∃ R : ℕ → ℕ, Primrec R ∧ Monotone R ∧
    ∀ (n : ℕ) (σ : ArithmeticSentence) (p : ℕ), (⌜σ⌝ : ℕ) ≤ p → (σ ∈ 𝗜𝚺n ∨ TruePi σ) →
      ∃ h < R p, ∃ e < R p, NegAxiom n e ∧ Derivation (∅ : Theory ℒₒᵣ) h ∧
        ∀ z ∈ fstIdx h, z = (⌜σ⌝ : ℕ) ∨ z = e := by
  obtain ⟨g₁, hg₁, H₁⟩ := exists_primrec_em
  obtain ⟨g₂, hg₂, H₂⟩ := exists_primrec_repl
  have t₁ : Primrec fun l : List ℕ ↦ l.take 1 := Primrec.list_take.comp (.const 1) .id
  have t₂ : Primrec fun l : List ℕ ↦ l.take 3 := Primrec.list_take.comp (.const 3) .id
  obtain ⟨G₁, hG₁, m₁, b₁⟩ := exists_mono₄ (hg₁.comp t₁)
  obtain ⟨G₂, hG₂, m₂, b₂⟩ := exists_mono₄ (hg₂.comp t₂)
  refine ⟨fun p ↦ max (G₁ p) (G₂ p), Primrec.nat_max.comp hG₁ hG₂, m₁.max m₂, ?_⟩
  intro n σ p hσ h
  have key (e y : ℕ) (hy : DerivationOf (∅ : Theory ℒₒᵣ) y (insert e ({(⌜σ⌝ : ℕ)} : ℕ)))
      (hy' : y < max (G₁ p) (G₂ p)) (he : NegAxiom n e) :
      ∃ h < max (G₁ p) (G₂ p), ∃ e < max (G₁ p) (G₂ p), NegAxiom n e ∧
        Derivation (∅ : Theory ℒₒᵣ) h ∧ ∀ z ∈ fstIdx h, z = (⌜σ⌝ : ℕ) ∨ z = e := by
    have hm : e ∈ fstIdx y := by rw [hy.1]; simp
    refine ⟨y, hy', e, ((lt_of_mem hm).trans_le (nle (fstIdx_le_self y))).trans hy', he, hy.2, ?_⟩
    intro z hz
    rw [hy.1, mem_bitInsert_iff, mem_singleton_iff] at hz
    exact hz.symm
  have em (h : σ ∈ 𝗣𝗔⁻ ∨ TruePi σ) :
      ∃ h < max (G₁ p) (G₂ p), ∃ e < max (G₁ p) (G₂ p), NegAxiom n e ∧
        Derivation (∅ : Theory ℒₒᵣ) h ∧ ∀ z ∈ fstIdx h, z = (⌜σ⌝ : ℕ) ∨ z = e := by
    obtain ⟨y, hy, hd⟩ := H₁ ⌜σ⌝ (Sentence.quote_isSemiformula₀ σ)
    exact key _ y hd (hy.trans_le ((b₁ _ 0 0 0 p hσ (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _)).trans (le_max_left _ _))) (.inl ⟨σ, h, rfl⟩)
  rcases h with h | h
  · have hq : (⌜σ⌝ : ℕ) ∈ (𝗜𝚺n).Δ₁Class := Δ₁Class.mem_iff.mpr h
    rcases InductionOnPrenexHierarchy.mem_Δ₁Class_iff.mp hq with h | h
    · exact em (.inl (Δ₁Class.mem_iff.mp h))
    · obtain ⟨m, hm, Z, hZ, hM, hI⟩ := exists_indMatrix h
      obtain ⟨y, hy, hd⟩ := H₂ _ m Z hI
      exact key _ y hd (hy.trans_le ((b₂ _ m Z 0 p hσ ((nle hm).trans hσ) ((nle hZ).trans hσ)
        (Nat.zero_le _)).trans (le_max_right _ _))) (.inr ⟨m, Z, hM, rfl⟩)
  · exact em (.inr h)

/-- Main step. The bound `G` does not depend on `n`. -/
theorem exists_pure_bound : ∃ G : ℕ → ℕ, Primrec G ∧ Monotone G ∧
    ∀ (n : ℕ) (T : ArithmeticTheory) [T.Δ₁], (∀ σ ∈ T, σ ∈ 𝗜𝚺n ∨ TruePi σ) →
      ∀ p : ℕ, Derivation T p → ∃ y < G p, ∃ a : ℕ, (∀ e ∈ a, NegAxiom n e) ∧
        CutFreeDerivation (∅ : Theory ℒₒᵣ) y ∧ HasAtomicAxioms y ∧ fstIdx y = fstIdx p ∪ a := by
  obtain ⟨R, hR, mR, H⟩ := exists_replacement_bound
  obtain ⟨g, hg, Hg⟩ := exists_primrec_pure
  obtain ⟨G, hG, mG, bG⟩ := exists_mono₄ hg
  let B : ℕ → ℕ := fun p ↦ 2 ^ (p + 1 + R p)
  have hB : Primrec B := (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (.const 2)
    (Primrec.nat_add.comp .succ hR)
  have mB : Monotone B := fun x y h ↦
    Nat.pow_le_pow_right (by norm_num) (by have := mR h; omega)
  refine ⟨fun p ↦ G (B p), hG.comp hB, mG.comp mB, ?_⟩
  intro n T _ hT p hp
  obtain ⟨c, hcb, hc⟩ := exists_code (p + 1) (fun x ↦ Derivation T x)
  obtain ⟨w, hwb, hw⟩ := exists_code (R p) (fun x ↦ Derivation (∅ : Theory ℒₒᵣ) x)
  obtain ⟨a, hab, ha⟩ := exists_code (R p) (fun x ↦ NegAxiom n x)
  have le₁ : 2 ^ (p + 1) ≤ B p := Nat.pow_le_pow_right (by norm_num) (by omega)
  have le₂ : 2 ^ R p ≤ B p := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpc : p ∈ c := (hc p).mpr ⟨by omega, hp⟩
  have hpB : p ≤ B p := (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hs : ∀ e ∈ a, (ℒₒᵣ).IsSentence e := fun e he ↦ ((ha e).mp he).2.isSentence
  have htr : Trace c w a := by
    refine ⟨fun e he ↦ (hs e he).isSemiformula, mem_ext fun y ↦ ?_, fun x hx ↦ ?_⟩
    · rw [mem_setShift_iff]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ by rwa [hy, (hs x hx).shift_eq], fun hy ↦
        ⟨y, hy, ((hs y hy).shift_eq).symm⟩⟩
    obtain ⟨hxp, hx⟩ := (hc x).mp hx
    have sub {y : ℕ} (hy : y < x) (h : Derivation T y) : y ∈ c := (hc y).mpr ⟨by omega, h⟩
    obtain ⟨hsx, D⟩ := hx.case
    rcases D with (h | h | ⟨s, p, q, dp, dq, rfl, hpq, hp, hq⟩ | ⟨s, p, q, d, rfl, hpq, h⟩ |
        ⟨s, p, d, rfl, hp, h⟩ | ⟨s, p, t, d, rfl, hp, ht, h⟩ |
        ⟨s, d, rfl, h, hC⟩ | ⟨s, d, rfl, h, hC⟩ | ⟨s, p, d₁, d₂, rfl, h₁, h₂⟩ | ⟨s, q, rfl, hq, hqT⟩)
    · left; refine ⟨hsx, ?_⟩; disj 1; exact h
    · left; refine ⟨hsx, ?_⟩; disj 2; exact h
    · left; refine ⟨hsx, ?_⟩; disj 3
      exact ⟨s, p, q, dp, dq, rfl, hpq, ⟨hp.1, sub (dp_lt_andIntro _ _ _ _ _) hp.2⟩,
        ⟨hq.1, sub (dq_lt_andIntro _ _ _ _ _) hq.2⟩⟩
    · left; refine ⟨hsx, ?_⟩; disj 4
      exact ⟨s, p, q, d, rfl, hpq, h.1, sub (d_lt_orIntro _ _ _ _) h.2⟩
    · left; refine ⟨hsx, ?_⟩; disj 5
      exact ⟨s, p, d, rfl, hp, h.1, sub (s_lt_allIntro _ _ _) h.2⟩
    · left; refine ⟨hsx, ?_⟩; disj 6
      exact ⟨s, p, t, d, rfl, hp, ht, h.1, sub (d_lt_exsIntro _ _ _ _) h.2⟩
    · left; refine ⟨hsx, ?_⟩; disj 7
      exact ⟨s, d, rfl, h, sub (d_lt_wkRule _ _) hC⟩
    · left; refine ⟨hsx, ?_⟩; disj 8
      exact ⟨s, d, rfl, h, sub (d_lt_shiftRule _ _) hC⟩
    · left; refine ⟨hsx, ?_⟩; disj 9
      exact ⟨s, p, d₁, d₂, rfl, ⟨h₁.1, sub (d₁_lt_cutRule _ _ _ _) h₁.2⟩,
        ⟨h₂.1, sub (d₂_lt_cutRule _ _ _ _) h₂.2⟩⟩
    · right
      rw [fstIdx_axm] at hsx
      obtain ⟨φ, rfl⟩ := IsSemiformula.sound (hsx q hq)
      obtain ⟨σ, hσ, rfl⟩ := Δ₁Class.mem_iff_s.mp hqT
      have hlt := p_lt_axm s (⌜(σ : ArithmeticProposition)⌝ : ℕ)
      obtain ⟨h, hh, e, he, hne, hd, hsub⟩ := H n σ p (by
        rw [Sentence.quote_def]; omega) (hT σ hσ)
      refine ⟨s, seq_lt_axm _ _, _, hlt, rfl, hsx, hq, h, (hw h).mpr ⟨hh, hd⟩, hd, fun z hz ↦ ?_⟩
      rcases hsub z hz with rfl | rfl
      · exact .inl rfl
      · exact .inr ((ha _).mpr ⟨he, hne⟩)
  obtain ⟨y, hy, h₁, h₂, h₃⟩ := Hg c w a p htr hpc
  exact ⟨y, hy.trans_le (bG c w a p _ (hcb.le.trans le₁) (hwb.le.trans le₂) (hab.le.trans le₂) hpB),
    a, fun e he ↦ ((ha e).mp he).2, h₁, h₂, h₃⟩

end Uniform
end FFL.FirstOrder.Arithmetic.Bootstrapping
