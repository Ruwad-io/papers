import AlphaCentauri.FirstOrder.Arithmetic.ProvablyTotal.Growth
/-! A primitive recursive bound for a uniformly total Σ₁ relation.
Adapted from the private lemma `exists_primrec_bound` of AlphaCentauri
(FormalizedFormalLogic, Apache License 2.0). -/
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Arithmetic
open ArithmeticTheory Bounding.HierarchySymbol Rewriting LKI LKI.Canonical
variable {k : ℕ}

private theorem bound_strict {φ : 𝚺ᴬ₁.Semisentence (k + 1)}
    (hφ : ℬ[<, ℒₒᵣ].PrenexBlock 𝚺 φ.val) (h : 𝗜𝚺₁ ⊢ totality φ) :
    ∃ g : List ℕ → ℕ → ℕ, Primrec₂ g ∧ ∀ v : Fin k → ℕ,
      ∃ y < g (List.ofFn v) 0, φ.val.Evalb (y :> v) := by
  obtain ⟨d, hd⟩ := Classical.choice (nonempty_anchored_instance_of_provable_totality h)
  obtain ⟨g, hg, H⟩ := exists_witnesses d hd
    (by simpa using Or.inl (prenexBlock_embSubsts_exs hφ))
  refine ⟨g, hg, fun v ↦ ?_⟩
  obtain ⟨χ, hχ, -, hbnd⟩ := H (List.ofFn v) 0 fun ψ hψ hn ↦ by
    rw [Multiset.mem_singleton.mp hψ] at hn
    exact absurd (prenexBlock_embSubsts_exs hφ) hn
  rw [Multiset.mem_singleton.mp hχ, evalBound_rew] at hbnd
  have hb : ∃ y < g (List.ofFn v) 0, EvalBound (y :> v) Empty.elim (g (List.ofFn v) 0) φ.val := by
    simpa [Function.comp_def, Empty.eq_elim] using hbnd
  obtain ⟨y, hy, hby⟩ := hb
  exact ⟨y, hy, eval_of_evalBound hby⟩

/-- If a Σ₁ relation has a witness in every model of `𝗜𝚺₁`, the witness in ℕ has a
primitive recursive bound. -/
theorem exists_primrec_bound_of_models (φ : 𝚺ᴬ₁.Semisentence (k + 1))
    (H : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin k → V),
      ∃ y, φ.val.Evalb (y :> v)) :
    ∃ g : List ℕ → ℕ, Primrec g ∧ ∀ v : Fin k → ℕ,
      ∃ y < g (List.ofFn v), φ.val.Evalb (y :> v) := by
  have : 𝗕𝚺₁ ⪯ 𝗜𝚺₁ := BSigma_weakerThan_ISigma
  obtain ⟨ψ, hprov⟩ := exists_prenex_of_hierarchy 𝗜𝚺₁ φ.sigma_prop
  have heval : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁],
      ∀ v : Fin (k + 1) → V, φ.val.Evalb v ↔ ψ.val.Evalb v := fun V _ _ v ↦ by
    have := consequence_iff'.mp (Theory.Proof.sound hprov) V
    simp only [models_iff, Semiformula.eval_allClosure] at this
    simpa using this v
  have htot : 𝗜𝚺₁ ⊢ totality (.mkSigma ψ.val ψ.val_hierarchy) :=
    Arithmetic.complete _ _ fun (V : Type) _ _ ↦ (models_totality _).mpr fun v ↦
      have ⟨y, hy⟩ := H V v
      ⟨y, (heval V (y :> v)).mp hy⟩
  obtain ⟨g, hg, hb⟩ := bound_strict (φ := .mkSigma ψ.val ψ.val_hierarchy)
    ψ.val_prenexHierarchy.prenexBlock htot
  refine ⟨fun l ↦ g l 0, hg.comp .id (.const 0), fun v ↦ ?_⟩
  obtain ⟨y, hy, h⟩ := hb v
  exact ⟨y, hy, (heval ℕ _).mpr h⟩

end FFL.FirstOrder.Arithmetic

/-! Pure logic derivations from a finite trace with a coded set of side axioms. -/
namespace FFL.FirstOrder.Arithmetic.Bootstrapping
open PeanoMinus ISigma0 ISigma1

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Every member of `c` is an inference from members of `c`, or an axiom `q` for which `w`
contains a pure derivation of a subset of `q, a`. -/
def Trace (c w a : V) : Prop :=
  IsFormulaSet ℒₒᵣ a ∧ setShift ℒₒᵣ a = a ∧ ∀ x ∈ c,
    Derivation.Phi (∅ : Theory ℒₒᵣ) {y | y ∈ c} x ∨
    ∃ s < x, ∃ q < x, x = axm s q ∧ IsFormulaSet ℒₒᵣ s ∧ q ∈ s ∧
      ∃ h ∈ w, Derivation (∅ : Theory ℒₒᵣ) h ∧ ∀ z ∈ fstIdx h, z = q ∨ z ∈ a

noncomputable def traceDef : 𝚷ᴬ₁.Semisentence 3 := .mkPi
  “c w a. !(isFormulaSet ℒₒᵣ).pi a ∧ (∀ t, !(setShiftGraph ℒₒᵣ) t a → t = a) ∧ ∀ x ∈' c,
    !(Derivation.blueprint (∅ : Theory ℒₒᵣ)).core.pi x c ∨
    ∃ s < x, ∃ q < x, !axmGraph x s q ∧ !(isFormulaSet ℒₒᵣ).pi s ∧ q ∈ s ∧
      ∃ h ∈' w, !(derivation (∅ : Theory ℒₒᵣ)).pi h ∧ ∀ t, !fstIdxDef t h → ∀ z ∈' t, z = q ∨ z ∈ a”

lemma trace_iff (v : Fin 3 → V) : traceDef.val.Evalb v ↔ Trace (v 0) (v 1) (v 2) := by
  have h := fun x c : V ↦ (Derivation.Phi_definable (V := V) (∅ : Theory ℒₒᵣ)).proper.iff' ![x, c]
  have h' := fun x c : V ↦ (Derivation.Phi_definable (V := V) (∅ : Theory ℒₒᵣ)).iff (v := ![x, c])
  simp [traceDef, Trace, eq_comm, h, h']

theorem Trace.derivable {c w a : V} (h : Trace c w a) :
    ∀ x ∈ c, Derivable (∅ : Theory ℒₒᵣ) (fstIdx x ∪ a) := by
  obtain ⟨ha, hsa, hc⟩ := h
  have insert_union (x s : V) : insert x s ∪ a = insert x (s ∪ a) :=
    mem_ext fun z ↦ by grind [mem_cup_iff, mem_bitInsert_iff]
  intro x
  induction x using ISigma1.sigma1_order_induction with
  | hP => definability
  | ind x ih =>
    intro hx
    rcases hc x hx with ⟨hs, H⟩ | ⟨s, -, q, -, rfl, hs, hq, h, -, hh, hsub⟩
    · rcases H with (⟨s, p, rfl, hp, hnp⟩ | ⟨s, rfl, hv⟩ |
        ⟨s, p, q, dp, dq, rfl, hpq, ⟨hp, hpC⟩, ⟨hq, hqC⟩⟩ | ⟨s, p, q, d, rfl, hpq, h, hC⟩ |
        ⟨s, p, d, rfl, hp, h, hC⟩ | ⟨s, p, t, d, rfl, hp, ht, h, hC⟩ |
        ⟨s, d, rfl, h, hC⟩ | ⟨s, d, rfl, h, hC⟩ |
        ⟨s, p, d₁, d₂, rfl, ⟨h₁, hC₁⟩, ⟨h₂, hC₂⟩⟩ | ⟨s, p, rfl, -, hT⟩)
      · rw [fstIdx_axL] at hs ⊢
        exact Derivable.em (by simp [hs, ha]) p (by simp [hp]) (by simp [hnp])
      · rw [fstIdx_verumIntro] at hs ⊢
        exact Derivable.verum (by simp [hs, ha]) (by simp [hv])
      · have h₁ := ih dp (dp_lt_andIntro _ _ _ _ _) hpC
        have h₂ := ih dq (dq_lt_andIntro _ _ _ _ _) hqC
        rw [hp, insert_union] at h₁
        rw [hq, insert_union] at h₂
        rw [fstIdx_andIntro]
        exact Derivable.and_m (mem_cup_iff.mpr <| Or.inl hpq) h₁ h₂
      · have h₁ := ih d (d_lt_orIntro _ _ _ _) hC
        rw [h, insert_union, insert_union] at h₁
        rw [fstIdx_orIntro]
        exact Derivable.or_m (mem_cup_iff.mpr <| Or.inl hpq) h₁
      · have h₁ := ih d (s_lt_allIntro _ _ _) hC
        rw [h, insert_union, ← hsa, ← mem_setShift_union] at h₁
        rw [fstIdx_allIntro]
        exact Derivable.all_m (mem_cup_iff.mpr <| Or.inl hp) h₁
      · have h₁ := ih d (d_lt_exsIntro _ _ _ _) hC
        rw [h, insert_union] at h₁
        rw [fstIdx_exsIntro]
        exact Derivable.ex_m (mem_cup_iff.mpr <| Or.inl hp) ht h₁
      · have h₁ := ih d (d_lt_wkRule _ _) hC
        rw [fstIdx_wkRule] at hs ⊢
        apply Derivable.wk (by simp [hs, ha]) _ h₁
        intro x hx
        rcases mem_cup_iff.mp hx with hx | hx
        · exact mem_cup_iff.mpr <| Or.inl <| h hx
        · exact mem_cup_iff.mpr <| Or.inr hx
      · subst h
        have h₁ := (ih d (d_lt_shiftRule _ _) hC).shift
        rwa [mem_setShift_union, hsa, ← fstIdx_shiftRule (setShift ℒₒᵣ (fstIdx d)) d] at h₁
      · have h₃ := ih d₁ (d₁_lt_cutRule _ _ _ _) hC₁
        have h₄ := ih d₂ (d₂_lt_cutRule _ _ _ _) hC₂
        rw [h₁, insert_union] at h₃
        rw [h₂, insert_union] at h₄
        rw [fstIdx_cutRule]
        exact Derivable.cut p h₃ h₄
      · exact absurd hT (not_mem_empty_Δ₁Class p)
    · rw [fstIdx_axm]
      apply Derivable.wk (by simp [hs, ha]) _ ⟨h, rfl, hh⟩
      intro z hz
      rcases hsub z hz with rfl | hz
      · exact mem_cup_iff.mpr <| Or.inl hq
      · exact mem_cup_iff.mpr <| Or.inr hz

/-- A closed set of cut-free derivations whose identity axioms are literals. -/
def Closed (e : V) : Prop :=
  ∀ x ∈ e, CutFreeDerivation.Phi (∅ : Theory ℒₒᵣ) {y | y ∈ e} x ∧
    ∀ s < x, ∀ p < x, x = axL s p → fstIdx p = 0 ∨ fstIdx p = 1

noncomputable def closedDef : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “e. ∀ x ∈' e, !(CutFreeDerivation.blueprint (∅ : Theory ℒₒᵣ)).core.sigma x e ∧
    ∀ s < x, ∀ p < x, !axLGraph x s p → !fstIdxDef 0 p ∨ !fstIdxDef 1 p”

lemma closed_iff (v : Fin 1 → V) : closedDef.val.Evalb v ↔ Closed (v 0) := by
  have h' := fun x c : V ↦ (CutFreeDerivation.Phi_definable (V := V) (∅ : Theory ℒₒᵣ)).iff (v := ![x, c])
  simp [closedDef, Closed, eq_comm, Bounding.HierarchySymbol.Semiformula.val_sigma, h']

theorem Closed.sound {e : V} (h : Closed e) :
    ∀ x ∈ e, CutFreeDerivation (∅ : Theory ℒₒᵣ) x ∧ HasAtomicAxioms x := by
  intro x
  induction x using ISigma1.sigma1_order_induction with
  | hP => definability
  | ind x ih =>
    intro hx
    obtain ⟨⟨hs, H⟩, hat⟩ := h x hx
    rcases H with (⟨s, p, rfl, hp, hnp⟩ | ⟨s, rfl, hv⟩ |
        ⟨s, p, q, dp, dq, rfl, hpq, ⟨hp, hpC⟩, ⟨hq, hqC⟩⟩ | ⟨s, p, q, d, rfl, hpq, h, hC⟩ |
        ⟨s, p, d, rfl, hp, h, hC⟩ | ⟨s, p, t, d, rfl, hp, ht, h, hC⟩ |
        ⟨s, d, rfl, h, hC⟩ | ⟨s, d, rfl, h, hC⟩ | ⟨s, p, rfl, -, hT⟩)
    · have := hat s (seq_lt_axL _ _) p (arity_lt_axL _ _) rfl
      exact ⟨.mk ⟨hs, by disj 1; exact ⟨s, p, rfl, hp, hnp⟩⟩, HasAtomicAxioms.axL_iff.mpr this⟩
    · exact ⟨.mk ⟨hs, by disj 2; exact ⟨s, rfl, hv⟩⟩, by simp⟩
    · have h₁ := ih dp (dp_lt_andIntro _ _ _ _ _) hpC
      have h₂ := ih dq (dq_lt_andIntro _ _ _ _ _) hqC
      exact ⟨.mk ⟨hs, by disj 3; exact ⟨s, p, q, dp, dq, rfl, hpq, ⟨hp, h₁.1⟩, ⟨hq, h₂.1⟩⟩⟩,
        HasAtomicAxioms.andIntro_iff.mpr ⟨h₁.2, h₂.2⟩⟩
    · have h₁ := ih d (d_lt_orIntro _ _ _ _) hC
      exact ⟨.mk ⟨hs, by disj 4; exact ⟨s, p, q, d, rfl, hpq, h, h₁.1⟩⟩,
        HasAtomicAxioms.orIntro_iff.mpr h₁.2⟩
    · have h₁ := ih d (s_lt_allIntro _ _ _) hC
      exact ⟨.mk ⟨hs, by disj 5; exact ⟨s, p, d, rfl, hp, h, h₁.1⟩⟩,
        HasAtomicAxioms.allIntro_iff.mpr h₁.2⟩
    · have h₁ := ih d (d_lt_exsIntro _ _ _ _) hC
      exact ⟨.mk ⟨hs, by disj 6; exact ⟨s, p, t, d, rfl, hp, ht, h, h₁.1⟩⟩,
        HasAtomicAxioms.exsIntro_iff.mpr h₁.2⟩
    · have h₁ := ih d (d_lt_wkRule _ _) hC
      exact ⟨.mk ⟨hs, by disj 7; exact ⟨s, d, rfl, h, h₁.1⟩⟩, HasAtomicAxioms.wkRule_iff.mpr h₁.2⟩
    · have h₁ := ih d (d_lt_shiftRule _ _) hC
      exact ⟨.mk ⟨hs, by disj 8; exact ⟨s, d, rfl, h, h₁.1⟩⟩,
        HasAtomicAxioms.shiftRule_iff.mpr h₁.2⟩
    · exact absurd hT (not_mem_empty_Δ₁Class p)

theorem exists_closed {d : V} (hd : CutFreeDerivation (∅ : Theory ℒₒᵣ) d)
    (ha : HasAtomicAxioms d) : ∃ e : V, d ∈ e ∧ Closed e := by
  obtain ⟨e, hexp, he⟩ := finset_comprehension₁ (Γ := 𝚺) (P := fun x : V ↦
    x ≤ d ∧ CutFreeDerivation (∅ : Theory ℒₒᵣ) x ∧ HasAtomicAxioms x) (by definability) (d + 1)
  have hmem : ∀ x ≤ d, CutFreeDerivation (∅ : Theory ℒₒᵣ) x → HasAtomicAxioms x → x ∈ e :=
    fun x hx h h' ↦ (he x (lt_succ_iff_le.mpr hx)).mpr ⟨hx, h, h'⟩
  have lt_of_mem_bound {x : V} (hx : x ∈ e) : x < d + 1 :=
    exp_monotone.mp (lt_of_le_of_lt (exp_le_of_mem hx) hexp)
  refine ⟨e, hmem d le_rfl hd ha, fun x hx ↦ ?_⟩
  obtain ⟨hxd, hcf, hat⟩ := (he x (lt_of_mem_bound hx)).mp hx
  have sub {y : V} (hy : y < x) (h : CutFreeDerivation (∅ : Theory ℒₒᵣ) y)
      (h' : HasAtomicAxioms y) : y ∈ e := hmem y (hy.le.trans hxd) h h'
  constructor
  · obtain ⟨hs, H⟩ := hcf.case
    refine ⟨hs, ?_⟩
    rcases H with (h | h | ⟨s, p, q, dp, dq, rfl, hpq, hp, hq⟩ | ⟨s, p, q, d, rfl, hpq, h⟩ |
        ⟨s, p, d, rfl, hp, h⟩ | ⟨s, p, t, d, rfl, hp, ht, h⟩ |
        ⟨s, d, rfl, h, hC⟩ | ⟨s, d, rfl, h, hC⟩ | h)
    · disj 1; exact h
    · disj 2; exact h
    · have hat := HasAtomicAxioms.andIntro_iff.mp hat
      disj 3
      exact ⟨s, p, q, dp, dq, rfl, hpq, ⟨hp.1, sub (dp_lt_andIntro _ _ _ _ _) hp.2 hat.1⟩,
        ⟨hq.1, sub (dq_lt_andIntro _ _ _ _ _) hq.2 hat.2⟩⟩
    · disj 4
      exact ⟨s, p, q, d, rfl, hpq, h.1,
        sub (d_lt_orIntro _ _ _ _) h.2 (HasAtomicAxioms.orIntro_iff.mp hat)⟩
    · disj 5
      exact ⟨s, p, d, rfl, hp, h.1,
        sub (s_lt_allIntro _ _ _) h.2 (HasAtomicAxioms.allIntro_iff.mp hat)⟩
    · disj 6
      exact ⟨s, p, t, d, rfl, hp, ht, h.1,
        sub (d_lt_exsIntro _ _ _ _) h.2 (HasAtomicAxioms.exsIntro_iff.mp hat)⟩
    · disj 7
      exact ⟨s, d, rfl, h, sub (d_lt_wkRule _ _) hC (HasAtomicAxioms.wkRule_iff.mp hat)⟩
    · disj 8
      exact ⟨s, d, rfl, h, sub (d_lt_shiftRule _ _) hC (HasAtomicAxioms.shiftRule_iff.mp hat)⟩
    · disj 9; exact h
  · rintro s - p - rfl
    exact HasAtomicAxioms.axL_iff.mp hat

/-- The relation bounded by Parsons' theorem. -/
noncomputable def pureDef : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “y c w a d. !traceDef c w a → d ∈ c →
    ∃ e, y ∈ e ∧ !closedDef e ∧ ∃ s, !fstIdxDef s d ∧ ∃ t, !fstIdxDef t y ∧ !unionDef t s a”

lemma pure_iff (v : Fin 5 → V) : pureDef.val.Evalb v ↔
    (Trace (v 1) (v 2) (v 3) → v 4 ∈ v 1 → ∃ e : V, v 0 ∈ e ∧ Closed e ∧
      fstIdx (v 0) = fstIdx (v 4) ∪ v 3) := by
  have h₁ := fun a b c : V ↦ trace_iff ![a, b, c]
  have h₂ := fun a : V ↦ closed_iff ![a]
  simp [pureDef, h₁, h₂]

theorem Trace.exists_pure {c w a d : V} (h : Trace c w a) (hd : d ∈ c) :
    ∃ y e : V, y ∈ e ∧ Closed e ∧ fstIdx y = fstIdx d ∪ a := by
  obtain ⟨y, hy, hat⟩ := ((h.derivable d hd).cutFree).atomicCutFreeDerivable
  obtain ⟨e, he, hc⟩ := exists_closed hy.2 hat
  exact ⟨y, e, he, hc, hy.1⟩

/-- Uniform bound: a finite trace turns into an atomic cut-free derivation of primitive
recursive size. No rank of induction occurs here. -/
theorem exists_primrec_pure : ∃ g : List ℕ → ℕ, Primrec g ∧ ∀ c w a d : ℕ,
    Trace c w a → d ∈ c → ∃ y < g [c, w, a, d],
      CutFreeDerivation (∅ : Theory ℒₒᵣ) y ∧ HasAtomicAxioms y ∧ fstIdx y = fstIdx d ∪ a := by
  obtain ⟨g, hg, H⟩ := exists_primrec_bound_of_models pureDef fun V _ _ v ↦ by
    by_cases h : Trace (v 0) (v 1) (v 2) ∧ v 3 ∈ v 0
    · obtain ⟨y, e, he⟩ := Trace.exists_pure h.1 h.2
      exact ⟨y, (pure_iff _).mpr fun _ _ ↦ ⟨e, he⟩⟩
    · exact ⟨0, (pure_iff _).mpr fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ h⟩
  refine ⟨g, hg, fun c w a d hc hd ↦ ?_⟩
  obtain ⟨y, hy, h⟩ := H ![c, w, a, d]
  obtain ⟨e, hye, he, hs⟩ := (pure_iff _).mp h hc hd
  exact ⟨y, by simpa using hy, (he.sound y hye).1, (he.sound y hye).2, hs⟩

end FFL.FirstOrder.Arithmetic.Bootstrapping
