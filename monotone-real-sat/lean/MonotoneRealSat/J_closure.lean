import Mathlib

/-!
# Article J — `thm:closure`, `lem:invariant`, `lem:graphbound`, cœur de `thm:amplitude`

Circuits en ligne droite (`List MGate`) à portes monotones arbitraires `ℝ^k → ℝ` (circuits réels
monotones). Mesure uniforme sur `2^U` (p = 1/2).
* `gate_step`, `invariant` (`lem:invariant`), `closure_a`, `closure_b`, `closure_b_add`,
  `closure_b_rand` (`thm:closure` (a), (b), variante randomisée) : preuves complètes, la borne de
  tournesol robuste étant une hypothèse explicite `SFBound ε β` (aucun axiome).
* `CKRHalf U B` : énoncé de `lem:sunflower` (Cavalar–Koucký–Rossman, résultat extérieur) pour p = 1/2,
  hypothèse explicite ; `sfbound_of_ckr` en déduit `SFBound`.
* `graphbound` (`lem:graphbound`) : complet sous `CKRHalf`.
* `amplitude_blocks` : borne inférieure de `thm:amplitude` pour un OU de blocs Reed–Solomon, sous
  `CKRHalf` ; écart : l'encodage 3-CNF (`lem:template`) et le choix final de `q, h` ne sont pas formalisés.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace MonotoneRealSat

open Finset Matrix

section closure

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- `Pr[Y ∈ A]` for `Y` uniform on `2^U`. -/
noncomputable def unif (A : Finset (Finset U)) : ℝ := (A.card : ℝ) / 2 ^ Fintype.card U

lemma unif_nonneg (A : Finset (Finset U)) : 0 ≤ unif A := by unfold unif; positivity

lemma unif_mono {A B : Finset (Finset U)} (h : A ⊆ B) : unif A ≤ unif B := by
  unfold unif; gcongr

lemma unif_union_le (A B : Finset (Finset U)) : unif (A ∪ B) ≤ unif A + unif B := by
  unfold unif; rw [← add_div]; gcongr; exact_mod_cast card_union_le A B

lemma unif_univ : unif (univ : Finset (Finset U)) = 1 := by
  unfold unif; rw [card_univ, Fintype.card_finset]; push_cast
  exact div_self (by positivity)

lemma unif_filter_add_not (p : Finset U → Prop) [DecidablePred p] :
    unif (univ.filter p) + unif (univ.filter (fun y => ¬ p y)) = 1 := by
  rw [← unif_univ (U := U)]; unfold unif; rw [← add_div]; congr 1
  exact_mod_cast (card_filter_add_card_filter_not (s := (univ : Finset (Finset U))) p)

/-- `Pr[∃ S ∈ A, S ⊆ Y ∪ D]`. -/
noncomputable def hitProb (A : Finset (Finset U)) (D : Finset U) : ℝ :=
  unif (univ.filter (fun W => ∃ S ∈ A, S ⊆ W ∪ D))

lemma hitProb_mono {A B : Finset (Finset U)} (h : A ⊆ B) (D : Finset U) :
    hitProb A D ≤ hitProb B D := by
  unfold hitProb; apply unif_mono; intro W; simp only [mem_filter, mem_univ, true_and]
  rintro ⟨S, hS, h'⟩; exact ⟨S, h hS, h'⟩

/-- `(1/2, ε)`-robust sunflower with at least two members: `K = ⋂ R ∉ R` and
`Pr[∃ S ∈ R, S ⊆ Y ∪ K] > 1 - ε` (`Y` uniform, i.e. `W_{1/2}`). -/
def RobustSF (ε : ℝ) (R : Finset (Finset U)) : Prop :=
  2 ≤ R.card ∧ R.inf id ∉ R ∧ 1 - ε < hitProb R (R.inf id)

/-- The sets of size at most `R`. -/
def small (R : ℕ) : Finset (Finset U) := univ.filter (fun D => D.card ≤ R)

lemma card_small (R : ℕ) :
    (small (U := U) R).card = ∑ j ∈ range (R + 1), (Fintype.card U).choose j := by
  have : small (U := U) R = (range (R + 1)).biUnion (fun j => powersetCard j univ) := by
    ext D; simp [small, mem_powersetCard, Nat.lt_succ_iff]
  rw [this, card_biUnion]
  · simp [card_powersetCard]
  · intro i _ j _ hij; rw [Function.onFun, disjoint_left]
    intro D h1 h2; rw [mem_powersetCard] at h1 h2; exact hij (h1.2.symm.trans h2.2)

/-- A family is saturated: no small `D ∉ A` has `Pr[∃ S ∈ A, S ⊆ Y ∪ D] > 1 - ε`. -/
def Saturated (ε : ℝ) (R : ℕ) (A : Finset (Finset U)) : Prop :=
  ∀ D : Finset U, D.card ≤ R → D ∉ A → hitProb A D ≤ 1 - ε

/-- Every member of `A` contained in a non-exceptional `y` certifies `G y ≥ v`. -/
def Good (G : Finset U → ℝ) (v : ℝ) (A Ex : Finset (Finset U)) : Prop :=
  ∀ S ∈ A, ∀ y, y ∉ Ex → S ⊆ y → v ≤ G y

/-- Bookkeeping of the procedure: `Ex ⊇ Exc` the exceptional set, `I ⊆ A` the secondary
insertions (small sets), exceptional mass added `≤ ε |I|`. -/
def Book (ε : ℝ) (R : ℕ) (Exc A Ex I : Finset (Finset U)) : Prop :=
  Exc ⊆ Ex ∧ I ⊆ A ∧ I ⊆ small R ∧ unif (Ex \ Exc) ≤ ε * I.card

/-- Saturation by secondary insertions. -/
lemma saturate (ε : ℝ) (R : ℕ) (G : Finset U → ℝ) (v : ℝ) (Exc : Finset (Finset U)) :
    ∀ (k : ℕ) (A Ex I : Finset (Finset U)), (small R \ A).card = k →
      Book ε R Exc A Ex I → Good G v A Ex →
      ∃ A' Ex' I', A ⊆ A' ∧ Ex ⊆ Ex' ∧ Book ε R Exc A' Ex' I' ∧ Good G v A' Ex' ∧
        Saturated ε R A' := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro A Ex I hk hB hG
  by_cases hsat : Saturated ε R A
  · exact ⟨A, Ex, I, subset_rfl, subset_rfl, hB, hG, hsat⟩
  simp only [Saturated, not_forall, not_le] at hsat
  obtain ⟨D, hDc, hDA, hD⟩ := hsat
  set ED : Finset (Finset U) := univ.filter (fun y => D ⊆ y ∧ ¬ ∃ S ∈ A, S ⊆ y)
  have hED : unif ED ≤ ε := by
    have h1 : ED ⊆ univ.filter (fun W => ¬ ∃ S ∈ A, S ⊆ W ∪ D) := by
      intro y; simp only [ED, mem_filter, mem_univ, true_and]
      rintro ⟨hDy, hno⟩; rwa [union_eq_left.mpr hDy]
    have h2 := unif_filter_add_not (U := U) (fun W => ∃ S ∈ A, S ⊆ W ∪ D)
    have := unif_mono h1
    unfold hitProb at hD
    linarith
  obtain ⟨hExc, hIA, hIs, hmass⟩ := hB
  have hDI : D ∉ I := fun h => hDA (hIA h)
  have hlt : (small R \ insert D A).card < k := by
    rw [← hk]; apply card_lt_card
    refine ⟨sdiff_subset_sdiff subset_rfl (subset_insert _ _), ?_⟩
    intro h
    have : D ∈ small R \ A := by simp [small, hDc, hDA]
    have := h this; simp at this
  obtain ⟨A', Ex', I', h1, h2, h3, h4, h5⟩ := ih _ hlt (insert D A) (Ex ∪ ED) (insert D I) rfl
    ⟨hExc.trans subset_union_left, insert_subset_insert _ hIA,
      insert_subset (by simp [small, hDc]) hIs, by
        rw [card_insert_of_notMem hDI]; push_cast
        calc unif ((Ex ∪ ED) \ Exc) ≤ unif ((Ex \ Exc) ∪ ED) := by
              apply unif_mono; intro y; simp only [mem_sdiff, mem_union]; tauto
          _ ≤ unif (Ex \ Exc) + unif ED := unif_union_le _ _
          _ ≤ ε * I.card + ε := add_le_add hmass hED
          _ = ε * (I.card + 1) := by ring⟩
    (by
      intro S hS y hy hSy
      rcases mem_insert.mp hS with rfl | hS
      · have hyED : y ∉ ED := fun h => hy (mem_union_right _ h)
        simp only [ED, mem_filter, mem_univ, true_and, not_and, not_not] at hyED
        obtain ⟨S', hS', hS'y⟩ := hyED hSy
        exact hG S' hS' y (fun h => hy (mem_union_left _ h)) hS'y
      · exact hG S hS y (fun h => hy (mem_union_left _ h)) hSy)
  exact ⟨A', Ex', I', (subset_insert _ _).trans h1, subset_union_left.trans h2, h3, h4, h5⟩

/-- Processing the active positives in order of decreasing value. -/
lemma process (ε : ℝ) (R : ℕ) (G : Finset U → ℝ) (T : Finset U → Finset U)
    (Exc : Finset (Finset U)) :
    ∀ xs : List (Finset U), xs.Nodup → xs.Pairwise (fun a b => G b ≤ G a) →
      (∀ x ∈ xs, ∀ y, y ∉ Exc → T x ⊆ y → G x ≤ G y) →
      ∀ (A Ex I : Finset (Finset U)) (v : ℝ), Book ε R Exc A Ex I → Good G v A Ex →
        (∀ x ∈ xs, G x ≤ v) →
      ∃ (A' Ex' I' : Finset (Finset U)) (S : Finset U → Finset U)
        (F : Finset U → Finset (Finset U)),
        A ⊆ A' ∧ Ex ⊆ Ex' ∧ Book ε R Exc A' Ex' I' ∧
        (∀ x ∈ xs, A ⊆ F x ∧ F x ⊆ A' ∧ Saturated ε R (F x) ∧ S x ∈ F x ∧ S x ⊆ T x ∧
          (∀ S' ∈ F x, S' ⊆ T x → (S x).card ≤ S'.card) ∧
          (∀ y, y ∉ Ex' → S x ⊆ y → G x ≤ G y)) ∧
        (∀ x ∈ xs, ∀ x' ∈ xs, F x ⊆ F x' ∨ F x' ⊆ F x) := by
  intro xs
  induction xs with
  | nil =>
    intro _ _ _ A Ex I v hB _ _
    exact ⟨A, Ex, I, fun _ => ∅, fun _ => ∅, subset_rfl, subset_rfl, hB, by simp, by simp⟩
  | cons x rest ih =>
    intro hnd hpw hP A Ex I v hB hG hv
    have hxr : x ∉ rest := (List.nodup_cons.mp hnd).1
    have hnd' := (List.nodup_cons.mp hnd).2
    have hpw' := (List.pairwise_cons.mp hpw).2
    have hrx : ∀ x' ∈ rest, G x' ≤ G x := (List.pairwise_cons.mp hpw).1
    -- insert `T x`
    have hG0 : Good G (G x) (insert (T x) A) Ex := by
      intro S hS y hy hSy
      rcases mem_insert.mp hS with rfl | hS
      · exact hP x (by simp) y (fun h => hy (hB.1 h)) hSy
      · exact (hv x (by simp)).trans (hG S hS y hy hSy)
    have hB0 : Book ε R Exc (insert (T x) A) Ex I :=
      ⟨hB.1, hB.2.1.trans (subset_insert _ _), hB.2.2.1, hB.2.2.2⟩
    obtain ⟨A1, Ex1, I1, hA01, hEx1, hB1, hG1, hsat1⟩ :=
      saturate ε R G (G x) Exc _ _ _ _ rfl hB0 hG0
    -- the certificate of `x`: a member of `A1` of minimum size contained in `T x`
    have hne : (A1.filter (· ⊆ T x)).Nonempty :=
      ⟨T x, mem_filter.mpr ⟨hA01 (mem_insert_self _ _), subset_rfl⟩⟩
    obtain ⟨Sx, hSx, hSxmin⟩ := exists_min_image _ Finset.card hne
    rw [mem_filter] at hSx
    obtain ⟨A', Ex', I', Sr, Fr, hA1', hEx1', hB', hrest, hchain⟩ :=
      ih hnd' hpw' (fun x' hx' => hP x' (by simp [hx'])) A1 Ex1 I1 (G x) hB1 hG1 hrx
    refine ⟨A', Ex', I', Function.update Sr x Sx, Function.update Fr x A1,
      (subset_insert _ _).trans (hA01.trans hA1'), hEx1.trans hEx1', hB', ?_, ?_⟩
    · intro x' hx'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · simp only [Function.update_self]
        refine ⟨(subset_insert _ _).trans hA01, hA1', hsat1, hSx.1, hSx.2,
          fun S' hS' hS'T => hSxmin S' (mem_filter.mpr ⟨hS', hS'T⟩), ?_⟩
        intro y hy hSy
        exact hG1 Sx hSx.1 y (fun h => hy (hEx1' h)) hSy
      · have hne' : x' ≠ x := fun h => hxr (h ▸ hx')
        simp only [Function.update_of_ne hne']
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hrest x' hx'
        exact ⟨((subset_insert _ _).trans hA01).trans h1, h2, h3, h4, h5, h6, h7⟩
    · intro a ha b hb
      have key : ∀ c ∈ rest, A1 ⊆ Fr c := fun c hc => (hrest c hc).1
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · left; exact subset_rfl
      · have hne' : b ≠ a := fun h => hxr (h ▸ hb')
        simp only [Function.update_self, Function.update_of_ne hne']; left; exact key b hb'
      · have hne' : a ≠ b := fun h => hxr (h ▸ ha')
        simp only [Function.update_self, Function.update_of_ne hne']; right; exact key a ha'
      · have h1 : a ≠ x := fun h => hxr (h ▸ ha')
        have h2 : b ≠ x := fun h => hxr (h ▸ hb')
        simp only [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hchain a ha' b hb'

/-- One gate of `lem:invariant`: given the active positives `Act`, the value `G` of the gate,
the sets `T x` (`|T x| ≤ R`) with `y ∉ Exc, T x ⊆ y ⇒ G y ≥ G x`, the procedure produces an
exceptional set `Exc' ⊇ Exc` of added uniform mass `≤ ε · #{D : |D| ≤ R} = η` and certificates
`S x ⊆ T x` satisfying the invariant, whose distinct values contain no robust sunflower. -/
theorem gate_step (ε : ℝ) (hε : 0 ≤ ε) (R : ℕ) (G : Finset U → ℝ) (T : Finset U → Finset U)
    (Exc Act : Finset (Finset U)) (hT : ∀ x ∈ Act, (T x).card ≤ R)
    (hP : ∀ x ∈ Act, ∀ y, y ∉ Exc → T x ⊆ y → G x ≤ G y) :
    ∃ (Exc' : Finset (Finset U)) (S : Finset U → Finset U),
      Exc ⊆ Exc' ∧ unif (Exc' \ Exc) ≤ ε * (small (U := U) R).card ∧
      (∀ x ∈ Act, S x ⊆ T x) ∧ (∀ x ∈ Act, ∀ y, y ∉ Exc' → S x ⊆ y → G x ≤ G y) ∧
      (∀ Rf ⊆ Act.image S, ¬ RobustSF ε Rf) := by
  set r : Finset U → Finset U → Prop := fun a b => G b ≤ G a
  have : Std.Total r := ⟨fun a b => le_total (G b) (G a)⟩
  have : IsTrans (Finset U) r := ⟨fun a b c hab hbc => le_trans hbc hab⟩
  set xs := Act.toList.insertionSort r
  have hmem : ∀ x, x ∈ xs ↔ x ∈ Act := fun x => by simp [xs, List.mem_insertionSort]
  have hnd : xs.Nodup := (List.perm_insertionSort r _).nodup_iff.mpr (nodup_toList Act)
  have hpw : xs.Pairwise r := List.pairwise_insertionSort r _
  obtain ⟨A', Ex', I', S, F, -, -, hB, hxs, hchain⟩ :=
    process ε R G T Exc xs hnd hpw (fun x hx => hP x ((hmem x).mp hx)) ∅ Exc ∅
      (∑ x ∈ Act, |G x|)
      ⟨subset_rfl, subset_rfl, empty_subset _, by simp [unif]⟩ (by intro S hS; simp at hS)
      (fun x hx => (le_abs_self _).trans
        (single_le_sum (f := fun x => |G x|) (fun _ _ => abs_nonneg _) ((hmem x).mp hx)))
  refine ⟨Ex', S, hB.1, ?_, fun x hx => (hxs x ((hmem x).mpr hx)).2.2.2.2.1,
    fun x hx => (hxs x ((hmem x).mpr hx)).2.2.2.2.2.2, ?_⟩
  · refine hB.2.2.2.trans ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hB.2.2.1) hε
  · rintro Rf hRf ⟨h2, hK, hprob⟩
    set X0 := Act.filter (fun x => S x ∈ Rf)
    have hX0 : X0.Nonempty := by
      obtain ⟨S0, hS0⟩ : Rf.Nonempty := card_pos.mp (by omega)
      obtain ⟨x, hxA, rfl⟩ := mem_image.mp (hRf hS0)
      exact ⟨x, mem_filter.mpr ⟨hxA, hS0⟩⟩
    obtain ⟨xm, hxm, hxmax⟩ := exists_max_image X0 (fun x => (F x).card) hX0
    rw [mem_filter] at hxm
    obtain ⟨-, -, hsat, hSF, hST, hmin, -⟩ := hxs xm ((hmem xm).mpr hxm.1)
    have hsub : Rf ⊆ F xm := by
      intro S0 hS0
      obtain ⟨x, hxA, rfl⟩ := mem_image.mp (hRf hS0)
      have hxX : x ∈ X0 := mem_filter.mpr ⟨hxA, hS0⟩
      have hSx := (hxs x ((hmem x).mpr hxA)).2.2.2.1
      rcases hchain x ((hmem x).mpr hxA) xm ((hmem xm).mpr hxm.1) with h | h
      · exact h hSx
      · have : F xm = F x := eq_of_subset_of_card_le h (hxmax x hxX)
        exact this ▸ hSx
    set K := Rf.inf id
    have hKS : K ⊆ S xm := inf_le (f := id) hxm.2
    have hKc : K.card ≤ R := (card_le_card (hKS.trans hST)).trans (hT xm hxm.1)
    have hKF : K ∈ F xm := by
      by_contra hKF
      have := hsat K hKc hKF
      have := hitProb_mono hsub K
      linarith
    have := hmin K hKF (hKS.trans hST)
    have hKeq : K = S xm := eq_of_subset_of_card_le hKS this
    exact hK (hKeq ▸ hxm.2)

/-! ### Monotone real circuits -/

/-- A source of a gate: an input coordinate, a real constant, or an earlier gate. -/
inductive Wire (U : Type*) | input (u : U) | const (c : ℝ) | gate (i : ℕ)

/-- A gate of fan-in `k`: an arbitrary non-decreasing function `ℝ^k → ℝ` (no continuity,
precision or computability requirement) applied to `k` sources. -/
structure MGate (U : Type*) where
  k : ℕ
  args : Fin k → Wire U
  φ : (Fin k → ℝ) → ℝ
  mono : Monotone φ

/-- Value of gate `j` of the circuit `C` (list of gates) on the input `y ⊆ U`. -/
noncomputable def gval (C : List (MGate U)) (y : Finset U) (j : ℕ) : ℝ :=
  if h : j < C.length then
    (C[j]).φ (fun i => match (C[j]).args i with
      | .input u => if u ∈ y then 1 else 0
      | .const c => c
      | .gate i' => if h' : i' < j then gval C y i' else 0)
  else 0
termination_by j

/-- Value of a source. -/
noncomputable def wval (C : List (MGate U)) (y : Finset U) : Wire U → ℝ
  | .input u => if u ∈ y then 1 else 0
  | .const c => c
  | .gate i => gval C y i

/-- A monotone real circuit of fan-in at most `r`: every gate has at most `r` arguments, each an
input, a constant or an earlier gate. Its size is `C.length`. -/
def IsCircuit (r : ℕ) (C : List (MGate U)) : Prop :=
  ∀ j (h : j < C.length), (C[j]).k ≤ r ∧
    ∀ (i : Fin (C[j]).k) (i' : ℕ), (C[j]).args i = .gate i' → i' < j

lemma gval_eq (C : List (MGate U)) (r : ℕ) (hC : IsCircuit r C) (y : Finset U) (j : ℕ)
    (h : j < C.length) : gval C y j = (C[j]).φ (fun i => wval C y ((C[j]).args i)) := by
  rw [gval, dite_cond_eq_true (eq_true h)]
  congr 1; funext i
  have := (hC j h).2 i
  cases hw : (C[j]).args i with
  | input u => simp [wval]
  | const c => simp [wval]
  | gate i' => simp [wval, dif_pos (this i' hw)]

/-- Certificate of a source: `x ∩ {u}` for an input, `∅` for a constant, `S i x` for a gate. -/
def wcert (S : ℕ → Finset U → Finset U) (x : Finset U) : Wire U → Finset U
  | .input u => x ∩ {u}
  | .const _ => ∅
  | .gate i => S i x

/-- The probability that `X ~ μ` lies in `A`. -/
def muP (μ : Finset U → ℝ) (A : Finset (Finset U)) : ℝ := ∑ x ∈ A, μ x

/-- Fewer than `β m` distinct sets of size `m ≥ 1` without robust sunflower (the form in which
`lem:sunflower` is used, `β_m = (2B log₂(m/ε))^m`). -/
def SFBound (ε : ℝ) (β : ℕ → ℝ) : Prop :=
  ∀ m, 1 ≤ m → ∀ F : Finset (Finset U), (∀ S ∈ F, S.card = m) →
    (∀ R ⊆ F, ¬ RobustSF ε R) → (F.card : ℝ) < β m

lemma removal_mass (μ : Finset U → ℝ) (hμ : ∀ x, 0 ≤ μ x) (π : ℕ → ℝ) (hπ0 : ∀ m, 0 ≤ π m)
    (hπ : ∀ D : Finset U, muP μ (univ.filter (fun x => D ⊆ x)) ≤ π D.card)
    (β : ℕ → ℝ) (Act : Finset (Finset U)) (Sg : Finset U → Finset U)
    (hsub : ∀ x ∈ Act, Sg x ⊆ x) (s R : ℕ) (hR : ∀ x ∈ Act, (Sg x).card ≤ R)
    (hcount : ∀ m ∈ Ioc s R, (((Act.image Sg).filter (fun D => D.card = m)).card : ℝ) < β m) :
    muP μ (Act.filter (fun x => s < (Sg x).card)) ≤ ∑ m ∈ Ioc s R, β m * π m := by
  unfold muP
  rw [← sum_fiberwise_of_maps_to (s := Act.filter (fun x => s < (Sg x).card)) (t := Ioc s R)
    (g := fun x => (Sg x).card) (by
      intro x hx; rw [mem_filter] at hx; exact mem_Ioc.mpr ⟨hx.2, hR x hx.1⟩)]
  apply sum_le_sum
  intro m hm
  set Im := (Act.image Sg).filter (fun D => D.card = m)
  rw [← sum_fiberwise_of_maps_to (s := (Act.filter (fun x => s < (Sg x).card)).filter
      (fun x => (Sg x).card = m)) (t := Im) (g := Sg) (by
      intro x hx; simp only [mem_filter] at hx
      exact mem_filter.mpr ⟨mem_image_of_mem _ hx.1.1, hx.2⟩)]
  calc ∑ D ∈ Im, ∑ x ∈ ((Act.filter (fun x => s < (Sg x).card)).filter
          (fun x => (Sg x).card = m)).filter (fun x => Sg x = D), μ x
      ≤ ∑ D ∈ Im, π m := by
        apply sum_le_sum; intro D hD
        have hDm : D.card = m := (mem_filter.mp hD).2
        calc _ ≤ ∑ x ∈ univ.filter (fun x => D ⊆ x), μ x := by
              apply sum_le_sum_of_subset_of_nonneg
              · intro x hx; simp only [mem_filter] at hx
                simp only [mem_filter, mem_univ, true_and]; rw [← hx.2]; exact hsub x hx.1.1.1
              · intro x _ _; exact hμ x
          _ ≤ π D.card := hπ D
          _ = π m := by rw [hDm]
    _ = Im.card * π m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ β m * π m := mul_le_mul_of_nonneg_right (hcount m hm).le (hπ0 m)

/-- `lem:invariant`, after processing the first `j` gates (`j = L` gives the lemma). The
exceptional set `Exc` has `Pr[Y ∈ Exc] ≤ jη`, `η = ε ∑_{i ≤ rs} C(N,i)` (`card_small`); the active
positives `Act ⊆ supp μ` have `Pr[X ∉ Act] ≤ jλ`, `λ = ∑_{m=s+1}^{rs} β_m π_m`; for every gate
`i < j` and `x ∈ Act`, `S_i(x) ⊆ x`, `|S_i(x)| ≤ s`, the invariant `eq:inv` holds, and the sets
`S_i(x)` of size `m ≥ 1` take fewer than `β_m` distinct values. -/
theorem invariant (C : List (MGate U)) (r s : ℕ) (hs : 1 ≤ s) (hC : IsCircuit r C)
    (μ : Finset U → ℝ) (hμ : ∀ x, 0 ≤ μ x) (π : ℕ → ℝ) (hπ0 : ∀ m, 0 ≤ π m)
    (hπ : ∀ D : Finset U, muP μ (univ.filter (fun x => D ⊆ x)) ≤ π D.card)
    (ε : ℝ) (hε : 0 ≤ ε) (β : ℕ → ℝ) (hβ : SFBound (U := U) ε β) :
    ∀ j ≤ C.length, ∃ (Exc Act : Finset (Finset U)) (S : ℕ → Finset U → Finset U),
      unif Exc ≤ j * (ε * (small (U := U) (r * s)).card) ∧
      Act ⊆ univ.filter (fun x => μ x ≠ 0) ∧
      muP μ (univ \ Act) ≤ j * ∑ m ∈ Ioc s (r * s), β m * π m ∧
      ∀ i < j, (∀ x ∈ Act, S i x ⊆ x ∧ (S i x).card ≤ s ∧
        (∀ y, y ∉ Exc → S i x ⊆ y → gval C x i ≤ gval C y i)) ∧
        ∀ m, 1 ≤ m → (((Act.image (S i)).filter (fun D => D.card = m)).card : ℝ) < β m := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨∅, univ.filter (fun x => μ x ≠ 0), fun _ _ => ∅, by simp [unif], subset_rfl, ?_,
      by simp⟩
    simp only [Nat.cast_zero, zero_mul, muP]
    apply le_of_eq; apply sum_eq_zero; intro x hx; simpa using hx
  | succ j ih =>
    intro hj
    obtain ⟨Exc, Act, S, hExc, hAct, hmass, hinv⟩ := ih (by omega)
    have hjL : j < C.length := by omega
    set g := C[j]
    have hgk : g.k ≤ r := (hC j hjL).1
    have hgarg := (hC j hjL).2
    set T : Finset U → Finset U := fun x => univ.biUnion (fun i : Fin g.k => wcert S x (g.args i))
    have hwsub : ∀ x ∈ Act, ∀ i : Fin g.k, wcert S x (g.args i) ⊆ x ∧
        (wcert S x (g.args i)).card ≤ s := by
      intro x hx i
      cases hw : g.args i with
      | input u => exact ⟨inter_subset_left, (card_le_card inter_subset_right).trans (by simp; omega)⟩
      | const c => simp [wcert]
      | gate i' =>
        have := (hinv i' (hgarg i i' hw)).1 x hx
        exact ⟨this.1, this.2.1⟩
    have hTsub : ∀ x ∈ Act, T x ⊆ x := fun x hx => biUnion_subset.mpr (fun i _ => (hwsub x hx i).1)
    have hTcard : ∀ x ∈ Act, (T x).card ≤ r * s := by
      intro x hx
      calc (T x).card ≤ ∑ i : Fin g.k, (wcert S x (g.args i)).card := card_biUnion_le
        _ ≤ ∑ _i : Fin g.k, s := sum_le_sum (fun i _ => (hwsub x hx i).2)
        _ = g.k * s := by simp
        _ ≤ r * s := Nat.mul_le_mul_right _ hgk
    have hP : ∀ x ∈ Act, ∀ y, y ∉ Exc → T x ⊆ y → gval C x j ≤ gval C y j := by
      intro x hx y hy hTy
      rw [gval_eq C r hC x j hjL, gval_eq C r hC y j hjL]
      apply g.mono
      intro i
      have hsub : wcert S x (g.args i) ⊆ y :=
        (subset_biUnion_of_mem (fun i : Fin g.k => wcert S x (g.args i)) (mem_univ i)).trans hTy
      show wval C x (g.args i) ≤ wval C y (g.args i)
      cases hw : g.args i with
      | input u =>
        rw [hw] at hsub
        simp only [wval]
        by_cases hux : u ∈ x
        · have : u ∈ y := hsub (by simp [wcert, hux])
          simp [hux, this]
        · simp only [hux, if_false]; split_ifs <;> norm_num
      | const c => simp [wval]
      | gate i' =>
        rw [hw] at hsub
        exact ((hinv i' (hgarg i i' hw)).1 x hx).2.2 y hy hsub
    obtain ⟨Exc', Sj, hExc', hmass', hSjT, hSjinv, hnoSF⟩ :=
      gate_step ε hε (r * s) (fun x => gval C x j) T Exc Act hTcard hP
    have hcount : ∀ m, 1 ≤ m → (((Act.image Sj).filter (fun D => D.card = m)).card : ℝ) < β m := by
      intro m hm
      exact hβ m hm _ (fun D hD => (mem_filter.mp hD).2)
        (fun R hR => hnoSF R (hR.trans (filter_subset _ _)))
    set Act' := Act.filter (fun x => (Sj x).card ≤ s)
    refine ⟨Exc', Act', fun i => if i = j then Sj else S i, ?_, ?_, ?_, ?_⟩
    · calc unif Exc' ≤ unif (Exc ∪ (Exc' \ Exc)) := unif_mono (by
            intro y hy; by_cases h : y ∈ Exc <;> simp [h, hy])
        _ ≤ unif Exc + unif (Exc' \ Exc) := unif_union_le _ _
        _ ≤ j * (ε * (small (U := U) (r * s)).card) + ε * (small (U := U) (r * s)).card :=
            add_le_add hExc hmass'
        _ = _ := by push_cast; ring
    · exact (filter_subset _ _).trans hAct
    · have hsplit : univ \ Act' = (univ \ Act) ∪ Act.filter (fun x => s < (Sj x).card) := by
        ext x; simp only [Act', mem_sdiff, mem_univ, mem_filter, true_and, mem_union, not_and,
          not_le]; tauto
      have hdisj : Disjoint (univ \ Act) (Act.filter (fun x => s < (Sj x).card)) := by
        rw [disjoint_left]; intro x h1 h2; simp at h1; exact h1 (mem_filter.mp h2).1
      have hrem := removal_mass μ hμ π hπ0 hπ β Act Sj
        (fun x hx => (hSjT x hx).trans (hTsub x hx)) s (r * s)
        (fun x hx => (card_le_card (hSjT x hx)).trans (hTcard x hx))
        (fun m hm => hcount m (by have := (mem_Ioc.mp hm).1; omega))
      unfold muP at hmass hrem ⊢
      rw [hsplit, sum_union hdisj]
      push_cast; linarith
    · intro i hi
      by_cases hij : i = j
      · subst hij
        simp only [if_true]
        refine ⟨fun x hx => ?_, fun m hm => ?_⟩
        · have hxA : x ∈ Act := (mem_filter.mp hx).1
          exact ⟨(hSjT x hxA).trans (hTsub x hxA), (mem_filter.mp hx).2,
            fun y hy hSy => hSjinv x hxA y hy hSy⟩
        · refine lt_of_le_of_lt ?_ (hcount m hm)
          exact_mod_cast card_le_card (filter_subset_filter _ (image_subset_image (filter_subset _ _)))
      · simp only [hij, if_false]
        have hi' : i < j := by omega
        obtain ⟨h1, h4⟩ := hinv i hi'
        refine ⟨fun x hx => ?_, fun m hm => ?_⟩
        · have hxA : x ∈ Act := (mem_filter.mp hx).1
          obtain ⟨h1, h2, h3⟩ := h1 x hxA
          exact ⟨h1, h2, fun y hy hSy => h3 y (fun h => hy (hExc' h)) hSy⟩
        · refine lt_of_le_of_lt ?_ (h4 m hm)
          exact_mod_cast card_le_card (filter_subset_filter _ (image_subset_image (filter_subset _ _)))

lemma unif_supersets_mul (D : Finset U) :
    unif (univ.filter (fun y => D ⊆ y)) * 2 ^ D.card = 1 := by
  have h : univ.filter (fun y => D ⊆ y) = Icc D univ := by ext y; simp
  have hD : D.card ≤ Fintype.card U := card_le_univ D
  unfold unif
  rw [h, card_Icc_finset (subset_univ D), card_univ]
  push_cast
  rw [div_mul_eq_mul_div, ← pow_add, Nat.sub_add_cancel hD, div_self (by positivity)]

lemma grouped_bound (μ : Finset U → ℝ) (hμ : ∀ x, 0 ≤ μ x) (π : ℕ → ℝ) (hπ0 : ∀ m, 0 ≤ π m)
    (hπ : ∀ D : Finset U, muP μ (univ.filter (fun x => D ⊆ x)) ≤ π D.card)
    (β : ℕ → ℝ) (Act Z : Finset (Finset U)) (hZ : Z ⊆ Act) (Sg : Finset U → Finset U)
    (hsub : ∀ x ∈ Act, Sg x ⊆ x) (a b : ℕ) (hab : ∀ x ∈ Z, (Sg x).card ∈ Icc a b)
    (hcount : ∀ m ∈ Icc a b, (((Act.image Sg).filter (fun D => D.card = m)).card : ℝ) < β m)
    (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m) :
    ∑ x ∈ Z, μ x * w (Sg x).card ≤ ∑ m ∈ Icc a b, w m * β m * π m := by
  rw [← sum_fiberwise_of_maps_to (s := Z) (t := Icc a b) (g := fun x => (Sg x).card) hab]
  apply sum_le_sum
  intro m hm
  set Im := (Act.image Sg).filter (fun D => D.card = m)
  rw [← sum_fiberwise_of_maps_to (s := Z.filter (fun x => (Sg x).card = m)) (t := Im) (g := Sg)
    (by intro x hx; simp only [mem_filter] at hx
        exact mem_filter.mpr ⟨mem_image_of_mem _ (hZ hx.1), hx.2⟩)]
  calc ∑ D ∈ Im, ∑ x ∈ (Z.filter (fun x => (Sg x).card = m)).filter (fun x => Sg x = D),
          μ x * w (Sg x).card
      ≤ ∑ D ∈ Im, w m * π m := by
        apply sum_le_sum; intro D hD
        have hDm : D.card = m := (mem_filter.mp hD).2
        calc _ = ∑ x ∈ (Z.filter (fun x => (Sg x).card = m)).filter (fun x => Sg x = D),
                  w m * μ x := by
              apply sum_congr rfl; intro x hx; simp only [mem_filter] at hx; rw [hx.1.2]; ring
          _ = w m * ∑ x ∈ (Z.filter (fun x => (Sg x).card = m)).filter (fun x => Sg x = D),
                  μ x := by rw [mul_sum]
          _ ≤ w m * ∑ x ∈ univ.filter (fun x => D ⊆ x), μ x := by
              apply mul_le_mul_of_nonneg_left _ (hw m)
              apply sum_le_sum_of_subset_of_nonneg
              · intro x hx; simp only [mem_filter] at hx
                simp only [mem_filter, mem_univ, true_and]; rw [← hx.2]; exact hsub x (hZ hx.1.1)
              · intro x _ _; exact hμ x
          _ ≤ w m * π m := mul_le_mul_of_nonneg_left (by rw [← hDm]; exact hπ D) (hw m)
    _ = Im.card * (w m * π m) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ β m * (w m * π m) :=
        mul_le_mul_of_nonneg_right (hcount m hm).le (mul_nonneg (hw m) (hπ0 m))
    _ = w m * β m * π m := by ring

/-- The parameters of §3: `η = ε ∑_{j ≤ rs} C(N,j)`, `λ = ∑_{m=s+1}^{rs} β_m π_m`,
`κ = ∑_{m=1}^{s} 2^m β_m π_m`. -/
noncomputable def etaP (U : Type*) [Fintype U] [DecidableEq U] (ε : ℝ) (r s : ℕ) : ℝ :=
  ε * (small (U := U) (r * s)).card
noncomputable def lamP (β π : ℕ → ℝ) (r s : ℕ) : ℝ := ∑ m ∈ Ioc s (r * s), β m * π m
noncomputable def kapP (β π : ℕ → ℝ) (s : ℕ) : ℝ := ∑ m ∈ Icc 1 s, 2 ^ m * β m * π m

/-- `thm:closure`(a), deterministic circuits. `C` a monotone real circuit of fan-in `≤ r` with
`L = C.length` gates, `j < L` the output gate, `τ ∈ ℝ`; `X ~ μ`, `Y` uniform. Either
`Pr[g(Y) ≥ τ] ≥ 1 - Lη`, or `Pr[g(X) ≥ τ] ≤ κ (Pr[g(Y) ≥ τ] + Lη) + Lλ`. No assumption on `κ`.
`π` is any bound `Pr[S ⊆ X] ≤ π_{|S|}` (the article takes the maximum), `β` any function such that
families of distinct `m`-sets without robust sunflower have fewer than `β_m` members (`SFBound`,
given by `lem:sunflower`). -/
theorem closure_a (C : List (MGate U)) (r s : ℕ) (hs : 1 ≤ s) (hC : IsCircuit r C)
    (μ : Finset U → ℝ) (hμ : ∀ x, 0 ≤ μ x) (π : ℕ → ℝ) (hπ0 : ∀ m, 0 ≤ π m)
    (hπ : ∀ D : Finset U, muP μ (univ.filter (fun x => D ⊆ x)) ≤ π D.card)
    (ε : ℝ) (hε : 0 ≤ ε) (β : ℕ → ℝ) (hβ : SFBound (U := U) ε β)
    (j : ℕ) (hj : j < C.length) (τ : ℝ) :
    1 - C.length * etaP U ε r s ≤ unif (univ.filter (fun y => τ ≤ gval C y j)) ∨
      muP μ (univ.filter (fun x => τ ≤ gval C x j)) ≤
        kapP β π s * (unif (univ.filter (fun y => τ ≤ gval C y j)) + C.length * etaP U ε r s) +
          C.length * lamP β π r s := by
  obtain ⟨Exc, Act, S, hExc, hAct, hmass, hinv⟩ :=
    invariant C r s hs hC μ hμ π hπ0 hπ ε hε β hβ C.length le_rfl
  set PY := unif (univ.filter (fun y => τ ≤ gval C y j))
  set Z := Act.filter (fun x => τ ≤ gval C x j)
  by_cases hem : ∃ x ∈ Z, S j x = ∅
  · left
    obtain ⟨x, hxZ, hx0⟩ := hem
    rw [mem_filter] at hxZ
    have hsub : univ \ Exc ⊆ univ.filter (fun y => τ ≤ gval C y j) := by
      intro y hy
      rw [mem_sdiff] at hy
      have := ((hinv j hj).1 x hxZ.1).2.2 y hy.2 (by rw [hx0]; exact empty_subset _)
      simp only [mem_filter, mem_univ, true_and]; linarith [hxZ.2]
    have h1 := unif_mono hsub
    have h2 : unif (univ \ Exc) + unif Exc = 1 := by
      rw [← unif_univ (U := U)]; unfold unif; rw [← add_div]; congr 1
      rw [← Nat.cast_add, card_sdiff_add_card_eq_card (subset_univ _)]
    unfold etaP; linarith
  · right
    push Not at hem
    have hZA : Z ⊆ Act := filter_subset _ _
    have hκ0 : 0 ≤ kapP β π s := by
      unfold kapP; apply sum_nonneg; intro m hm
      have : 0 < β m := by
        have := hβ m (mem_Icc.mp hm).1 ∅ (by simp) (fun R hR => by
          rw [subset_empty] at hR; subst hR; intro h; have := h.1; simp at this)
        simpa using this
      have := hπ0 m; positivity
    -- `h(y) ≤ κ`
    have hh : ∑ x ∈ Z, μ x * (2 : ℝ) ^ (S j x).card ≤ kapP β π s :=
      grouped_bound μ hμ π hπ0 hπ β Act Z hZA (S j) (fun x hx => ((hinv j hj).1 x hx).1) 1 s
        (fun x hx => mem_Icc.mpr ⟨card_pos.mpr (hem x hx),
          ((hinv j hj).1 x (hZA hx)).2.1⟩)
        (fun m hm => (hinv j hj).2 m (mem_Icc.mp hm).1)
        (fun m => (2 : ℝ) ^ m) (fun m => by positivity)
    set N := Fintype.card U
    set h : Finset U → ℝ := fun y =>
      ∑ x ∈ Z, if S j x ⊆ y then μ x * (2 : ℝ) ^ (S j x).card else 0
    have hmuZ : muP μ Z = ∑ y : Finset U, h y / 2 ^ N := by
      calc muP μ Z = ∑ x ∈ Z, ∑ y : Finset U,
            (if S j x ⊆ y then μ x * (2 : ℝ) ^ (S j x).card else 0) / 2 ^ N := by
            unfold muP; apply sum_congr rfl; intro x _
            rw [← sum_div, ← sum_filter, sum_const, nsmul_eq_mul]
            have := unif_supersets_mul (S j x); unfold unif at this
            calc μ x = μ x * ((#(univ.filter (fun y => S j x ⊆ y)) : ℝ) / 2 ^ N *
                  2 ^ (S j x).card) := by rw [this, mul_one]
              _ = _ := by ring
        _ = ∑ y : Finset U, ∑ x ∈ Z,
            (if S j x ⊆ y then μ x * (2 : ℝ) ^ (S j x).card else 0) / 2 ^ N := sum_comm
        _ = _ := by apply sum_congr rfl; intro y _; rw [← sum_div]
    set W := univ.filter (fun y => τ ≤ gval C y j) ∪ Exc
    have hh0 : ∀ y, 0 ≤ h y := fun y => sum_nonneg (fun x _ => by
      split_ifs <;> [exact mul_nonneg (hμ x) (by positivity); exact le_rfl])
    have hhκ : ∀ y, h y ≤ kapP β π s := fun y => le_trans (sum_le_sum (fun x _ => by
      split_ifs <;> [exact le_rfl; exact mul_nonneg (hμ x) (by positivity)])) hh
    have hhW : ∀ y, y ∉ W → h y = 0 := by
      intro y hy
      apply sum_eq_zero; intro x hx
      rw [if_neg]; intro hSy
      apply hy
      rw [mem_union]
      by_cases hyE : y ∈ Exc
      · exact Or.inr hyE
      · left
        have := ((hinv j hj).1 x (hZA hx)).2.2 y hyE hSy
        simp only [mem_filter, mem_univ, true_and]; linarith [(mem_filter.mp hx).2]
    have hZκ : muP μ Z ≤ kapP β π s * unif W := by
      rw [hmuZ, ← sum_filter_add_sum_filter_not univ (fun y => y ∈ W)]
      have h2 : ∑ y ∈ univ.filter (fun y => y ∉ W), h y / 2 ^ N = 0 :=
        sum_eq_zero (fun y hy => by rw [hhW y (mem_filter.mp hy).2, zero_div])
      rw [h2, add_zero]
      have hfW : univ.filter (fun y => y ∈ W) = W := by ext y; simp
      rw [hfW]
      calc ∑ y ∈ W, h y / 2 ^ N ≤ ∑ y ∈ W, kapP β π s / 2 ^ N :=
            sum_le_sum (fun y _ => div_le_div_of_nonneg_right (hhκ y) (by positivity))
        _ = kapP β π s * unif W := by
            rw [sum_const, nsmul_eq_mul]; unfold unif; ring
    have hW : unif W ≤ PY + C.length * etaP U ε r s :=
      (unif_union_le _ _).trans (add_le_add le_rfl (by unfold etaP; exact hExc))
    have hPX : muP μ (univ.filter (fun x => τ ≤ gval C x j)) ≤ muP μ Z + muP μ (univ \ Act) := by
      have hdisj : Disjoint Z (univ \ Act) := by
        rw [disjoint_left]; intro x h1 h2; simp only [mem_sdiff, mem_univ, true_and] at h2
        exact h2 (mem_filter.mp h1).1
      unfold muP
      rw [← sum_union hdisj]
      apply sum_le_sum_of_subset_of_nonneg
      · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx
        by_cases hxA : x ∈ Act
        · exact mem_union_left _ (mem_filter.mpr ⟨hxA, hx⟩)
        · exact mem_union_right _ (by simp [hxA])
      · intro x _ _; exact hμ x
    calc muP μ (univ.filter (fun x => τ ≤ gval C x j)) ≤ muP μ Z + muP μ (univ \ Act) := hPX
      _ ≤ kapP β π s * (PY + C.length * etaP U ε r s) + C.length * lamP β π r s := by
          apply add_le_add
          · exact hZκ.trans (mul_le_mul_of_nonneg_left hW hκ0)
          · unfold lamP; exact hmass
lemma beta_pos (ε : ℝ) (β : ℕ → ℝ) (hβ : SFBound (U := U) ε β) (m : ℕ) (hm : 1 ≤ m) :
    0 < β m := by
  have := hβ m hm ∅ (by simp) (fun R hR => by
    rw [subset_empty] at hR; subst hR; intro h; have := h.1; simp at this)
  simpa using this

lemma lamP_nonneg (ε : ℝ) (β π : ℕ → ℝ) (hβ : SFBound (U := U) ε β) (hπ0 : ∀ m, 0 ≤ π m)
    (r s : ℕ) : 0 ≤ lamP β π r s := by
  unfold lamP; apply sum_nonneg; intro m hm
  have := beta_pos ε β hβ m (by have := (mem_Ioc.mp hm).1; omega)
  have := hπ0 m; positivity

/-- `thm:closure`(b), deterministic circuits: in both cases
`Pr[g(X) ≥ τ] ≤ max(1,κ)(Pr[g(Y) ≥ τ] + Lη) + Lλ` (`μ` a probability distribution). -/
theorem closure_b (C : List (MGate U)) (r s : ℕ) (hs : 1 ≤ s) (hC : IsCircuit r C)
    (μ : Finset U → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμ1 : muP μ univ = 1) (π : ℕ → ℝ)
    (hπ0 : ∀ m, 0 ≤ π m)
    (hπ : ∀ D : Finset U, muP μ (univ.filter (fun x => D ⊆ x)) ≤ π D.card)
    (ε : ℝ) (hε : 0 ≤ ε) (β : ℕ → ℝ) (hβ : SFBound (U := U) ε β)
    (j : ℕ) (hj : j < C.length) (τ : ℝ) :
    muP μ (univ.filter (fun x => τ ≤ gval C x j)) ≤
      max 1 (kapP β π s) * (unif (univ.filter (fun y => τ ≤ gval C y j)) +
        C.length * etaP U ε r s) + C.length * lamP β π r s := by
  have hη : 0 ≤ etaP U ε r s := by unfold etaP; positivity
  have hlam := lamP_nonneg ε β π hβ hπ0 r s
  have hPY := unif_nonneg (univ.filter (fun y => τ ≤ gval C y j))
  have hL : (0 : ℝ) ≤ C.length := by positivity
  rcases closure_a C r s hs hC μ hμ π hπ0 hπ ε hε β hβ j hj τ with h | h
  · have hPX : muP μ (univ.filter (fun x => τ ≤ gval C x j)) ≤ 1 := by
      rw [← hμ1]; unfold muP
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => hμ x)
    have : (1 : ℝ) ≤ max 1 (kapP β π s) * (unif (univ.filter (fun y => τ ≤ gval C y j)) +
        C.length * etaP U ε r s) :=
      calc (1 : ℝ) ≤ 1 * (unif (univ.filter (fun y => τ ≤ gval C y j)) +
            C.length * etaP U ε r s) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    nlinarith
  · refine h.trans (add_le_add_left (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)) _)

/-- `thm:closure`(b), additive form: if `κ ≤ 1`, `Pr[g(X) ≥ τ] ≤ Pr[g(Y) ≥ τ] + L(λ + η)`. -/
theorem closure_b_add (C : List (MGate U)) (r s : ℕ) (hs : 1 ≤ s) (hC : IsCircuit r C)
    (μ : Finset U → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμ1 : muP μ univ = 1) (π : ℕ → ℝ)
    (hπ0 : ∀ m, 0 ≤ π m)
    (hπ : ∀ D : Finset U, muP μ (univ.filter (fun x => D ⊆ x)) ≤ π D.card)
    (ε : ℝ) (hε : 0 ≤ ε) (β : ℕ → ℝ) (hβ : SFBound (U := U) ε β) (hκ : kapP β π s ≤ 1)
    (j : ℕ) (hj : j < C.length) (τ : ℝ) :
    muP μ (univ.filter (fun x => τ ≤ gval C x j)) ≤
      unif (univ.filter (fun y => τ ≤ gval C y j)) +
        C.length * (lamP β π r s + etaP U ε r s) := by
  have := closure_b C r s hs hC μ hμ hμ1 π hπ0 hπ ε hε β hβ j hj τ
  rw [max_eq_left hκ, one_mul] at this
  linarith

/-- `thm:closure`(b) for a randomized circuit: a probability distribution `w` over finitely many
circuits `C i` of fan-in `≤ r` with at most `L` gates each (output gate `j i`), chosen independently
of the input; probabilities over the circuit and the input. -/
theorem closure_b_rand {ι : Type*} (I : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i ∈ I, w i = 1) (C : ι → List (MGate U)) (r s L : ℕ) (hs : 1 ≤ s)
    (hC : ∀ i, IsCircuit r (C i)) (hL : ∀ i, (C i).length ≤ L) (j : ι → ℕ)
    (hj : ∀ i, j i < (C i).length)
    (μ : Finset U → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμ1 : muP μ univ = 1) (π : ℕ → ℝ)
    (hπ0 : ∀ m, 0 ≤ π m)
    (hπ : ∀ D : Finset U, muP μ (univ.filter (fun x => D ⊆ x)) ≤ π D.card)
    (ε : ℝ) (hε : 0 ≤ ε) (β : ℕ → ℝ) (hβ : SFBound (U := U) ε β) (τ : ℝ) :
    ∑ i ∈ I, w i * muP μ (univ.filter (fun x => τ ≤ gval (C i) x (j i))) ≤
      max 1 (kapP β π s) * (∑ i ∈ I, w i * unif (univ.filter (fun y => τ ≤ gval (C i) y (j i)))
        + L * etaP U ε r s) + L * lamP β π r s := by
  have hη : 0 ≤ etaP U ε r s := by unfold etaP; positivity
  have hlam := lamP_nonneg ε β π hβ hπ0 r s
  have hM : 0 ≤ max 1 (kapP β π s) := le_trans zero_le_one (le_max_left _ _)
  calc ∑ i ∈ I, w i * muP μ (univ.filter (fun x => τ ≤ gval (C i) x (j i)))
      ≤ ∑ i ∈ I, w i * (max 1 (kapP β π s) *
          (unif (univ.filter (fun y => τ ≤ gval (C i) y (j i))) + L * etaP U ε r s) +
            L * lamP β π r s) := by
        apply sum_le_sum; intro i _
        apply mul_le_mul_of_nonneg_left _ (hw i)
        refine (closure_b (C i) r s hs (hC i) μ hμ hμ1 π hπ0 hπ ε hε β hβ (j i) (hj i) τ).trans ?_
        have hLi : ((C i).length : ℝ) ≤ L := by exact_mod_cast hL i
        gcongr
    _ = _ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, ← mul_sum, hw1, one_mul, mul_one]
        congr 2
        rw [mul_sum]; apply sum_congr rfl; intro i _; ring

end closure

/-! ### `lem:graphbound` -/

section graph

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- `P(a)` for the polynomial with coefficient vector `c` (degree `< h`). -/
def peval {h : ℕ} (c : Fin h → K) (a : K) : K := ∑ i : Fin h, c i * a ^ (i : ℕ)

/-- The graph `Γ(P) = {(a, P(a)) : a ∈ 𝔽_q}`. -/
def graph {h : ℕ} (c : Fin h → K) : Finset (K × K) := univ.image (fun a => (a, peval c a))

lemma mem_graph {h : ℕ} (c : Fin h → K) (p : K × K) : p ∈ graph c ↔ peval c p.1 = p.2 := by
  simp only [graph, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩; rfl
  · intro hp; exact ⟨p.1, by rw [hp]⟩

lemma card_graph {h : ℕ} (c : Fin h → K) : (graph c).card = Fintype.card K := by
  rw [graph, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_univ]

/-- Interpolation count: at most `q^{h-m}` polynomials of degree `< h` have a given set `S` of
`m ≤ h` points in their graph. -/
lemma card_graph_supset {h : ℕ} (S : Finset (K × K)) (hm : S.card ≤ h) :
    (univ.filter (fun c : Fin h → K => S ⊆ graph c)).card ≤ Fintype.card K ^ (h - S.card) := by
  set m := S.card
  by_cases hinj : Set.InjOn Prod.fst (S : Set (K × K))
  · -- enumerate the points of `S`
    let e := S.equivFin.symm
    let a : Fin m → K := fun k => (e k).1.1
    let b : Fin m → K := fun k => (e k).1.2
    have ha : Function.Injective a := by
      intro k l hkl
      have := hinj (e k).2 (e l).2 hkl
      exact e.injective (Subtype.ext this)
    let tail : (Fin h → K) → (Fin (h - m) → K) := fun c i => c ⟨m + i, by omega⟩
    have hsol : ∀ c ∈ univ.filter (fun c : Fin h → K => S ⊆ graph c), ∀ k, peval c (a k) = b k := by
      intro c hc k
      rw [mem_filter] at hc
      exact (mem_graph c _).mp (hc.2 (e k).2)
    calc (univ.filter (fun c : Fin h → K => S ⊆ graph c)).card
        ≤ (univ : Finset (Fin (h - m) → K)).card := by
          apply card_le_card_of_injOn tail (fun _ _ => mem_univ _)
          intro c hc c' hc' htl
          -- the difference vanishes on the tail and at the `m` points
          funext i
          by_cases hi : (i : ℕ) < m
          · let δ : Fin m → K := fun k => c (Fin.castLE hm k) - c' (Fin.castLE hm k)
            have hvan : ∀ i : Fin h, m ≤ (i : ℕ) → c i - c' i = 0 := by
              intro i hi
              have := congrFun htl ⟨i - m, by omega⟩
              simp only [tail] at this
              have e1 : (⟨m + (i - m), by omega⟩ : Fin h) = i := Fin.ext (by simp; omega)
              rw [e1] at this; rw [this, sub_self]
            have hV : Matrix.vandermonde a *ᵥ δ = 0 := by
              funext k
              have h1 := hsol c hc k
              have h2 := hsol c' hc' k
              simp only [peval] at h1 h2
              have hdiff : ∑ i : Fin h, (c i - c' i) * a k ^ (i : ℕ) = 0 := by
                simp only [sub_mul, sum_sub_distrib, h1, h2, sub_self]
              have himg : ∑ x : Fin m, (c (Fin.castLE hm x) - c' (Fin.castLE hm x)) *
                  a k ^ ((Fin.castLE hm x : Fin h) : ℕ) =
                    ∑ i : Fin h, (c i - c' i) * a k ^ (i : ℕ) := by
                rw [← sum_image (s := univ) (g := Fin.castLE hm)
                  (f := fun i : Fin h => (c i - c' i) * a k ^ (i : ℕ))
                  (fun x _ y _ hxy => Fin.castLE_injective hm hxy)]
                · apply sum_subset (subset_univ _)
                  intro i _ hi
                  have : m ≤ (i : ℕ) := by
                    by_contra hlt; push Not at hlt
                    exact hi (mem_image.mpr ⟨⟨i, hlt⟩, mem_univ _, Fin.ext rfl⟩)
                  rw [hvan i this, zero_mul]
              simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde, Matrix.of_apply,
                Pi.zero_apply, δ]
              rw [← hdiff, ← himg]; apply sum_congr rfl; intro x _; rw [Fin.val_castLE]; ring
            have hδ := Matrix.eq_zero_of_mulVec_eq_zero
              (Matrix.det_vandermonde_ne_zero_iff.mpr ha) hV
            have := congrFun hδ ⟨i, hi⟩
            simp only [δ, Pi.zero_apply, sub_eq_zero] at this
            exact this
          · have := congrFun htl ⟨i - m, by omega⟩
            simp only [tail] at this
            have e1 : (⟨m + (i - m), by omega⟩ : Fin h) = i := Fin.ext (by simp; omega)
            rwa [e1] at this
      _ = Fintype.card K ^ (h - m) := by simp
  · -- two points of `S` share their first coordinate: no polynomial
    have : univ.filter (fun c : Fin h → K => S ⊆ graph c) = ∅ := by
      apply filter_false_of_mem
      intro c _ hc
      apply hinj
      intro p hp p' hp' hpp
      have h1 := (mem_graph c p).mp (hc hp)
      have h2 := (mem_graph c p').mp (hc hp')
      exact Prod.ext hpp (by rw [← h1, ← h2, hpp])
    rw [this]; simp

/-- `log₂(m/ε) ≤ 5 r s d` and the resulting bound `β_m π_m ≤ 16^{-m}`. -/
lemma beta_pi_le (B : ℝ) (hB : 0 < B) (d r s m : ℕ) (hd : 1 ≤ d) (hm1 : 1 ≤ m)
    (hm : m ≤ r * s) (hsq : 160 * B * r * d * s ≤ (2 : ℝ) ^ d) :
    (2 * B * Real.logb 2 (m / (1 / ((2 : ℝ) ^ d) ^ (4 * (r * s))))) ^ m *
      (1 / ((2 : ℝ) ^ d) ^ m) ≤ (1 / 16 : ℝ) ^ m := by
  set Q : ℝ := (2 : ℝ) ^ d
  have hQ : 0 < Q := by positivity
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hlog : Real.logb 2 (m / (1 / Q ^ (4 * (r * s)))) = Real.logb 2 m + 4 * (r * s) * d := by
    rw [div_div_eq_mul_div, div_one, Real.logb_mul hmpos.ne' (by positivity), Real.logb_pow,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    push_cast; ring
  have hlm : Real.logb 2 m ≤ m := by
    have : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self).le
    calc Real.logb 2 m ≤ Real.logb 2 (2 ^ m) :=
          (Real.logb_le_logb one_lt_two hmpos (by positivity)).mpr this
      _ = m := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hL0 : 0 ≤ Real.logb 2 (m / (1 / Q ^ (4 * (r * s)))) := by
    apply Real.logb_nonneg one_lt_two
    rw [div_div_eq_mul_div, div_one]
    have : (1 : ℝ) ≤ Q ^ (4 * (r * s)) := one_le_pow₀ (by simp only [Q]; exact one_le_pow₀ one_le_two)
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    nlinarith
  have hrs : (m : ℝ) ≤ r * s := by exact_mod_cast hm
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hrs0 : (0 : ℝ) ≤ r * s := by positivity
  have hbase : 2 * B * Real.logb 2 (m / (1 / Q ^ (4 * (r * s)))) ≤ Q / 16 := by
    rw [hlog]
    have : Real.logb 2 m + 4 * (r * s) * d ≤ 5 * (r * s) * d := by nlinarith
    calc 2 * B * (Real.logb 2 m + 4 * (r * s) * d) ≤ 2 * B * (5 * (r * s) * d) := by
          apply mul_le_mul_of_nonneg_left this; positivity
      _ = (160 * B * r * d * s) / 16 := by ring
      _ ≤ Q / 16 := by linarith
  calc (2 * B * Real.logb 2 (m / (1 / Q ^ (4 * (r * s))))) ^ m * (1 / Q ^ m)
      ≤ (Q / 16) ^ m * (1 / Q ^ m) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) hbase m
    _ = (1 / 16) ^ m := by
        rw [div_pow, _root_.one_div_pow]; field_simp

lemma geom_Icc (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (a b : ℕ) :
    ∑ m ∈ Icc a b, x ^ m ≤ x ^ a / (1 - x) := by
  have : Icc a b = Ico a (b + 1) := by ext m; simp
  rw [this]; exact geom_sum_Ico_le_of_lt_one hx0 hx1

lemma geom_Ioc (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (a b : ℕ) :
    ∑ m ∈ Ioc a b, x ^ m ≤ x ^ (a + 1) / (1 - x) := by
  have : Ioc a b = Ico (a + 1) (b + 1) := by ext m; simp
  rw [this]; exact geom_sum_Ico_le_of_lt_one hx0 hx1

lemma sum_choose_le (N k : ℕ) (hN : 1 ≤ N) :
    (∑ j ∈ range (k + 1), N.choose j : ℝ) ≤ (k + 1) * (N : ℝ) ^ k := by
  calc (∑ j ∈ range (k + 1), N.choose j : ℝ) ≤ ∑ j ∈ range (k + 1), (N : ℝ) ^ k := by
        apply sum_le_sum; intro j hj
        have h1 : (N.choose j : ℝ) ≤ (N : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow N j
        have h2 : (N : ℝ) ^ j ≤ (N : ℝ) ^ k :=
          pow_le_pow_right₀ (by exact_mod_cast hN) (by simp at hj; omega)
        linarith
    _ = (k + 1) * (N : ℝ) ^ k := by simp


/-- `X = Γ(P)` for `P` uniform among the `q^h` polynomials of degree `< h`. -/
noncomputable def muG (h : ℕ) (x : Finset (K × K)) : ℝ :=
  ((univ.filter (fun c : Fin h → K => graph c = x)).card : ℝ) / (Fintype.card K : ℝ) ^ h

lemma muP_muG (h : ℕ) (A : Finset (Finset (K × K))) :
    muP (muG h) A =
      ((univ.filter (fun c : Fin h → K => graph c ∈ A)).card : ℝ) / (Fintype.card K : ℝ) ^ h := by
  unfold muP muG; rw [← sum_div]; congr 1
  rw [card_eq_sum_card_fiberwise (f := graph) (t := A)
    (s := univ.filter (fun c : Fin h → K => graph c ∈ A)) (by intro c hc; exact (mem_filter.mp hc).2)]
  push_cast; apply sum_congr rfl; intro x hx; congr 2; ext c
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h1; exact ⟨h1 ▸ hx, h1⟩
  · intro h1; exact h1.2

lemma muG_nonneg (h : ℕ) (x : Finset (K × K)) : 0 ≤ muG h x := by unfold muG; positivity

lemma muG_total (h : ℕ) : muP (muG (K := K) h) univ = 1 := by
  rw [muP_muG]
  have : univ.filter (fun c : Fin h → K => graph c ∈ (univ : Finset (Finset (K × K)))) = univ := by
    ext c; simp
  rw [this, card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast
  exact div_self (by have := Fintype.card_pos (α := K); positivity)

/-- `π_m ≤ q^{-m}` for `m ≤ h` (interpolation), and `≤ 1` otherwise. -/
lemma muG_pi (h : ℕ) (D : Finset (K × K)) :
    muP (muG (K := K) h) (univ.filter (fun x => D ⊆ x)) ≤
      (if D.card ≤ h then 1 / (Fintype.card K : ℝ) ^ D.card else 1) := by
  rw [muP_muG]
  have hq : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have e : univ.filter (fun c : Fin h → K => graph c ∈ univ.filter (fun x => D ⊆ x)) =
      univ.filter (fun c : Fin h → K => D ⊆ graph c) := by ext c; simp
  rw [e]
  split_ifs with hD
  · have := card_graph_supset (h := h) D hD
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc ((univ.filter (fun c : Fin h → K => D ⊆ graph c)).card : ℝ) * (Fintype.card K) ^ D.card
        ≤ (Fintype.card K : ℝ) ^ (h - D.card) * (Fintype.card K) ^ D.card := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)
      _ = (Fintype.card K : ℝ) ^ h := by rw [← pow_add, Nat.sub_add_cancel hD]
  · rw [div_le_one (by positivity)]
    calc ((univ.filter (fun c : Fin h → K => D ⊆ graph c)).card : ℝ)
        ≤ (univ : Finset (Fin h → K)).card := by exact_mod_cast card_le_card (filter_subset _ _)
      _ = (Fintype.card K : ℝ) ^ h := by simp

/-- The graph function `HR_{q,h}(X) = [∃ P ∈ 𝒫_h, Γ(P) ⊆ X]`. -/
def HR (h : ℕ) (y : Finset (K × K)) : Prop := ∃ c : Fin h → K, graph c ⊆ y

lemma unif_HR (h : ℕ) [DecidablePred (HR (K := K) h)] :
    unif (univ.filter (HR (K := K) h)) * 2 ^ Fintype.card K ≤ (Fintype.card K : ℝ) ^ h := by
  have hsub : univ.filter (HR (K := K) h) ⊆
      (univ : Finset (Fin h → K)).biUnion (fun c => univ.filter (fun y => graph c ⊆ y)) := by
    intro y hy; simp only [mem_filter, mem_univ, true_and, HR] at hy
    obtain ⟨c, hc⟩ := hy; exact mem_biUnion.mpr ⟨c, mem_univ _, by simp [hc]⟩
  have h1 : unif ((univ : Finset (Fin h → K)).biUnion (fun c => univ.filter (fun y => graph c ⊆ y)))
      ≤ ∑ c : Fin h → K, unif (univ.filter (fun y => graph c ⊆ y)) := by
    unfold unif; rw [← sum_div]; gcongr; exact_mod_cast card_biUnion_le
  have h2 : ∀ c : Fin h → K, unif (univ.filter (fun y => graph c ⊆ y)) * 2 ^ Fintype.card K = 1 := by
    intro c; rw [← card_graph c]; exact unif_supersets_mul _
  calc unif (univ.filter (HR (K := K) h)) * 2 ^ Fintype.card K
      ≤ (∑ c : Fin h → K, unif (univ.filter (fun y => graph c ⊆ y))) * 2 ^ Fintype.card K :=
        mul_le_mul_of_nonneg_right ((unif_mono hsub).trans h1) (by positivity)
    _ = ∑ c : Fin h → K, (1 : ℝ) := by rw [sum_mul]; exact sum_congr rfl (fun c _ => h2 c)
    _ = (Fintype.card K : ℝ) ^ h := by simp


/-- `lem:sunflower` (Cavalar–Kumar–Rossman, Thm 1.3 and Appendix A, after Alweiss–Lovett–Wu–Zhang
and Rao), at `p = 1/2`, in the form stated in the article (at least two members): an EXTERNAL
theorem, taken as an explicit hypothesis. For `ε ∈ (0, 1/2]`, every family of at least
`(B log₂(ℓ/ε)/p)^ℓ = (2B log₂(ℓ/ε))^ℓ` distinct `ℓ`-sets contains a `(1/2, ε)`-robust sunflower
with at least two members. -/
def CKRHalf (U : Type*) [Fintype U] [DecidableEq U] (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ F : Finset (Finset U), (∀ S ∈ F, S.card = ℓ) →
    (2 * B * Real.logb 2 (ℓ / ε)) ^ ℓ ≤ F.card → ∃ R ⊆ F, RobustSF ε R

lemma sfbound_of_ckr {U : Type*} [Fintype U] [DecidableEq U] (B : ℝ) (hCKR : CKRHalf U B)
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    SFBound (U := U) ε (fun m => (2 * B * Real.logb 2 (m / ε)) ^ m) := by
  intro m hm F hF hno
  by_contra hlt; push Not at hlt
  obtain ⟨R, hRF, hR⟩ := hCKR ε hε0 hε m hm F hF hlt
  exact hno R hRF hR

open Classical in
/-- `lem:graphbound`. `q = |K| = 2^d` (`K` a finite field), `r ≥ 2`, `c₀ = 160B`, `s ≥ 1` with
`c₀ r (log₂ q) s ≤ q` (the article takes `s = ⌊q/(c₀ r log₂ q)⌋`), `h = rs`; `X = Γ(P)` with `P`
uniform in `𝒫_h`, `Y` uniform. Then `h ≤ q`, `Pr[HR_{q,h}(Y) = 1] ≤ 2^{-q/2}`, and every monotone
real circuit of fan-in `≤ r` with `L` gates and output gate `g` satisfies, for every `τ`,
`Pr[g(X) ≥ τ] - Pr[g(Y) ≥ τ] ≤ 2L·16^{-s}` (also for randomized circuits, `closure_b_rand`), and
either `Pr[g(Y) ≥ τ] ≥ 1 - L·16^{-s}` or `Pr[g(X) ≥ τ] ≤ Pr[g(Y) ≥ τ]/7 + 2L·16^{-s}`.
Hypothesis: `lem:sunflower` (`CKRHalf`) with constant `B ≥ 1`. -/
theorem graphbound (B : ℝ) (hB : 1 ≤ B) (hCKR : CKRHalf (K × K) B) (d r s : ℕ)
    (hK : Fintype.card K = 2 ^ d) (hd : 1 ≤ d) (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hsq : 160 * B * r * d * s ≤ (2 : ℝ) ^ d) :
    r * s ≤ Fintype.card K ∧
    unif (univ.filter (HR (K := K) (r * s))) ≤ (1 / 2 : ℝ) ^ (Fintype.card K / 2) ∧
    ∀ (C : List (MGate (K × K))) (j : ℕ) (τ : ℝ), IsCircuit r C → j < C.length →
      muP (muG (r * s)) (univ.filter (fun x => τ ≤ gval C x j)) -
          unif (univ.filter (fun y => τ ≤ gval C y j)) ≤ 2 * C.length * (1 / 16 : ℝ) ^ s ∧
      (1 - C.length * (1 / 16 : ℝ) ^ s ≤ unif (univ.filter (fun y => τ ≤ gval C y j)) ∨
        muP (muG (r * s)) (univ.filter (fun x => τ ≤ gval C x j)) ≤
          unif (univ.filter (fun y => τ ≤ gval C y j)) / 7 + 2 * C.length * (1 / 16 : ℝ) ^ s) := by
  set Q : ℝ := (2 : ℝ) ^ d with hQdef
  have hQK : (Fintype.card K : ℝ) = Q := by rw [hK]; push_cast; rfl
  have hQ2 : (2 : ℝ) ≤ Q := by
    simp only [Q]; calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ one_le_two hd
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hQ320 : (320 : ℝ) ≤ Q := by
    have : (160 : ℝ) * 1 * 2 * 1 * 1 ≤ 160 * B * r * d * s := by gcongr
    linarith
  have hhq : r * s ≤ Fintype.card K := by
    have : (r * s : ℝ) ≤ 160 * B * r * d * s := by
      have : (1 : ℝ) ≤ 160 * B * d := by nlinarith
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ r) (by positivity : (0 : ℝ) ≤ s)]
    have : ((r * s : ℕ) : ℝ) ≤ (Fintype.card K : ℝ) := by rw [hQK]; push_cast; linarith
    exact_mod_cast this
  -- parameters
  set ε : ℝ := 1 / Q ^ (4 * (r * s))
  have hε0 : 0 < ε := by positivity
  have hε : ε ≤ 1 / 2 := by
    simp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
    calc (2 : ℝ) ≤ Q := hQ2
      _ = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ (4 * (r * s)) := pow_le_pow_right₀ (by linarith) (by nlinarith)
  set β : ℕ → ℝ := fun m => (2 * B * Real.logb 2 (m / ε)) ^ m
  have hβ := sfbound_of_ckr B hCKR ε hε0 hε
  set π : ℕ → ℝ := fun m => if m ≤ r * s then 1 / Q ^ m else 1
  have hπ0 : ∀ m, 0 ≤ π m := fun m => by simp only [π]; split_ifs <;> positivity
  have hπ : ∀ D : Finset (K × K), muP (muG (r * s)) (univ.filter (fun x => D ⊆ x)) ≤ π D.card := by
    intro D; have := muG_pi (K := K) (r * s) D; simp only [π, ← hQK]; exact this
  have hβπ : ∀ m, 1 ≤ m → m ≤ r * s → β m * π m ≤ (1 / 16 : ℝ) ^ m := by
    intro m hm1 hm
    simp only [β, π, if_pos hm, ε]
    exact beta_pi_le B (by linarith) d r s m hd hm1 hm hsq
  have hκ : kapP β π s ≤ 1 / 7 := by
    unfold kapP
    calc ∑ m ∈ Icc 1 s, 2 ^ m * β m * π m ≤ ∑ m ∈ Icc 1 s, (1 / 8 : ℝ) ^ m := by
          apply sum_le_sum; intro m hm
          have hm' := mem_Icc.mp hm
          have := hβπ m hm'.1 (by nlinarith)
          calc 2 ^ m * β m * π m = 2 ^ m * (β m * π m) := by ring
            _ ≤ 2 ^ m * (1 / 16) ^ m := mul_le_mul_of_nonneg_left this (by positivity)
            _ = (1 / 8) ^ m := by rw [← mul_pow]; norm_num
      _ ≤ (1 / 8) ^ 1 / (1 - 1 / 8) := geom_Icc _ (by norm_num) (by norm_num) 1 s
      _ = 1 / 7 := by norm_num
  have hlam : lamP β π r s ≤ (1 / 16 : ℝ) ^ s := by
    unfold lamP
    calc ∑ m ∈ Ioc s (r * s), β m * π m ≤ ∑ m ∈ Ioc s (r * s), (1 / 16 : ℝ) ^ m := by
          apply sum_le_sum; intro m hm
          have hm' := mem_Ioc.mp hm
          exact hβπ m (by omega) hm'.2
      _ ≤ (1 / 16) ^ (s + 1) / (1 - 1 / 16) := geom_Ioc _ (by norm_num) (by norm_num) _ _
      _ ≤ (1 / 16 : ℝ) ^ s := by
          rw [pow_succ]; have : (0 : ℝ) ≤ (1 / 16) ^ s := by positivity
          rw [div_le_iff₀ (by norm_num)]; linarith
  have heta : etaP (K × K) ε r s ≤ (1 / 16 : ℝ) ^ s := by
    unfold etaP
    rw [card_small]
    have hN : Fintype.card (K × K) = Fintype.card K * Fintype.card K := Fintype.card_prod _ _
    have hN1 : 1 ≤ Fintype.card (K × K) := Fintype.card_pos
    have h1 := sum_choose_le (Fintype.card (K × K)) (r * s) hN1
    have hNQ : ((Fintype.card (K × K) : ℕ) : ℝ) = Q ^ 2 := by rw [hN]; push_cast; rw [hQK]; ring
    rw [hNQ] at h1
    have hrs1 : ((r * s : ℕ) : ℝ) + 1 ≤ Q ^ (r * s) := by
      have : (r * s + 1 : ℕ) ≤ 2 ^ (r * s) := Nat.lt_two_pow_self
      calc ((r * s : ℕ) : ℝ) + 1 = ((r * s + 1 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (2 : ℝ) ^ (r * s) := by exact_mod_cast this
        _ ≤ Q ^ (r * s) := pow_le_pow_left₀ (by norm_num) hQ2 _
    have h16 : (16 : ℝ) ^ s ≤ Q ^ (r * s) := by
      rw [pow_mul]
      apply pow_le_pow_left₀ (by norm_num)
      calc (16 : ℝ) ≤ Q ^ 2 := by nlinarith
        _ ≤ Q ^ r := pow_le_pow_right₀ (by linarith) hr
    calc ε * ((∑ j ∈ range (r * s + 1), (Fintype.card (K × K)).choose j : ℕ) : ℝ)
        ≤ ε * ((((r * s : ℕ) : ℝ) + 1) * (Q ^ 2) ^ (r * s)) := by
          apply mul_le_mul_of_nonneg_left _ hε0.le; push_cast at h1 ⊢; linarith
      _ = (((r * s : ℕ) : ℝ) + 1) / Q ^ (r * s) / Q ^ (r * s) := by
          simp only [ε]; rw [← pow_mul]; field_simp; ring
      _ ≤ 1 / Q ^ (r * s) := by
          rw [div_le_div_iff_of_pos_right (by positivity)]
          rw [div_le_one (by positivity)]; exact hrs1
      _ ≤ (1 / 16 : ℝ) ^ s := by
          rw [_root_.one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
          exact h16
  refine ⟨hhq, ?_, ?_⟩
  · -- union bound
    have hu := unif_HR (K := K) (r * s)
    have hd2 : d * (r * s) ≤ Fintype.card K / 2 := by
      have : (d * (r * s) : ℝ) * 160 ≤ Q := by nlinarith
      have : (d * (r * s) * 2 : ℕ) ≤ Fintype.card K := by
        have : ((d * (r * s) * 2 : ℕ) : ℝ) ≤ (Fintype.card K : ℝ) := by
          rw [hQK]; push_cast; nlinarith
        exact_mod_cast this
      omega
    have hKe : Fintype.card K = Fintype.card K / 2 + Fintype.card K / 2 := by
      rw [hK]; obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩; rw [pow_succ]; omega
    have hpow : (Fintype.card K : ℝ) ^ (r * s) ≤ (2 : ℝ) ^ (Fintype.card K / 2) := by
      rw [hQK, ← pow_mul]; exact pow_le_pow_right₀ one_le_two hd2
    have h2 : (2 : ℝ) ^ Fintype.card K = 2 ^ (Fintype.card K / 2) * 2 ^ (Fintype.card K / 2) := by
      rw [← pow_add, ← hKe]
    rw [h2] at hu
    have hpos : (0 : ℝ) < 2 ^ (Fintype.card K / 2) := by positivity
    rw [_root_.one_div_pow, le_div_iff₀ hpos]
    nlinarith [unif_nonneg (univ.filter (HR (K := K) (r * s)))]
  · intro C j τ hC hj
    have hL : (0 : ℝ) ≤ C.length := by positivity
    have hPY := unif_nonneg (univ.filter (fun y => τ ≤ gval C y j))
    have hs1 : (1 : ℕ) ≤ s := hs
    constructor
    · have := closure_b_add C r s hs1 hC (muG (r * s)) (muG_nonneg _) (muG_total _) π hπ0 hπ ε
        hε0.le β hβ (by linarith) j hj τ
      have : (C.length : ℝ) * (lamP β π r s + etaP (K × K) ε r s) ≤
          2 * C.length * (1 / 16 : ℝ) ^ s := by nlinarith
      linarith
    · rcases closure_a C r s hs1 hC (muG (r * s)) (muG_nonneg _) π hπ0 hπ ε hε0.le β hβ j hj τ
        with h | h
      · left; nlinarith
      · right
        have hκ0 : 0 ≤ kapP β π s := by
          unfold kapP; apply sum_nonneg; intro m hm
          have := beta_pos ε β hβ m (mem_Icc.mp hm).1; have := hπ0 m; positivity
        have hη0 : 0 ≤ etaP (K × K) ε r s := by unfold etaP; positivity
        calc _ ≤ kapP β π s * (unif (univ.filter (fun y => τ ≤ gval C y j)) +
              C.length * etaP (K × K) ε r s) + C.length * lamP β π r s := h
          _ ≤ 1 / 7 * (unif (univ.filter (fun y => τ ≤ gval C y j)) +
              C.length * (1 / 16 : ℝ) ^ s) + C.length * (1 / 16 : ℝ) ^ s := by
              gcongr
          _ ≤ _ := by
              have : (0 : ℝ) ≤ C.length * (1 / 16 : ℝ) ^ s := by positivity
              linarith


/-! ### `thm:amplitude`, lower half, on an OR of hard blocks -/

/-- `lem:accumulation` for blocks valued in any bounded order (here `Finset (K × K)`). -/
theorem accumulation' {α : Type*} [PartialOrder α] [OrderBot α] [OrderTop α] {nb : ℕ}
    (H₁ H₀ : Set α) (h0 : (⊥ : α) ∈ H₀)
    (P Q : (Fin nb → α) → ℝ) (hQ : Monotone Q) (a b : ℝ)
    (hU : ∀ x i, x i ∈ H₁ → (∀ j, j ≠ i → x j ∈ H₀) → a ≤ P x - Q x)
    (hV : ∀ x, (∀ j, x j ∈ H₀) → P x - Q x ≤ b)
    (hstep : ∀ (i : Fin nb) (y : Fin nb → α), (∀ j, j < i → y j ∈ H₀) →
      (∀ j, i ≤ j → y j = ⊥) →
      ∃ u ∈ H₁, ∃ v ∈ H₀, P (Function.update y i u) ≤ P (Function.update y i v)) :
    Q ⊤ - Q ⊥ ≥ nb * (a - b) := by
  have key : ∀ k ≤ nb, ∃ y : Fin nb → α, (∀ j : Fin nb, j.val < k → y j ∈ H₀) ∧
      (∀ j : Fin nb, k ≤ j.val → y j = ⊥) ∧ Q ⊥ + k * (a - b) ≤ Q y := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨⊥, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨y, hy0, hybot, hyQ⟩ := ih (by omega)
      let i : Fin nb := ⟨k, by omega⟩
      obtain ⟨u, hu1, v, hv0, huv⟩ := hstep i y (fun j hj => hy0 j hj) (fun j hj => hybot j hj)
      have hu : a ≤ P (Function.update y i u) - Q (Function.update y i u) := by
        apply hU _ i (by simp [hu1])
        intro j hj
        simp only [Function.update_of_ne hj]
        rcases lt_or_ge j.val k with h | h
        · exact hy0 j h
        · rw [hybot j h]; exact h0
      have hv : P (Function.update y i v) - Q (Function.update y i v) ≤ b := by
        apply hV
        intro j
        by_cases hj : j = i
        · subst hj; simp [hv0]
        · simp only [Function.update_of_ne hj]
          rcases lt_or_ge j.val k with h | h
          · exact hy0 j h
          · rw [hybot j h]; exact h0
      have hyu : y ≤ Function.update y i u := by
        intro j
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; rw [hybot i le_rfl]; exact bot_le
        · simp [Function.update_of_ne hj]
      have := hQ hyu
      refine ⟨Function.update y i v, ?_, ?_, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst hji; simp [hv0]
        · simp only [Function.update_of_ne hji]
          apply hy0
          have : j.val ≠ k := fun h => hji (Fin.ext h)
          omega
      · intro j hj
        have hji : j ≠ i := fun h => by subst h; simp [i] at hj
        simp only [Function.update_of_ne hji]
        exact hybot j (by omega)
      · push_cast
        linarith
  obtain ⟨y, -, -, hy⟩ := key nb le_rfl
  have := hQ (le_top : y ≤ ⊤)
  linarith

section blocks

variable {W : Type*} [Fintype W] [DecidableEq W] {nb : ℕ}

/-- The input of `Fin nb × W` whose block `i` is `y i`. -/
def put (y : Fin nb → Finset W) : Finset (Fin nb × W) := univ.filter (fun p => p.2 ∈ y p.1)

lemma put_mono : Monotone (put (W := W) (nb := nb)) := by
  intro y y' h p; simp only [put, mem_filter, mem_univ, true_and]; intro hp; exact h p.1 hp

/-- Restriction of a gate to block `i`, the other blocks being fixed to `y`: inputs of other
blocks become constants. -/
def restrG (i : Fin nb) (y : Fin nb → Finset W) (g : MGate (Fin nb × W)) : MGate W :=
  ⟨g.k, fun a => match g.args a with
    | .input p => if p.1 = i then .input p.2 else .const (if p.2 ∈ y p.1 then 1 else 0)
    | .const c => .const c
    | .gate t => .gate t, g.φ, g.mono⟩

/-- Restriction of a circuit on `Fin nb × W` to block `i`: same gates, same size, same fan-in. -/
def restr (C : List (MGate (Fin nb × W))) (i : Fin nb) (y : Fin nb → Finset W) : List (MGate W) :=
  C.map (restrG i y)

lemma restr_length (C : List (MGate (Fin nb × W))) (i : Fin nb) (y : Fin nb → Finset W) :
    (restr C i y).length = C.length := by simp [restr]

lemma restr_get (C : List (MGate (Fin nb × W))) (i : Fin nb) (y : Fin nb → Finset W) (j : ℕ)
    (h : j < (restr C i y).length) :
    (restr C i y)[j] = restrG i y (C[j]'(by rwa [restr_length] at h)) := by
  simp [restr]

lemma restr_circuit (r : ℕ) (C : List (MGate (Fin nb × W))) (hC : IsCircuit r C) (i : Fin nb)
    (y : Fin nb → Finset W) : IsCircuit r (restr C i y) := by
  intro j hj
  have hj' : j < C.length := by rwa [restr_length] at hj
  obtain ⟨h1, h2⟩ := hC j hj'
  rw [restr_get C i y j hj]
  refine ⟨h1, fun a t ht => ?_⟩
  simp only [restrG] at ht
  cases hw : C[j].args a with
  | input p => rw [hw] at ht; simp only at ht; split_ifs at ht
  | const c => rw [hw] at ht; simp at ht
  | gate t' => rw [hw] at ht; simp only [Wire.gate.injEq] at ht; subst ht; exact h2 a t' hw

lemma gval_restr (r : ℕ) (C : List (MGate (Fin nb × W))) (hC : IsCircuit r C) (i : Fin nb)
    (y : Fin nb → Finset W) (z : Finset W) :
    ∀ j, gval (restr C i y) z j = gval C (put (Function.update y i z)) j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j < C.length
  · have hj' : j < (restr C i y).length := by rw [restr_length]; exact hj
    rw [gval_eq _ r (restr_circuit r C hC i y) z j hj', gval_eq C r hC _ j hj]
    rw [restr_get C i y j hj']
    show C[j].φ _ = C[j].φ _
    congr 1; funext a
    have harg := (hC j hj).2 a
    simp only [restrG]
    cases hw : C[j].args a with
    | input p =>
      by_cases hp : p.1 = i
      · simp only [hp, if_true, wval, put, mem_filter, mem_univ, true_and, Function.update_self]
      · simp only [hp, if_false, wval, put, mem_filter, mem_univ, true_and,
          Function.update_of_ne hp]
    | const c => simp [wval]
    | gate t => simp only [wval]; exact ih t (harg t hw)
  · have hj' : ¬ j < (restr C i y).length := by rw [restr_length]; exact hj
    rw [gval, dif_neg hj', gval, dif_neg hj]

end blocks

open Classical in
/-- `thm:amplitude`, lower half, for an OR of `nb` Reed–Solomon blocks (the core of the proof,
without the 3-CNF encoding of `lem:or`). Parameters as in `graphbound` (`CKRHalf` assumed),
`P = g` a monotone real circuit of fan-in `≤ r` on `Fin nb × 𝔽_q²` with `L` gates,
`2L·16^{-s} < 1/2`; `Q` any non-decreasing function; `H₁` = graphs, `H₀` = sets containing no graph;
`P - Q ≥ α` when exactly one block is in `H₁` and the others in `H₀`, `P - Q ≤ β` when all blocks
are in `H₀`. Then `Q(1) - Q(0) ≥ nb (α - β)`. -/
theorem amplitude_blocks (B : ℝ) (hB : 1 ≤ B) (hCKR : CKRHalf (K × K) B) (d r s : ℕ)
    (hK : Fintype.card K = 2 ^ d) (hd : 1 ≤ d) (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hsq : 160 * B * r * d * s ≤ (2 : ℝ) ^ d) (nb : ℕ)
    (C : List (MGate (Fin nb × (K × K)))) (hC : IsCircuit r C) (j : ℕ) (hj : j < C.length)
    (hL : 2 * C.length * (1 / 16 : ℝ) ^ s < 1 / 2)
    (Q : Finset (Fin nb × (K × K)) → ℝ) (hQ : Monotone Q) (α β : ℝ)
    (hU : ∀ (y : Fin nb → Finset (K × K)) (i : Fin nb), (∃ c : Fin (r * s) → K, y i = graph c) →
      (∀ i', i' ≠ i → ¬ HR (r * s) (y i')) → α ≤ gval C (put y) j - Q (put y))
    (hV : ∀ y : Fin nb → Finset (K × K), (∀ i, ¬ HR (r * s) (y i)) →
      gval C (put y) j - Q (put y) ≤ β) :
    Q univ - Q ∅ ≥ nb * (α - β) := by
  obtain ⟨-, hHR, hcirc⟩ := graphbound B hB hCKR d r s hK hd hr hs hsq
  set H₁ : Set (Finset (K × K)) := {z | ∃ c : Fin (r * s) → K, z = graph c}
  set H₀ : Set (Finset (K × K)) := {z | ¬ HR (r * s) z}
  have h0 : (⊥ : Finset (K × K)) ∈ H₀ := by
    simp only [H₀, Set.mem_setOf_eq, HR, not_exists]
    intro c hc
    have := card_le_card hc
    rw [card_graph] at this
    have : 0 < Fintype.card K := Fintype.card_pos
    simp only [bot_eq_empty, card_empty] at *; omega
  have hput_top : put (⊤ : Fin nb → Finset (K × K)) = univ := by ext p; simp [put]
  have hput_bot : put (⊥ : Fin nb → Finset (K × K)) = ∅ := by ext p; simp [put]
  have := accumulation' H₁ H₀ h0 (fun y => gval C (put y) j) (fun y => Q (put y))
    (hQ.comp put_mono) α β
    (fun y i hi ho => hU y i (by obtain ⟨c, hc⟩ := hi; exact ⟨c, hc⟩) ho)
    (fun y hy => hV y hy) ?_
  · simpa [hput_top, hput_bot] using this
  intro i y _ _
  by_contra hno
  push Not at hno
  -- the restricted circuit would separate graphs from sets without graph
  set C' := restr C i y
  have hC' := restr_circuit r C hC i y
  have hj' : j < C'.length := by rw [restr_length]; exact hj
  have hg : ∀ z, gval C' z j = gval C (put (Function.update y i z)) j :=
    fun z => gval_restr r C hC i y z j
  obtain ⟨c0, -, hc0⟩ := exists_min_image (univ : Finset (Fin (r * s) → K))
    (fun c => gval C' (graph c) j) univ_nonempty
  set τ := gval C' (graph c0) j
  have hsep := (hcirc C' j τ hC' hj').1
  rw [restr_length] at hsep
  have hPX : muP (muG (r * s)) (univ.filter (fun x => τ ≤ gval C' x j)) = 1 := by
    rw [← muG_total (K := K) (r * s), muP_muG, muP_muG]
    have : univ.filter (fun c : Fin (r * s) → K =>
        graph c ∈ univ.filter (fun x => τ ≤ gval C' x j)) =
        univ.filter (fun c : Fin (r * s) → K => graph c ∈ (univ : Finset (Finset (K × K)))) := by
      ext c; simp only [mem_filter, mem_univ, true_and, iff_true]; exact hc0 c (mem_univ _)
    rw [this]
  have hPY : unif (univ.filter (fun y => τ ≤ gval C' y j)) ≤
      unif (univ.filter (HR (K := K) (r * s))) := by
    apply unif_mono
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    by_contra hz0
    have := hno (graph c0) ⟨c0, rfl⟩ z hz0
    rw [← hg, ← hg] at this
    linarith
  have hq : (1 / 2 : ℝ) ^ (Fintype.card K / 2) ≤ 1 / 4 := by
    have : 2 ≤ Fintype.card K / 2 := by
      have h1 : (2 : ℝ) ^ 1 ≤ 2 ^ d := pow_le_pow_right₀ one_le_two hd
      have h2 : (160 : ℝ) * 1 * 2 * 1 * 1 ≤ 160 * B * r * d * s := by
        have : (2 : ℝ) ≤ r := by exact_mod_cast hr
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have : (1 : ℝ) ≤ s := by exact_mod_cast hs
        gcongr
      have : (320 : ℝ) ≤ (Fintype.card K : ℝ) := by rw [hK]; push_cast; linarith
      have : 320 ≤ Fintype.card K := by exact_mod_cast this
      omega
    calc (1 / 2 : ℝ) ^ (Fintype.card K / 2) ≤ (1 / 2) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) this
      _ = 1 / 4 := by norm_num
  linarith

end graph

end MonotoneRealSat

#print axioms MonotoneRealSat.gate_step
#print axioms MonotoneRealSat.invariant
#print axioms MonotoneRealSat.closure_a
#print axioms MonotoneRealSat.closure_b
#print axioms MonotoneRealSat.closure_b_add
#print axioms MonotoneRealSat.closure_b_rand
#print axioms MonotoneRealSat.graphbound
#print axioms MonotoneRealSat.amplitude_blocks
