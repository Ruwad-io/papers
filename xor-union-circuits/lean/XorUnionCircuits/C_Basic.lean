import XorUnionCircuits.C_Sidon

set_option linter.style.longLine false

open Finset

namespace XorUnionCircuits

/-! ## Words of `𝔽₂^N`: weight, Sidon sets of distance `d` (`def:sidon`, `lem:fourwords`, `lem:image`) -/

section words

variable {N : ℕ}

/-- Hamming weight `|x|`. -/
def wt (x : Fin N → ZMod 2) : ℕ := (univ.filter fun i => x i ≠ 0).card

theorem wt_eq_zero {x : Fin N → ZMod 2} : wt x = 0 ↔ x = 0 := by
  simp only [wt, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, not_not]
  exact ⟨fun h => funext h, fun h i => by simp [h]⟩

theorem add_self' (x : Fin N → ZMod 2) : x + x = 0 := zmod2_add_self x

theorem add_eq_zero_iff' {x y : Fin N → ZMod 2} : x + y = 0 ↔ x = y := by
  constructor
  · intro h; exact Circuit.eq_of_add_eq_zero' (V := Fin N → ZMod 2) h
  · rintro rfl; exact add_self' x

/-- **`def:sidon`, second part.** `T` is a Sidon set of distance `d`: a Sidon set with (P1) and (P2). -/
def SidonDist (T : Set (Fin N → ZMod 2)) (d : ℕ) : Prop :=
  IsSidon T ∧
  (∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → d ≤ wt (t + t')) ∧
  (∀ t₁ ∈ T, ∀ t₂ ∈ T, ∀ t₃ ∈ T, ∀ t₄ ∈ T, t₁ ≠ t₂ → t₁ ≠ t₃ → t₁ ≠ t₄ → t₂ ≠ t₃ → t₂ ≠ t₄ →
    t₃ ≠ t₄ → d ≤ wt (t₁ + t₂ + t₃ + t₄))

/-- Text after `def:sidon`: for `d ≥ 1`, (P2) alone implies the Sidon property. -/
theorem sidon_of_P2 {T : Set (Fin N → ZMod 2)} {d : ℕ} (hd : 1 ≤ d)
    (hP2 : ∀ t₁ ∈ T, ∀ t₂ ∈ T, ∀ t₃ ∈ T, ∀ t₄ ∈ T, t₁ ≠ t₂ → t₁ ≠ t₃ → t₁ ≠ t₄ → t₂ ≠ t₃ →
      t₂ ≠ t₄ → t₃ ≠ t₄ → d ≤ wt (t₁ + t₂ + t₃ + t₄)) : IsSidon T := by
  intro t₁ h₁ t₂ h₂ t₃ h₃ t₄ h₄ hne hs
  have h0 : t₁ + t₂ + t₃ + t₄ = 0 := by
    rw [add_assoc, ← hs, ← add_assoc]; rw [add_assoc]; exact add_self' (t₁ + t₂)
  by_contra hc
  push Not at hc
  have e1 : t₁ ≠ t₃ := fun h => by
    subst h; exact hc.1 rfl (add_left_cancel hs)
  have e2 : t₁ ≠ t₄ := fun h => by
    subst h; exact hc.2 rfl (by have := hs; rw [add_comm t₃] at this; exact add_left_cancel this)
  have e3 : t₂ ≠ t₃ := fun h => by
    subst h; apply hc.2 _ rfl
    have := hs; rw [add_comm t₁] at this; exact add_left_cancel this
  have e4 : t₂ ≠ t₄ := fun h => by
    subst h; apply hc.1 _ rfl
    exact add_right_cancel hs
  have e5 : t₃ ≠ t₄ := fun h => by
    subst h; rw [zmod2_add_self] at hs; exact hne (add_eq_zero_iff'.1 hs)
  have := hP2 t₁ h₁ t₂ h₂ t₃ h₃ t₄ h₄ hne e1 e2 e3 e4 e5
  rw [h0, (wt_eq_zero).2 rfl] at this; omega

/-- Text after `def:sidon`: subsets of Sidon sets of distance `d` are Sidon sets of distance `d`. -/
theorem SidonDist.mono {T T' : Set (Fin N → ZMod 2)} {d : ℕ} (h : SidonDist T d) (hs : T' ⊆ T) :
    SidonDist T' d :=
  ⟨Circuit.sidon_mono h.1 hs, fun t ht t' ht' => h.2.1 t (hs ht) t' (hs ht'),
    fun t₁ h₁ t₂ h₂ t₃ h₃ t₄ h₄ => h.2.2 t₁ (hs h₁) t₂ (hs h₂) t₃ (hs h₃) t₄ (hs h₄)⟩

/-- **`lem:fourwords`.** -/
theorem four_words {T : Set (Fin N → ZMod 2)} {d : ℕ} (hT : SidonDist T d) {A B C D : Fin N → ZMod 2}
    (hA : A ∈ T) (hB : B ∈ T) (hC : C ∈ T) (hD : D ∈ T) (hw : wt (A + B + C + D) < d) :
    (A = B ∧ C = D) ∨ (A = C ∧ B = D) ∨ (A = D ∧ B = C) := by
  have P1 : ∀ x ∈ T, ∀ y ∈ T, wt (x + y) < d → x = y := fun x hx y hy h => by
    by_contra hne; have := hT.2.1 x hx y hy hne; omega
  by_cases hAB : A = B
  · subst hAB; left; refine ⟨rfl, P1 C hC D hD ?_⟩
    rwa [zmod2_add_self, zero_add] at hw
  by_cases hAC : A = C
  · subst hAC; right; left; refine ⟨rfl, P1 B hB D hD ?_⟩
    rwa [show A + B + A + D = B + D + (A + A) by abel, zmod2_add_self, add_zero] at hw
  by_cases hAD : A = D
  · subst hAD; right; right; refine ⟨rfl, P1 B hB C hC ?_⟩
    rwa [show A + B + C + A = B + C + (A + A) by abel, zmod2_add_self, add_zero] at hw
  by_cases hBC : B = C
  · subst hBC; right; right; refine ⟨P1 A hA D hD ?_, rfl⟩
    rwa [show A + B + B + D = A + D + (B + B) by abel, zmod2_add_self, add_zero] at hw
  by_cases hBD : B = D
  · subst hBD; right; left; refine ⟨P1 A hA C hC ?_, rfl⟩
    rwa [show A + B + C + B = A + C + (B + B) by abel, zmod2_add_self, add_zero] at hw
  by_cases hCD : C = D
  · subst hCD; left; refine ⟨P1 A hA B hB ?_, rfl⟩
    rwa [add_assoc, zmod2_add_self, add_zero] at hw
  have := hT.2.2 A hA B hB C hC D hD hAB hAC hAD hBC hBD hCD
  omega

/-- **`lem:image`.** If `S ⊆ 𝔽₂^k` is a Sidon set and `E` is linear and injective with an image of minimum
distance `d`, then `E(S)` is a Sidon set of distance `d`. -/
theorem image_sidonDist {k : ℕ} {S : Set (Fin k → ZMod 2)} (hS : IsSidon S)
    (E : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)) (hE : Function.Injective E) {d : ℕ}
    (hd : ∀ v, v ≠ 0 → d ≤ wt (E v)) : SidonDist (E '' S) d := by
  refine ⟨sidon_image E.toAddMonoidHom hE hS, ?_, ?_⟩
  · rintro _ ⟨s₁, -, rfl⟩ _ ⟨s₂, -, rfl⟩ hne
    rw [← map_add]
    exact hd _ (fun h => hne (by rw [add_eq_zero_iff'.1 h]))
  · rintro _ ⟨s₁, h₁, rfl⟩ _ ⟨s₂, h₂, rfl⟩ _ ⟨s₃, h₃, rfl⟩ _ ⟨s₄, h₄, rfl⟩ n12 n13 n14 n23 n24 n34
    rw [← map_add, ← map_add, ← map_add]
    apply hd
    intro h0
    have hs : s₁ + s₂ = s₃ + s₄ := add_eq_zero_iff'.1 (by rw [← add_assoc]; exact h0)
    rcases hS s₁ h₁ s₂ h₂ s₃ h₃ s₄ h₄ (fun h => n12 (by rw [h])) hs with ⟨h, -⟩ | ⟨h, -⟩
    · exact n13 (by rw [h])
    · exact n14 (by rw [h])


/-! ### `lem:var` -/

/-- `Var(A)`: the coordinates on which two words of `A` differ. -/
def Var (A : Finset (Fin N → ZMod 2)) : Finset (Fin N) :=
  univ.filter fun i => ∃ a ∈ A, ∃ a' ∈ A, a i ≠ a' i

/-- The coordinate projection `π_I`. -/
def proj (I : Finset (Fin N)) (x : Fin N → ZMod 2) : I → ZMod 2 := fun i => x i

/-- **`lem:var`.** For nonempty `A, B`: `π_I(A ⊕ B) = π_I(A) ⊕ π_I(B)`; `Var(A ⊕ B) = Var(A) ∪ Var(B)`;
`Var(A) ⊆ Var(B)` if `A ⊆ B`. -/
theorem lem_var (A B : Finset (Fin N → ZMod 2)) (hA : A.Nonempty) (hB : B.Nonempty) (I : Finset (Fin N)) :
    ((image₂ (fun a b : Fin N → ZMod 2 => a + b) A B).image (proj I) : Finset (I → ZMod 2)) =
      image₂ (· + ·) (A.image (proj I)) (B.image (proj I)) ∧
    Var (image₂ (· + ·) A B) = Var A ∪ Var B ∧ (A ⊆ B → Var A ⊆ Var B) := by
  refine ⟨?_, ?_, ?_⟩
  · exact image_image₂_distrib (fun a b => rfl)
  · ext i
    simp only [Var, mem_filter, mem_univ, true_and, mem_union, mem_image₂]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, _, ⟨a', ha', b', hb', rfl⟩, hne⟩
      by_contra hc
      push Not at hc
      apply hne
      simp only [Pi.add_apply]
      rw [hc.1 a ha a' ha', hc.2 b hb b' hb']
    · rintro (⟨a, ha, a', ha', hne⟩ | ⟨b, hb, b', hb', hne⟩)
      · obtain ⟨b, hb⟩ := hB
        exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, a' + b, ⟨a', ha', b, hb, rfl⟩, by
          simp only [Pi.add_apply]; intro h; exact hne (add_right_cancel h)⟩
      · obtain ⟨a, ha⟩ := hA
        exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, a + b', ⟨a, ha, b', hb', rfl⟩, by
          simp only [Pi.add_apply]; intro h; exact hne (add_left_cancel h)⟩
  · intro hAB i
    simp only [Var, mem_filter, mem_univ, true_and]
    rintro ⟨a, ha, a', ha', h⟩
    exact ⟨a, hAB ha, a', hAB ha', h⟩

/-! ### `lem:row` -/

/-- The unit vectors `U_n = {𝟙_p}`. -/
def unitVecs (n : ℕ) : Set (Fin n → ZMod 2) := Set.range fun p => Pi.single p 1

theorem single_add_single_apply {n : ℕ} (p q i : Fin n) :
    (Pi.single p (1 : ZMod 2) + Pi.single q 1 : Fin n → ZMod 2) i =
      (if i = p then 1 else 0) + (if i = q then 1 else 0) := by
  simp [Pi.single_apply]

/-- The unit vectors form a Sidon set. -/
theorem unitVecs_sidon (n : ℕ) : IsSidon (unitVecs n) := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ _ ⟨r, rfl⟩ _ ⟨t, rfl⟩ hne hs
  have hpq : p ≠ q := fun h => hne (by rw [h])
  have key := fun i => congrFun hs i
  simp only [single_add_single_apply] at key
  have kp := key p; have kq := key q
  simp only [if_neg hpq, if_neg (Ne.symm hpq), add_zero, zero_add] at kp kq
  have hp : p = r ∨ p = t := by
    by_contra h; push Not at h
    rw [if_neg h.1, if_neg h.2] at kp; norm_num at kp
  have hq : q = r ∨ q = t := by
    by_contra h; push Not at h
    rw [if_neg h.1, if_neg h.2] at kq; norm_num at kq
  rcases hp with rfl | rfl
  · have : q = t := hq.resolve_left (Ne.symm hpq)
    subst this; left; exact ⟨rfl, rfl⟩
  · have : q = r := hq.resolve_right (Ne.symm hpq)
    subst this; right; exact ⟨rfl, rfl⟩

/-- **`lem:row`.** Let `X, Y` be nonempty with `X ⊕ Y ⊆ U_n`. (i) If `|X|, |Y| ≥ 2`, then `X = {a, a+z}`,
`Y = {b, b+z}` with `z = 𝟙_p + 𝟙_q`, `p ≠ q`, and `X ⊕ Y = {𝟙_p, 𝟙_q}`. (ii) If `X` is an affine subspace,
then `|X| ≤ 2`. -/
theorem lem_row {n : ℕ} (X Y : Finset (Fin n → ZMod 2)) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, x + y ∈ unitVecs n) :
    ((2 ≤ X.card → 2 ≤ Y.card → ∃ a b : Fin n → ZMod 2, ∃ p q : Fin n, p ≠ q ∧
        X = {a, a + (Pi.single p 1 + Pi.single q 1)} ∧ Y = {b, b + (Pi.single p 1 + Pi.single q 1)} ∧
        image₂ (· + ·) X Y = {Pi.single p 1, Pi.single q 1})) ∧
    (∀ A : AffineSubspace (ZMod 2) (Fin n → ZMod 2), (A : Set (Fin n → ZMod 2)) = ↑X → X.card ≤ 2) := by
  have hXY' : ∀ x ∈ X, ∀ y ∈ Y, x + y + 0 ∈ unitVecs n := fun x hx y hy => by
    rw [add_zero]; exact hXY x hx y hy
  refine ⟨fun h2X h2Y => ?_, fun A hA => ?_⟩
  · rcases sidon_rigid zmod2_add_self (unitVecs_sidon n) hX hY hXY' with h | h | ⟨a, b, z, hz, rfl, rfl⟩
    · omega
    · omega
    obtain ⟨p, hp⟩ := hXY a (by simp) b (by simp)
    obtain ⟨q, hq⟩ := hXY (a + z) (by simp) b (by simp)
    simp only at hp hq
    have hzpq : z = Pi.single p 1 + Pi.single q 1 := by
      rw [hp, hq, show a + b + (a + z + b) = z + (a + a) + (b + b) by abel, add_self', add_self',
        add_zero, add_zero]
    have hpq : p ≠ q := by
      intro h; subst h; apply hz; rw [hzpq]; exact add_self' _
    refine ⟨a, b, p, q, hpq, by rw [hzpq], by rw [hzpq], ?_⟩
    ext x
    simp only [mem_image₂, mem_insert, mem_singleton]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv]
      · left; exact hp.symm
      · right; rw [hq]; abel
      · right; rw [hq]
      · left; rw [hp, show a + z + (b + z) = a + b + (z + z) by abel, add_self', add_zero]
    · rintro (rfl | rfl)
      · exact ⟨a, Or.inl rfl, b, Or.inl rfl, hp.symm⟩
      · exact ⟨a + z, Or.inr rfl, b, Or.inl rfl, hq.symm⟩
  · obtain ⟨y, hy⟩ := hY
    have hS : ∀ s ∈ A, s + y ∈ unitVecs n := fun s hs =>
      hXY s (by rw [← Finset.mem_coe, ← hA]; exact hs) y hy
    have h := sidon_affine (unitVecs_sidon n) A y hS
    rw [hA, Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h

end words

/-! ## Contexts: `lem:context` (b), (c) and `lem:sidon-live` (c), (d) -/

namespace Circuit

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]

omit [DecidableEq V] in
theorem empty_affine : ∃ A : AffineSubspace (ZMod 2) V, (A : Set V) = ((∅ : Finset V) : Set V) :=
  ⟨⊥, by simp⟩

/-- `Φ[f ↦ ∅]`: node `f` becomes a leaf labelled `∅`. -/
def kill (C : Circuit V) (f : ℕ) : Circuit V where
  size := C.size
  gate := fun k => if k = f then .leaf ∅ empty_affine else C.gate k
  out := C.out
  out_lt := C.out_lt
  acyc := by
    intro k hk i j h
    by_cases hkf : k = f
    · simp [hkf] at h
    · simp only [hkf, ite_false] at h; exact C.acyc k hk i j h

omit [DecidableEq V] in
theorem kill_gate {C : Circuit V} {f k : ℕ} (h : k ≠ f) : (C.kill f).gate k = C.gate k := by
  simp [kill, h]

/-- **`lem:context`(c).** The set produced by `Φ[f ↦ ∅]` is contained in `S_out`; in fact `S'_g ⊆ S_g` for
every node. -/
theorem kill_S_sub (C : Circuit V) (f : ℕ) : ∀ k < C.size, (C.kill f).S k ⊆ C.S k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  by_cases hkf : k = f
  · have : (C.kill f).gate k = .leaf ∅ empty_affine := by simp [kill, hkf]
    rw [(C.kill f).S_leaf this]; exact empty_subset _
  rcases hg : C.gate k with ⟨L, hL⟩ | ⟨i, j⟩ | ⟨i, j⟩
  · rw [C.S_leaf hg, (C.kill f).S_leaf ((kill_gate hkf).trans hg)]
  · have hij := C.acyc k hk i j (Or.inl hg)
    rw [C.S_union hk hg, (C.kill f).S_union hk ((kill_gate hkf).trans hg)]
    exact union_subset_union (ih i hij.1 (by omega)) (ih j hij.2 (by omega))
  · have hij := C.acyc k hk i j (Or.inr hg)
    rw [C.S_sum hk hg, (C.kill f).S_sum hk ((kill_gate hkf).trans hg)]
    exact image₂_subset (ih i hij.1 (by omega)) (ih j hij.2 (by omega))

theorem kill_produces_sub (C : Circuit V) (f : ℕ) : (C.kill f).produces ⊆ C.produces :=
  C.kill_S_sub f C.out C.out_lt

theorem kill_aux (C : Circuit V) (f : ℕ) : ∀ g < C.size, ∀ c, C.InCtx g c → ∀ x ∈ C.S g,
    x ∉ (C.kill f).S g → ∃ y ∈ C.S f, ∃ c', C.InCtx f c' ∧ x + c = y + c' := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro hg c hc x hx hx'
  by_cases hgf : g = f
  · subst hgf; exact ⟨x, hx, c, hc, rfl⟩
  rcases hgate : C.gate g with ⟨L, hL⟩ | ⟨i, j⟩ | ⟨i, j⟩
  · rw [C.S_leaf hgate] at hx
    rw [(C.kill f).S_leaf ((kill_gate hgf).trans hgate)] at hx'
    exact absurd hx hx'
  · have hij := C.acyc g hg i j (Or.inl hgate)
    rw [C.S_union hg hgate] at hx
    rw [(C.kill f).S_union hg ((kill_gate hgf).trans hgate)] at hx'
    rcases mem_union.1 hx with hx | hx
    · exact ih i hij.1 (by omega) c (.unionL hg hgate hc ⟨x, hx⟩) x hx
        (fun h => hx' (mem_union_left _ h))
    · exact ih j hij.2 (by omega) c (.unionR hg hgate hc ⟨x, hx⟩) x hx
        (fun h => hx' (mem_union_right _ h))
  · have hij := C.acyc g hg i j (Or.inr hgate)
    rw [C.S_sum hg hgate] at hx
    rw [(C.kill f).S_sum hg ((kill_gate hgf).trans hgate)] at hx'
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_image₂.1 hx
    by_cases ha' : a ∈ (C.kill f).S i
    · have hb' : b ∉ (C.kill f).S j := fun h => hx' (mem_image₂_of_mem ha' h)
      obtain ⟨y, hy, c', hc', e⟩ := ih j hij.2 (by omega) (c + a) (.sumR hg hgate hc ha ⟨b, hb⟩) b hb hb'
      exact ⟨y, hy, c', hc', by rw [← e]; abel⟩
    · obtain ⟨y, hy, c', hc', e⟩ := ih i hij.1 (by omega) (c + b) (.sumL hg hgate hc hb ⟨a, ha⟩) a ha ha'
      exact ⟨y, hy, c', hc', by rw [← e]; abel⟩

/-- **`lem:context`(b).** Every word of `S_out` that is not produced by `Φ[f ↦ ∅]` belongs to `S_f ⊕ C_f`. -/
theorem kill_compl (C : Circuit V) (f : ℕ) {x : V} (hx : x ∈ C.produces) (hx' : x ∉ (C.kill f).produces) :
    ∃ y ∈ C.S f, ∃ c, C.InCtx f c ∧ x = y + c := by
  obtain ⟨y, hy, c, hc, e⟩ := C.kill_aux f C.out C.out_lt 0 .out x hx hx'
  exact ⟨y, hy, c, hc, by rw [← e, add_zero]⟩

/-- **`lem:sidon-live`(c).** If `g` is a live `∪`-node, every input with a nonempty set is live and
`C_g ⊆ C_{g_i}`. -/
theorem live_union {C : Circuit V} {g i j : ℕ} (hg : g < C.size) (hgate : C.gate g = .union i j) :
    ((C.S i).Nonempty → ∀ c, C.InCtx g c → C.InCtx i c) ∧
    ((C.S j).Nonempty → ∀ c, C.InCtx g c → C.InCtx j c) :=
  ⟨fun hi _ hc => .unionL hg hgate hc hi, fun hj _ hc => .unionR hg hgate hc hj⟩

/-- **`lem:sidon-live`(d).** If `g` is a live `⊕`-node, both inputs are live, `C_g ⊕ S_{g₂} ⊆ C_{g₁}` and
`C_g ⊕ S_{g₁} ⊆ C_{g₂}`. -/
theorem live_sum {C : Circuit V} {g i j : ℕ} (hg : g < C.size) (hgate : C.gate g = .sum i j)
    (hne : (C.S g).Nonempty) :
    (C.S i).Nonempty ∧ (C.S j).Nonempty ∧
    (∀ c, C.InCtx g c → ∀ y ∈ C.S j, C.InCtx i (c + y)) ∧
    (∀ c, C.InCtx g c → ∀ y ∈ C.S i, C.InCtx j (c + y)) := by
  rw [C.S_sum hg hgate] at hne
  have hi := (image₂_nonempty_iff.1 hne).1
  have hj := (image₂_nonempty_iff.1 hne).2
  exact ⟨hi, hj, fun c hc y hy => .sumL hg hgate hc hy hi, fun c hc y hy => .sumR hg hgate hc hy hj⟩

end Circuit

end XorUnionCircuits

#print axioms XorUnionCircuits.sidon_of_P2
#print axioms XorUnionCircuits.SidonDist.mono
#print axioms XorUnionCircuits.four_words
#print axioms XorUnionCircuits.image_sidonDist
#print axioms XorUnionCircuits.lem_var
#print axioms XorUnionCircuits.unitVecs_sidon
#print axioms XorUnionCircuits.lem_row
#print axioms XorUnionCircuits.Circuit.kill_produces_sub
#print axioms XorUnionCircuits.Circuit.kill_compl
#print axioms XorUnionCircuits.Circuit.live_union
#print axioms XorUnionCircuits.Circuit.live_sum
