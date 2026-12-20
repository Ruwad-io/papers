/-
# Article D — `lem:countfin` (counting at a finite level, `p = 3`)

`linesIn S = 𝓛(S)`, `deg S x = d_S(x)`. The proof is the isolation argument of `lem:count`
(case `p = 3`), with the random choice of `(A, t)` (`A` a uniform `j`-dimensional subspace of
`𝔽_3^{3k}`, `t` uniform) replaced by double counting over all pairs `(A, t)`; the probabilities are
computed in `D_Grass`.
-/
import CompleteInstances.D_Grass
import CompleteInstances.D_Sigma

open Finset Module

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace CompleteInstances

section LinesIn

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- `𝓛(S)`: the lines contained in `S`. -/
noncomputable def linesIn (S : Finset G) : Finset (Finset G) := by
  classical exact S.powerset.filter IsLine

lemma mem_linesIn {S ℓ : Finset G} : ℓ ∈ linesIn S ↔ ℓ ⊆ S ∧ IsLine ℓ := by
  unfold linesIn; simp

/-- `d_S(x)`: the number of lines of `𝓛(S)` through `x`. -/
noncomputable def deg (S : Finset G) (x : G) : ℕ := ((linesIn S).filter (x ∈ ·)).card

lemma linesIn_mono {S S' : Finset G} (h : S ⊆ S') : linesIn S ⊆ linesIn S' := by
  intro ℓ hℓ; rw [mem_linesIn] at hℓ ⊢; exact ⟨hℓ.1.trans h, hℓ.2⟩

lemma IsLine.card_eq {ℓ : Finset G} (h : IsLine ℓ) : ℓ.card = 3 := by
  obtain ⟨x, y, z, h1, h2, h3, rfl, -⟩ := h
  exact card_eq_three.2 ⟨x, y, z, h1, h2, h3, rfl⟩

lemma third_eq {x y z : G} (hs : x + y + z = 0) : z = -x - y := by
  calc z = (x + y + z) - x - y := by abel
    _ = -x - y := by rw [hs]; abel

/-- A line through two distinct points `a, b` is `{a, b, -a-b}`. -/
lemma IsLine.eq_of_mem {ℓ : Finset G} (h : IsLine ℓ) {a b : G} (ha : a ∈ ℓ) (hb : b ∈ ℓ)
    (hab : a ≠ b) : ℓ = {a, b, -a - b} := by
  obtain ⟨x, y, z, h1, h2, h3, rfl, hs⟩ := h
  have ez := third_eq hs
  have ey : y = -x - z := by
    have : x + z + y = 0 := by rw [← hs]; abel
    exact third_eq this
  have ex : x = -y - z := by
    have : y + z + x = 0 := by rw [← hs]; abel
    exact third_eq this
  simp only [mem_insert, mem_singleton] at ha hb
  have fin : ∀ p q r : G, ({x, y, z} : Finset G) = {p, q, r} →
      ({x, y, z} : Finset G) = {p, q, r} := fun _ _ _ h => h
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] <;>
    first
    | exact absurd (ha.trans hb.symm) hab
    | skip
  · rw [show -x - y = z by rw [ez]]
  · rw [show -x - z = y by rw [ey]]; ext w; simp only [mem_insert, mem_singleton]; tauto
  · rw [show -y - x = z by rw [ez]; abel]; ext w; simp only [mem_insert, mem_singleton]; tauto
  · rw [show -y - z = x by rw [ex]]; ext w; simp only [mem_insert, mem_singleton]; tauto
  · rw [show -z - x = y by rw [ey]; abel]; ext w; simp only [mem_insert, mem_singleton]; tauto
  · rw [show -z - y = x by rw [ex]; abel]; ext w; simp only [mem_insert, mem_singleton]; tauto

/-- Two lines with two common points are equal. -/
lemma IsLine.eq_of_two {ℓ ℓ' : Finset G} (h : IsLine ℓ) (h' : IsLine ℓ') {a b : G} (ha : a ∈ ℓ)
    (hb : b ∈ ℓ) (ha' : a ∈ ℓ') (hb' : b ∈ ℓ') (hab : a ≠ b) : ℓ = ℓ' := by
  rw [h.eq_of_mem ha hb hab, h'.eq_of_mem ha' hb' hab]

/-- In exponent `3`, `{u, y, -u-y}` is a line as soon as `y ≠ u`. -/
lemma isLine_of_ne (h3 : ∀ x : G, x + x + x = 0) {u y : G} (h : u ≠ y) : IsLine {u, y, -u - y} := by
  have e1 : -u - y ≠ u := by
    intro e; apply h
    have hy : y = -u - (-u - y) := by abel
    rw [e] at hy
    rw [hy]; have := h3 u
    calc u = u - (u + u + u) := by rw [this]; abel
      _ = -u - u := by abel
  have e2 : -u - y ≠ y := by
    intro e; apply h
    have : u = -y - y := by
      calc u = -(-u - y) - y := by abel
        _ = -y - y := by rw [e]
    rw [this]; have := h3 y
    calc -y - y = -y - y + (y + y + y) := by rw [this]; abel
      _ = y := by abel
  exact ⟨u, y, -u - y, h, e1.symm, e2.symm, rfl, by abel⟩

/-- Handshake: `Σ_{x ∈ S} d_S(x) = 3 |𝓛(S)|`. -/
lemma sum_deg (S : Finset G) : ∑ x ∈ S, deg S x = 3 * (linesIn S).card := by
  unfold deg
  simp only [card_filter]
  rw [sum_comm]
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl (fun ℓ hℓ => ?_)
  rw [mem_linesIn] at hℓ
  rw [← card_filter, ← hℓ.2.card_eq]
  congr 1
  ext x; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hℓ.1 h

/-- `|{y ∈ S : -u-y ∈ S}| ≤ 2 d_S(u) + 1` (exponent `3`). -/
lemma card_pair_le (h3 : ∀ x : G, x + x + x = 0) {S : Finset G} {u : G} (hu : u ∈ S) :
    (S.filter (fun y => -u - y ∈ S)).card ≤ 2 * deg S u + 1 := by
  classical
  have hsub : S.filter (fun y => -u - y ∈ S) ⊆
      insert u (((linesIn S).filter (u ∈ ·)).biUnion (fun ℓ => ℓ.erase u)) := by
    intro y hy
    rw [mem_filter] at hy
    by_cases e : y = u
    · rw [e]; exact mem_insert_self _ _
    · apply mem_insert_of_mem
      rw [mem_biUnion]
      refine ⟨{u, y, -u - y}, ?_, ?_⟩
      · rw [mem_filter, mem_linesIn]
        refine ⟨⟨?_, isLine_of_ne h3 (Ne.symm e)⟩, by simp⟩
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact hu
        · exact hy.1
        · exact hy.2
      · simp [e]
  calc (S.filter (fun y => -u - y ∈ S)).card
      ≤ (insert u (((linesIn S).filter (u ∈ ·)).biUnion (fun ℓ => ℓ.erase u))).card :=
        card_le_card hsub
    _ ≤ (((linesIn S).filter (u ∈ ·)).biUnion (fun ℓ => ℓ.erase u)).card + 1 := card_insert_le _ _
    _ ≤ (∑ ℓ ∈ (linesIn S).filter (u ∈ ·), (ℓ.erase u).card) + 1 := by
        gcongr; exact card_biUnion_le
    _ = 2 * deg S u + 1 := by
        congr 1
        rw [deg, mul_comm, ← smul_eq_mul, ← sum_const]
        refine sum_congr rfl (fun ℓ hℓ => ?_)
        rw [mem_filter, mem_linesIn] at hℓ
        rw [card_erase_of_mem hℓ.2, hℓ.1.2.card_eq]

end LinesIn

/-! ## Pulling back induced matchings along an injective map -/

section Pull

variable {H : Type*} [AddCommGroup H] [DecidableEq H]

/-- A family of pairwise disjoint lines of `H` inside the image of an injective map `G' → H`, such
that every line of `H` covered by the family belongs to it, has at most `m(G')` members. -/
theorem card_le_mG_of_pull {G' : Type*} [AddCommGroup G'] [Fintype G'] [DecidableEq G']
    (φ : G' →+ H) (hφ : Function.Injective φ) (M : Finset (Finset H))
    (hline : ∀ L ∈ M, IsLine L) (hrange : ∀ L ∈ M, ∀ x ∈ L, ∃ g, φ g = x)
    (hdisj : ∀ L ∈ M, ∀ L' ∈ M, L ≠ L' → Disjoint L L')
    (hind : ∀ ℓ, IsLine ℓ → (∀ x ∈ ℓ, ∃ L ∈ M, x ∈ L) → ℓ ∈ M) : M.card ≤ mG G' := by
  classical
  set M' := (univ : Finset (Finset G')).filter (fun ℓ => IsLine ℓ ∧ ℓ.image φ ∈ M)
  have himg : Function.Injective fun ℓ : Finset G' => ℓ.image φ := Finset.image_injective hφ
  have hcard : M'.card = M.card := by
    refine card_nbij (fun ℓ => ℓ.image φ) (fun ℓ hℓ => ?_) (fun a _ b _ h => himg h) ?_
    · simp only [M', coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hℓ
      exact hℓ.2
    · intro L hL
      obtain ⟨ℓ, -, hl, he⟩ := isLine_of_map φ hφ (hline L hL) (X := univ)
        (fun x hx => by obtain ⟨g, hg⟩ := hrange L hL x hx; exact ⟨g, mem_univ _, hg⟩)
      refine ⟨ℓ, ?_, he⟩
      simp only [M', coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
      exact ⟨hl, he ▸ hL⟩
  rw [← hcard]
  apply le_mG
  refine ⟨fun ℓ hℓ => (mem_filter.1 hℓ).2.1, fun ℓ hℓ ℓ' hℓ' hne => ?_, fun ℓ hl hcov => ?_⟩
  · rw [← disjoint_image hφ]
    exact hdisj _ (mem_filter.1 hℓ).2.2 _ (mem_filter.1 hℓ').2.2 (fun e => hne (himg e))
  · simp only [M', mem_filter, mem_univ, true_and]
    refine ⟨hl, hind _ (hl.map φ hφ) (fun x hx => ?_)⟩
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hx
    obtain ⟨ℓ', hℓ', hgℓ'⟩ := hcov g hg
    exact ⟨_, (mem_filter.1 hℓ').2.2, mem_image_of_mem _ hgℓ'⟩

end Pull

/-! ## Lines in exponent 3, kept lines -/

section Kept

open Classical

variable {H : Type*} [AddCommGroup H] [Module (ZMod 3) H] [Fintype H] [DecidableEq H]

lemma h3mod (x : H) : x + x + x = 0 := by
  have : ((3 : ZMod 3)) • x = 0 := by rw [show (3 : ZMod 3) = 0 from rfl, zero_smul]
  rw [← this]
  rw [show (3 : ZMod 3) = 1 + 1 + 1 by rfl, add_smul, add_smul, one_smul]

lemma eq_of_sub_three {X Y x : H} (h : X - Y = x + x + x) : X = Y := by
  rw [h3mod] at h; exact sub_eq_zero.1 h

/-- The points of a line through `a ≠ b` are `a + i (b - a)`, `i ∈ 𝔽_3`. -/
lemma line_param {L : Finset H} (hL : IsLine L) {a b : H} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    (∀ P ∈ L, ∃ i : ZMod 3, P = a + i • (b - a)) ∧ ∀ i : ZMod 3, a + i • (b - a) ∈ L := by
  rw [hL.eq_of_mem ha hb hab]
  have e2 : a + (2 : ZMod 3) • (b - a) = -a - b := by
    rw [show (2 : ZMod 3) = 1 + 1 by rfl, add_smul, one_smul]
    exact eq_of_sub_three (x := b) (by abel)
  refine ⟨fun P hP => ?_, fun i => ?_⟩
  · simp only [mem_insert, mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, e2.symm⟩
  · have hi : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases hi i with rfl | rfl | rfl
    · simp
    · simp
    · rw [e2]; simp

lemma line_add_smul {L : Finset H} (hL : IsLine L) {a b : H} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b)
    {P : H} (hP : P ∈ L) (s : ZMod 3) : P + s • (b - a) ∈ L := by
  obtain ⟨i, rfl⟩ := (line_param hL ha hb hab).1 P hP
  rw [add_assoc, ← add_smul]
  exact (line_param hL ha hb hab).2 _

/-- `L` is kept by `(A, t)`: `L ⊆ t + A`. -/
def Kept (A : Submodule (ZMod 3) H) (t : H) (L : Finset H) : Prop := ∀ P ∈ L, P - t ∈ A

lemma kept_iff {L : Finset H} (hL : IsLine L) {a b : H} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b)
    (A : Submodule (ZMod 3) H) (t : H) : Kept A t L ↔ a - t ∈ A ∧ b - a ∈ A := by
  constructor
  · intro h
    refine ⟨h a ha, ?_⟩
    have : b - a = (b - t) - (a - t) := by abel
    rw [this]; exact A.sub_mem (h b hb) (h a ha)
  · rintro ⟨h1, h2⟩ P hP
    obtain ⟨i, rfl⟩ := (line_param hL ha hb hab).1 P hP
    have : a + i • (b - a) - t = (a - t) + i • (b - a) := by abel
    rw [this]; exact A.add_mem h1 (A.smul_mem i h2)

lemma card_shift (A : Submodule (ZMod 3) H) (a : H) :
    (univ.filter (fun t => a - t ∈ A)).card = 3 ^ finrank (ZMod 3) A := by
  classical
  have e := card_sub_eq (K := ZMod 3) A
  rw [ZMod.card] at e
  rw [← e]
  refine card_nbij (fun t => a - t) (fun t ht => by simpa using ht) (fun x _ y _ h => by simpa using h)
    (fun u hu => ⟨a - u, by simpa using hu, by simp⟩)

/-- `#{(A, t) ∈ Gr j × H : a - t ∈ A, R A} = 3^j · #{A ∈ Gr j : R A}`. -/
lemma card_pairs (j : ℕ) (a : H) (R : Submodule (ZMod 3) H → Prop) [DecidablePred R] :
    ((Gr (ZMod 3) H j ×ˢ (univ : Finset H)).filter (fun p => a - p.2 ∈ p.1 ∧ R p.1)).card =
      3 ^ j * ((Gr (ZMod 3) H j).filter R).card := by
  classical
  rw [card_filter, sum_product, card_filter, mul_sum]
  refine sum_congr rfl (fun A hA => ?_)
  by_cases hR : R A
  · simp only [hR, and_true, ite_true, mul_one]
    rw [← card_filter, card_shift, mem_Gr.1 hA]
  · simp [hR]

end Kept

/-! ## The averaging argument -/

section Avg

open Classical

variable {H : Type*} [AddCommGroup H] [Module (ZMod 3) H] [Fintype H] [DecidableEq H]

lemma IsLine.translate {L : Finset H} (hL : IsLine L) (t : H) : IsLine (L.image (· - t)) := by
  obtain ⟨x, y, z, h1, h2, h3, rfl, hs⟩ := hL
  refine ⟨x - t, y - t, z - t, by simpa using h1, by simpa using h2, by simpa using h3,
    by simp [image_insert], ?_⟩
  have : x - t + (y - t) + (z - t) = (x + y + z) - (t + t + t) := by abel
  rw [this, hs, h3mod, sub_zero]

lemma IsLine.translate' {L : Finset H} (hL : IsLine L) (t : H) : IsLine (L.image (· + t)) := by
  have := hL.translate (-t); simpa [sub_eq_add_neg] using this

/-- The lines of `𝓛(X)` other than `L` that meet `L`. -/
noncomputable def nbrs (X L : Finset H) : Finset (Finset H) :=
  (linesIn X).filter (fun L' => L' ≠ L ∧ (L' ∩ L).Nonempty)

/-- The isolated members of `𝒟` for `(A, t)`. -/
noncomputable def isoSet (X : Finset H) (𝒟 : Finset (Finset H)) (A : Submodule (ZMod 3) H) (t : H) :
    Finset (Finset H) :=
  𝒟.filter (fun L => Kept A t L ∧ ∀ L' ∈ linesIn X, L' ≠ L → (L' ∩ L).Nonempty → ¬ Kept A t L')

lemma mG_sub_eq {j : ℕ} {A : Submodule (ZMod 3) H} (hA : A ∈ Gr (ZMod 3) H j) :
    mG A = mp 3 j := by
  unfold mp
  apply mG_congr
  refine (LinearEquiv.ofFinrankEq (R := ZMod 3) A (V 3 j) ?_).toAddEquiv
  rw [mem_Gr.1 hA, Module.finrank_fin_fun]

/-- The isolated lines, translated by `-t`, form an induced matching of `A ≅ 𝔽_3^j`. -/
lemma card_isoSet_le {X : Finset H} {𝒟 : Finset (Finset H)} (h𝒟 : 𝒟 ⊆ linesIn X) {j : ℕ}
    {A : Submodule (ZMod 3) H} (hA : A ∈ Gr (ZMod 3) H j) (t : H) :
    (isoSet X 𝒟 A t).card ≤ mp 3 j := by
  set I := isoSet X 𝒟 A t
  have hI : ∀ L ∈ I, L ∈ 𝒟 ∧ Kept A t L ∧
      ∀ L' ∈ linesIn X, L' ≠ L → (L' ∩ L).Nonempty → ¬ Kept A t L' := fun L hL => by
    simpa [I, isoSet] using hL
  have hinj : Function.Injective fun L : Finset H => L.image (· - t) :=
    Finset.image_injective (sub_left_injective)
  set M := I.image fun L => L.image (· - t)
  have hMc : M.card = I.card := card_image_of_injective _ hinj
  rw [← hMc, ← mG_sub_eq hA]
  have hlX : ∀ L ∈ I, L ∈ linesIn X := fun L hL => h𝒟 (hI L hL).1
  refine card_le_mG_of_pull A.subtype.toAddMonoidHom Subtype.val_injective M ?_ ?_ ?_ ?_
  · intro L' hL'
    obtain ⟨L, hL, rfl⟩ := mem_image.1 hL'
    exact (mem_linesIn.1 (hlX L hL)).2.translate t
  · intro L' hL' x hx
    obtain ⟨L, hL, rfl⟩ := mem_image.1 hL'
    obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hx
    exact ⟨⟨Q - t, (hI L hL).2.1 Q hQ⟩, rfl⟩
  · intro L1' h1 L2' h2 hne
    obtain ⟨L1, hL1, rfl⟩ := mem_image.1 h1
    obtain ⟨L2, hL2, rfl⟩ := mem_image.1 h2
    rw [disjoint_image sub_left_injective]
    rw [Finset.disjoint_iff_ne]
    rintro Q hQ1 _ hQ2 rfl
    have hne' : L2 ≠ L1 := fun e => hne (e ▸ rfl)
    exact (hI L1 hL1).2.2 L2 (hlX L2 hL2) hne' ⟨Q, mem_inter.2 ⟨hQ2, hQ1⟩⟩ (hI L2 hL2).2.1
  · intro ℓ hl hcov
    set ℓ' := ℓ.image (· + t)
    have hl' : IsLine ℓ' := hl.translate' t
    have hpt : ∀ P' ∈ ℓ', ∃ L ∈ I, P' ∈ L := by
      intro P' hP'
      obtain ⟨P, hP, rfl⟩ := mem_image.1 hP'
      obtain ⟨L', hL', hPL'⟩ := hcov P hP
      obtain ⟨L, hL, rfl⟩ := mem_image.1 hL'
      obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hPL'
      exact ⟨L, hL, by simpa using hQ⟩
    have hX : ℓ' ∈ linesIn X := by
      refine mem_linesIn.2 ⟨fun P' hP' => ?_, hl'⟩
      obtain ⟨L, hL, hP'L⟩ := hpt P' hP'
      exact (mem_linesIn.1 (hlX L hL)).1 hP'L
    have hK : Kept A t ℓ' := by
      intro P' hP'
      obtain ⟨L, hL, hP'L⟩ := hpt P' hP'
      exact (hI L hL).2.1 P' hP'L
    obtain ⟨P0, hP0⟩ : ℓ'.Nonempty := by
      rw [← card_pos, hl'.card_eq]; norm_num
    obtain ⟨L0, hL0, hP0L0⟩ := hpt P0 hP0
    have he : ℓ' = L0 := by
      by_contra hne
      exact (hI L0 hL0).2.2 ℓ' hX hne ⟨P0, mem_inter.2 ⟨hP0, hP0L0⟩⟩ hK
    refine mem_image.2 ⟨L0, hL0, ?_⟩
    rw [← he]
    ext x; simp only [ℓ', mem_image]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; simpa using hb
    · intro hx; exact ⟨x + t, ⟨x, hx, rfl⟩, by simp⟩

/-- The averaging inequality: with `N₀ = #Gr j`, `N₁ = #{A ∋ v}`, `N₂ = #{A ∋ v, w}`, and at most
`B` lines of `𝓛(X)` meeting each member of `𝒟`,
`|𝒟| 3^j N₁ ≤ N₀ 3^n m_3(j) + |𝒟| B 3^j N₂`. -/
theorem avg_core {n j : ℕ} (hH : Fintype.card H = 3 ^ n) (X : Finset H) (𝒟 : Finset (Finset H))
    (h𝒟 : 𝒟 ⊆ linesIn X) (B : ℝ) (hB : ∀ L ∈ 𝒟, ((nbrs X L).card : ℝ) ≤ B)
    {v w : H} (hvw : LinearIndependent (ZMod 3) ![v, w]) :
    (𝒟.card : ℝ) * 3 ^ j * ((Gr (ZMod 3) H j).filter (fun A => v ∈ A)).card ≤
      (Gr (ZMod 3) H j).card * 3 ^ n * mp 3 j +
        𝒟.card * B * 3 ^ j * ((Gr (ZMod 3) H j).filter (fun A => v ∈ A ∧ w ∈ A)).card := by
  set N1 := ((Gr (ZMod 3) H j).filter (fun A => v ∈ A)).card
  set N2 := ((Gr (ZMod 3) H j).filter (fun A => v ∈ A ∧ w ∈ A)).card
  set pairs := Gr (ZMod 3) H j ×ˢ (univ : Finset H)
  set keptS := fun L : Finset H => pairs.filter (fun p => Kept p.1 p.2 L)
  set isoS := fun L : Finset H => pairs.filter (fun p => L ∈ isoSet X 𝒟 p.1 p.2)
  set bothS := fun L L' : Finset H => pairs.filter (fun p => Kept p.1 p.2 L ∧ Kept p.1 p.2 L')
  have hv : v ≠ 0 := hvw.ne_zero 0
  -- the kept count
  have hkept : ∀ L ∈ 𝒟, (keptS L).card = 3 ^ j * N1 := by
    intro L hL
    obtain ⟨x, y, z, hxy, -, -, rfl, -⟩ := (mem_linesIn.1 (h𝒟 hL)).2
    have hL' := (mem_linesIn.1 (h𝒟 hL)).2
    have e : keptS {x, y, z} = pairs.filter (fun p => x - p.2 ∈ p.1 ∧ (y - x ∈ p.1)) := by
      refine filter_congr (fun p _ => ?_)
      exact kept_iff hL' (by simp) (by simp) hxy p.1 p.2
    rw [e]
    refine (card_pairs j x (fun A => y - x ∈ A)).trans ?_
    congr 1
    exact card_Gr_one (sub_ne_zero.2 (Ne.symm hxy)) hv
  -- the count of pairs keeping two meeting lines
  have hboth : ∀ L ∈ 𝒟, ∀ L' ∈ nbrs X L, (bothS L L').card ≤ 3 ^ j * N2 := by
    intro L hL L' hL'
    have hLl := (mem_linesIn.1 (h𝒟 hL)).2
    simp only [nbrs, mem_filter, mem_linesIn] at hL'
    obtain ⟨⟨-, hL'l⟩, hne, ⟨P, hP⟩⟩ := hL'
    rw [mem_inter] at hP
    obtain ⟨P', hP', hPP'⟩ : ∃ P' ∈ L', P' ≠ P := by
      by_contra hcon; push Not at hcon
      have : L' ⊆ {P} := fun Q hQ => by rw [mem_singleton]; exact hcon Q hQ
      have := card_le_card this; rw [hL'l.card_eq] at this; simp at this
    obtain ⟨x, y, z, hxy, -, -, hLe, -⟩ := id hLl
    have hx : x ∈ L := by rw [hLe]; simp
    have hy : y ∈ L := by rw [hLe]; simp
    have hind : LinearIndependent (ZMod 3) ![y - x, P' - P] := by
      refine (LinearIndependent.pair_iff' (sub_ne_zero.2 (Ne.symm hxy))).2 (fun s hs => ?_)
      have hmem : P + s • (y - x) ∈ L := line_add_smul hLl hx hy hxy hP.2 s
      rw [hs, add_sub_cancel] at hmem
      exact hne (hL'l.eq_of_two hLl hP.1 hP' hP.2 hmem (Ne.symm hPP'))
    calc (bothS L L').card
        ≤ (pairs.filter (fun p => x - p.2 ∈ p.1 ∧ (y - x ∈ p.1 ∧ P' - P ∈ p.1))).card := by
          apply card_le_card
          intro p hp
          simp only [bothS, mem_filter] at hp ⊢
          obtain ⟨hp0, h1, h2⟩ := hp
          rw [kept_iff hLl hx hy hxy] at h1
          refine ⟨hp0, h1.1, h1.2, ?_⟩
          have : P' - P = (P' - p.2) - (P - p.2) := by abel
          rw [this]; exact p.1.sub_mem (h2 P' hP') (h2 P hP.1)
      _ = 3 ^ j * N2 := by
          refine (card_pairs j x (fun A => y - x ∈ A ∧ P' - P ∈ A)).trans ?_
          congr 1
          exact card_Gr_two hind hvw
  -- kept ⊆ isolated ∪ ⋃ both
  have hsplit : ∀ L ∈ 𝒟, ((keptS L).card : ℝ) ≤ (isoS L).card + (nbrs X L).card * (3 ^ j * N2) := by
    intro L hL
    have hsub : keptS L ⊆ isoS L ∪ (nbrs X L).biUnion (bothS L) := by
      intro p hp
      simp only [keptS, mem_filter] at hp
      by_cases hiso : L ∈ isoSet X 𝒟 p.1 p.2
      · exact mem_union_left _ (mem_filter.2 ⟨hp.1, hiso⟩)
      · apply mem_union_right
        simp only [isoSet, mem_filter, not_and, not_forall, not_not] at hiso
        obtain ⟨L', hL'X, hne, hmeet, hk⟩ := hiso hL hp.2
        refine mem_biUnion.2 ⟨L', ?_, mem_filter.2 ⟨hp.1, hp.2, hk⟩⟩
        simp only [nbrs, mem_filter]
        exact ⟨hL'X, hne, hmeet⟩
    have h1 := card_le_card hsub
    have h2 := card_union_le (isoS L) ((nbrs X L).biUnion (bothS L))
    have h3 : ((nbrs X L).biUnion (bothS L)).card ≤ (nbrs X L).card * (3 ^ j * N2) := by
      refine card_biUnion_le.trans ?_
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum (fun L' hL' => hboth L hL L' hL')
    exact_mod_cast h1.trans (h2.trans (by omega))
  -- double counting of isolated pairs
  have hdc : ∑ L ∈ 𝒟, (isoS L).card = ∑ p ∈ pairs, (isoSet X 𝒟 p.1 p.2).card := by
    have e1 : ∀ p : Submodule (ZMod 3) H × H, (isoSet X 𝒟 p.1 p.2).card =
        (𝒟.filter (fun L => L ∈ isoSet X 𝒟 p.1 p.2)).card := by
      intro p; congr 1; ext L
      simp only [mem_filter]
      exact ⟨fun h => ⟨(mem_filter.1 h).1, h⟩, fun h => h.2⟩
    rw [sum_congr rfl (fun p _ => e1 p)]
    simp only [isoS, card_filter]
    exact sum_comm
  have hiso_le : ∑ p ∈ pairs, (isoSet X 𝒟 p.1 p.2).card ≤ pairs.card * mp 3 j := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum (fun p hp => card_isoSet_le h𝒟 (mem_product.1 hp).1 p.2)
  have hpairs : pairs.card = (Gr (ZMod 3) H j).card * 3 ^ n := by
    rw [card_product, card_univ, hH]
  -- sum the split inequalities
  have hsum : ∑ L ∈ 𝒟, ((keptS L).card : ℝ) ≤
      ∑ L ∈ 𝒟, (((isoS L).card : ℝ) + B * (3 ^ j * N2)) := by
    refine sum_le_sum (fun L hL => (hsplit L hL).trans ?_)
    gcongr
    exact hB L hL
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  rw [sum_congr rfl (fun L hL => by rw [hkept L hL]), sum_const, nsmul_eq_mul] at hsum
  have hiso_R : ∑ L ∈ 𝒟, ((isoS L).card : ℝ) ≤ (Gr (ZMod 3) H j).card * 3 ^ n * mp 3 j := by
    have : (∑ L ∈ 𝒟, (isoS L).card : ℕ) ≤ (Gr (ZMod 3) H j).card * 3 ^ n * mp 3 j := by
      rw [hdc, ← hpairs]; exact hiso_le
    exact_mod_cast this
  push_cast at hsum
  nlinarith

end Avg

/-! ## Lines through a point of `S³` -/

section Through

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma through_le (_h3 : ∀ x : G, x + x + x = 0) (S : Finset G) (Q : G × G × G) :
    ((linesIn (S ×ˢ S ×ˢ S)).filter (Q ∈ ·)).card ≤
      (S.filter (fun y => -Q.1 - y ∈ S)).card * ((S.filter (fun y => -Q.2.1 - y ∈ S)).card *
        (S.filter (fun y => -Q.2.2 - y ∈ S)).card) := by
  classical
  have hsub : (linesIn (S ×ˢ S ×ˢ S)).filter (Q ∈ ·) ⊆
      ((S.filter (fun y => -Q.1 - y ∈ S)) ×ˢ (S.filter (fun y => -Q.2.1 - y ∈ S)) ×ˢ
        (S.filter (fun y => -Q.2.2 - y ∈ S))).image (fun Y => ({Q, Y, -Q - Y} : Finset (G × G × G))) := by
    intro L hL
    rw [mem_filter, mem_linesIn] at hL
    obtain ⟨⟨hLS, hl⟩, hQ⟩ := hL
    obtain ⟨Y, hY, hYQ⟩ : ∃ Y ∈ L, Y ≠ Q := by
      by_contra hcon; push Not at hcon
      have : L ⊆ {Q} := fun P hP => by rw [mem_singleton]; exact hcon P hP
      have := card_le_card this; rw [hl.card_eq] at this; simp at this
    have hL : L = {Q, Y, -Q - Y} := hl.eq_of_mem hQ hY (Ne.symm hYQ)
    have hY3 := hLS hY
    have hZ3 := hLS (show -Q - Y ∈ L by rw [hL]; simp)
    simp only [mem_product] at hY3 hZ3
    refine mem_image.2 ⟨Y, ?_, hL.symm⟩
    simp only [mem_product, mem_filter]
    refine ⟨⟨hY3.1, ?_⟩, ⟨hY3.2.1, ?_⟩, ⟨hY3.2.2, ?_⟩⟩
    · simpa using hZ3.1
    · simpa using hZ3.2.1
    · simpa using hZ3.2.2
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_product, card_product]

/-- The number of lines of `𝓛(S³)` through `(u₁,u₂,u₃)` is at most `27 d(u₁) d(u₂) d(u₃)` when all
`d(u_c) ≥ 1` (exponent `3`). -/
lemma through_le_deg (h3 : ∀ x : G, x + x + x = 0) {S : Finset G} {Q : G × G × G}
    (h1 : Q.1 ∈ S) (h2 : Q.2.1 ∈ S) (h3' : Q.2.2 ∈ S) (d1 : 1 ≤ deg S Q.1) (d2 : 1 ≤ deg S Q.2.1)
    (d3 : 1 ≤ deg S Q.2.2) :
    ((linesIn (S ×ˢ S ×ˢ S)).filter (Q ∈ ·)).card ≤
      27 * (deg S Q.1 * deg S Q.2.1 * deg S Q.2.2) := by
  have a1 := card_pair_le h3 h1
  have a2 := card_pair_le h3 h2
  have a3 := card_pair_le h3 h3'
  refine (through_le h3 S Q).trans ?_
  calc _ ≤ (3 * deg S Q.1) * ((3 * deg S Q.2.1) * (3 * deg S Q.2.2)) := by
        gcongr <;> omega
    _ = 27 * (deg S Q.1 * deg S Q.2.1 * deg S Q.2.2) := by ring

lemma one_le_deg {S ℓ : Finset G} (hℓ : ℓ ∈ linesIn S) {x : G} (hx : x ∈ ℓ) : 1 ≤ deg S x := by
  unfold deg
  exact card_pos.2 ⟨ℓ, mem_filter.2 ⟨hℓ, hx⟩⟩

end Through

/-! ## `lem:countfin` -/

section Countfin

open Classical

lemma h3V (k : ℕ) (x : V 3 k × V 3 k × V 3 k) : x + x + x = 0 :=
  Prod.ext (by simpa using exp3 k x.1) (Prod.ext (by simpa using exp3 k x.2.1)
    (by simpa using exp3 k x.2.2))

set_option maxHeartbeats 1000000 in
/-- `lem:countfin`. Let `S ⊆ 𝔽_3^k` and `𝒯 ⊆ 𝓛(S)` a set of `T` lines each with an ordering
`(x, y, z)` with `d_S(x) ≤ D₁`, `d_S(y) ≤ D₂`, `d_S(z) ≤ D₃`. If `j ≥ 1` and `3^{j-3k} ≤ 1/(750 D)`
(`D = D₁D₂D₃`), then `T³ ≤ 18 m_3(j) 3^{2(3k-j)}`. (The article takes `j` largest with this
property; the bound holds for every such `j`.) -/
theorem countfin {k j : ℕ} (S : Finset (V 3 k)) (T : Finset (Finset (V 3 k))) (D1 D2 D3 : ℝ)
    (hT : T ⊆ linesIn S)
    (hord : ∀ ℓ ∈ T, ∃ x y z, ℓ = {x, y, z} ∧ x + y + z = 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (deg S x : ℝ) ≤ D1 ∧ (deg S y : ℝ) ≤ D2 ∧ (deg S z : ℝ) ≤ D3)
    (hj : 1 ≤ j) (hθ : (3 : ℝ) ^ j * (750 * (D1 * D2 * D3)) ≤ 3 ^ (3 * k)) :
    (T.card : ℝ) ^ 3 ≤ 18 * mp 3 j * 3 ^ (2 * (3 * k - j)) := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨ℓ0, hℓ0⟩
  · simp
  choose! fx fy fz hf using hord
  have hmemℓ : ∀ ℓ ∈ T, fx ℓ ∈ ℓ ∧ fy ℓ ∈ ℓ ∧ fz ℓ ∈ ℓ := by
    intro ℓ hℓ
    have e := Finset.ext_iff.1 (hf ℓ hℓ).1
    exact ⟨(e _).2 (by simp), (e _).2 (by simp), (e _).2 (by simp)⟩
  -- the degree bounds are at least `1`
  have hD1 : 1 ≤ D1 := by
    obtain ⟨-, -, -, -, -, h, -, -⟩ := hf ℓ0 hℓ0
    have := one_le_deg (hT hℓ0) (hmemℓ ℓ0 hℓ0).1
    exact le_trans (by exact_mod_cast this) h
  have hD2 : 1 ≤ D2 := by
    obtain ⟨-, -, -, -, -, -, h, -⟩ := hf ℓ0 hℓ0
    have := one_le_deg (hT hℓ0) (hmemℓ ℓ0 hℓ0).2.1
    exact le_trans (by exact_mod_cast this) h
  have hD3 : 1 ≤ D3 := by
    obtain ⟨-, -, -, -, -, -, -, h⟩ := hf ℓ0 hℓ0
    have := one_le_deg (hT hℓ0) (hmemℓ ℓ0 hℓ0).2.2
    exact le_trans (by exact_mod_cast this) h
  set D := D1 * D2 * D3 with hDdef
  have hD : 1 ≤ D := by
    have : (1 : ℝ) ≤ D1 * D2 := by nlinarith
    nlinarith
  set H := V 3 k × V 3 k × V 3 k
  have hH : Fintype.card H = 3 ^ (3 * k) := by
    simp only [H, Fintype.card_prod, card_V]; ring
  have hjk : j + 1 ≤ 3 * k := by
    by_contra hcon; push Not at hcon
    have : (3 : ℝ) ^ (3 * k) ≤ 3 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (3 : ℝ) ^ j * 1 < 3 ^ j * (750 * D) := by
      apply mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
    linarith
  have hfr : finrank (ZMod 3) H = 3 * k := by
    have := Module.card_eq_pow_finrank (K := ZMod 3) (V := H)
    rw [hH, ZMod.card] at this
    exact (Nat.pow_right_injective (by norm_num : 2 ≤ 3) this).symm
  -- an independent pair
  obtain ⟨v, w, hvw⟩ : ∃ v w : H, LinearIndependent (ZMod 3) ![v, w] := by
    let b := Module.finBasisOfFinrankEq (ZMod 3) H hfr
    refine ⟨b ⟨0, by omega⟩, b ⟨1, by omega⟩, ?_⟩
    have hi : Function.Injective (![⟨0, by omega⟩, ⟨1, by omega⟩] : Fin 2 → Fin (3 * k)) := by
      intro a c h
      fin_cases a <;> fin_cases c <;> first | rfl | (exfalso; have := congrArg Fin.val h; simp at this)
    convert b.linearIndependent.comp _ hi using 1
    funext i; fin_cases i <;> rfl
  -- designated lines
  let Q1 : Finset (V 3 k) × Finset (V 3 k) × Finset (V 3 k) → H :=
    fun τ => (fx τ.1, fy τ.2.1, fz τ.2.2)
  let Q2 : Finset (V 3 k) × Finset (V 3 k) × Finset (V 3 k) → H :=
    fun τ => (fy τ.1, fz τ.2.1, fx τ.2.2)
  let Q3 : Finset (V 3 k) × Finset (V 3 k) × Finset (V 3 k) → H :=
    fun τ => (fz τ.1, fx τ.2.1, fy τ.2.2)
  let des := fun τ => ({Q1 τ, Q2 τ, Q3 τ} : Finset H)
  set T3 := T ×ˢ T ×ˢ T
  set 𝒟 := T3.image des
  have hmemT : ∀ τ ∈ T3, τ.1 ∈ T ∧ τ.2.1 ∈ T ∧ τ.2.2 ∈ T := fun τ hτ => by
    simpa [T3, mem_product] using hτ
  have hsum3 : ∀ ℓ ∈ T, fz ℓ = -fx ℓ - fy ℓ := fun ℓ hℓ => third_eq (hf ℓ hℓ).2.1
  have hmemS : ∀ ℓ ∈ T, fx ℓ ∈ S ∧ fy ℓ ∈ S ∧ fz ℓ ∈ S := by
    intro ℓ hℓ
    have hsub := (mem_linesIn.1 (hT hℓ)).1
    obtain ⟨m1, m2, m3⟩ := hmemℓ ℓ hℓ
    exact ⟨hsub m1, hsub m2, hsub m3⟩
  have hdes_line : ∀ τ ∈ T3, des τ ∈ linesIn (S ×ˢ S ×ˢ S) := by
    intro τ hτ
    obtain ⟨h1, h2, h3⟩ := hmemT τ hτ
    obtain ⟨-, s1, n1, n2, n3, -⟩ := hf _ h1
    obtain ⟨-, s2, -, -, -, -⟩ := hf _ h2
    obtain ⟨-, s3, -, -, -, -⟩ := hf _ h3
    obtain ⟨a1, b1, c1⟩ := hmemS _ h1
    obtain ⟨a2, b2, c2⟩ := hmemS _ h2
    obtain ⟨a3, b3, c3⟩ := hmemS _ h3
    rw [mem_linesIn]
    refine ⟨?_, Q1 τ, Q2 τ, Q3 τ, fun e => n1 (congrArg Prod.fst e),
      fun e => n2 (congrArg Prod.fst e), fun e => n3 (congrArg Prod.fst e), rfl, ?_⟩
    · intro P hP
      simp only [des, mem_insert, mem_singleton] at hP
      rcases hP with rfl | rfl | rfl
      · exact mem_product.2 ⟨a1, mem_product.2 ⟨b2, c3⟩⟩
      · exact mem_product.2 ⟨b1, mem_product.2 ⟨c2, a3⟩⟩
      · exact mem_product.2 ⟨c1, mem_product.2 ⟨a2, b3⟩⟩
    · simp only [Q1, Q2, Q3]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simpa using s1
      · simp only [Prod.snd_add, Prod.fst_add, Prod.snd_zero, Prod.fst_zero]
        rw [← s2]; abel
      · simp only [Prod.snd_add, Prod.snd_zero]
        rw [← s3]; abel
  have h𝒟 : 𝒟 ⊆ linesIn (S ×ˢ S ×ˢ S) := by
    intro L hL; obtain ⟨τ, hτ, rfl⟩ := mem_image.1 hL; exact hdes_line τ hτ
  -- `T³ ≤ 6 |𝒟|`
  have hT3 : T.card ^ 3 ≤ 6 * 𝒟.card := by
    have hinj : Set.InjOn (fun τ => (Q1 τ, Q2 τ)) T3 := by
      intro τ hτ σ hσ h
      obtain ⟨t1, t2, t3⟩ := hmemT τ hτ
      obtain ⟨u1, u2, u3⟩ := hmemT σ hσ
      simp only [Q1, Q2] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have ex1 : fx τ.1 = fx σ.1 := congrArg Prod.fst h1
      have ey2 : fy τ.2.1 = fy σ.2.1 := congrArg (fun p : H => p.2.1) h1
      have ez3 : fz τ.2.2 = fz σ.2.2 := congrArg (fun p : H => p.2.2) h1
      have ey1 : fy τ.1 = fy σ.1 := congrArg Prod.fst h2
      have ez2 : fz τ.2.1 = fz σ.2.1 := congrArg (fun p : H => p.2.1) h2
      have ex3 : fx τ.2.2 = fx σ.2.2 := congrArg (fun p : H => p.2.2) h2
      have key : ∀ ℓ ∈ T, ∀ ℓ' ∈ T, fx ℓ = fx ℓ' → fy ℓ = fy ℓ' → ℓ = ℓ' := by
        intro ℓ hℓ ℓ' hℓ' hx hy
        rw [(hf ℓ hℓ).1, (hf ℓ' hℓ').1, hsum3 ℓ hℓ, hsum3 ℓ' hℓ', hx, hy]
      have key2 : ∀ ℓ ∈ T, ∀ ℓ' ∈ T, fy ℓ = fy ℓ' → fz ℓ = fz ℓ' → ℓ = ℓ' := by
        intro ℓ hℓ ℓ' hℓ' hy hz
        have ex : fx ℓ = fx ℓ' := by
          have a := hsum3 ℓ hℓ; have b := hsum3 ℓ' hℓ'
          have : fx ℓ = -fy ℓ - fz ℓ := by rw [a]; abel
          have : fx ℓ' = -fy ℓ' - fz ℓ' := by rw [b]; abel
          rw [‹fx ℓ = _›, ‹fx ℓ' = _›, hy, hz]
        exact key ℓ hℓ ℓ' hℓ' ex hy
      have key3 : ∀ ℓ ∈ T, ∀ ℓ' ∈ T, fz ℓ = fz ℓ' → fx ℓ = fx ℓ' → ℓ = ℓ' := by
        intro ℓ hℓ ℓ' hℓ' hz hx
        have ey : fy ℓ = fy ℓ' := by
          have a := hsum3 ℓ hℓ; have b := hsum3 ℓ' hℓ'
          have : fy ℓ = -fx ℓ - fz ℓ := by rw [a]; abel
          have : fy ℓ' = -fx ℓ' - fz ℓ' := by rw [b]; abel
          rw [‹fy ℓ = _›, ‹fy ℓ' = _›, hx, hz]
        exact key ℓ hℓ ℓ' hℓ' hx ey
      exact Prod.ext (key _ t1 _ u1 ex1 ey1) (Prod.ext (key2 _ t2 _ u2 ey2 ez2)
        (key3 _ t3 _ u3 ez3 ex3))
    have hsub : T3.image (fun τ => (Q1 τ, Q2 τ)) ⊆ 𝒟.biUnion (fun L => L.offDiag) := by
      intro x hx
      obtain ⟨τ, hτ, rfl⟩ := mem_image.1 hx
      refine mem_biUnion.2 ⟨des τ, mem_image_of_mem _ hτ, ?_⟩
      rw [mem_offDiag]
      obtain ⟨h1, -, -⟩ := hmemT τ hτ
      obtain ⟨-, -, n1, -, -, -⟩ := hf _ h1
      exact ⟨by simp [des], by simp [des], fun e => n1 (congrArg Prod.fst e)⟩
    have c1 := card_le_card hsub
    rw [card_image_of_injOn hinj] at c1
    have c2 : (𝒟.biUnion (fun L => L.offDiag)).card ≤ 𝒟.card * 6 := by
      refine card_biUnion_le.trans ?_
      rw [← smul_eq_mul, ← sum_const]
      refine sum_le_sum (fun L hL => ?_)
      rw [offDiag_card, (mem_linesIn.1 (h𝒟 hL)).2.card_eq]
    have : T3.card = T.card ^ 3 := by simp [T3, card_product]; ring
    rw [this] at c1
    linarith
  -- neighbours of a designated line
  have hnb : ∀ L ∈ 𝒟, ((nbrs (S ×ˢ S ×ˢ S) L).card : ℝ) ≤ 81 * D := by
    intro L hL
    obtain ⟨τ, hτ, rfl⟩ := mem_image.1 hL
    obtain ⟨h1, h2, h3⟩ := hmemT τ hτ
    obtain ⟨e1, -, -, -, -, x1, y1, z1⟩ := hf _ h1
    obtain ⟨e2, -, -, -, -, x2, y2, z2⟩ := hf _ h2
    obtain ⟨e3, -, -, -, -, x3, y3, z3⟩ := hf _ h3
    obtain ⟨a1, b1, c1⟩ := hmemS _ h1
    obtain ⟨a2, b2, c2⟩ := hmemS _ h2
    obtain ⟨a3, b3, c3⟩ := hmemS _ h3
    have dg : ∀ ℓ ∈ T, 1 ≤ deg S (fx ℓ) ∧ 1 ≤ deg S (fy ℓ) ∧ 1 ≤ deg S (fz ℓ) := by
      intro ℓ hℓ
      obtain ⟨m1, m2, m3⟩ := hmemℓ ℓ hℓ
      exact ⟨one_le_deg (hT hℓ) m1, one_le_deg (hT hℓ) m2, one_le_deg (hT hℓ) m3⟩
    obtain ⟨g1, g2, g3⟩ := dg _ h1
    obtain ⟨g4, g5, g6⟩ := dg _ h2
    obtain ⟨g7, g8, g9⟩ := dg _ h3
    have hthr : ∀ P ∈ des τ, (((linesIn (S ×ˢ S ×ˢ S)).filter (P ∈ ·)).card : ℝ) ≤ 27 * D := by
      intro P hP
      simp only [des, mem_insert, mem_singleton] at hP
      have hpos : ∀ a : ℕ, (0 : ℝ) ≤ a := fun a => Nat.cast_nonneg a
      rcases hP with rfl | rfl | rfl
      · have := through_le_deg (exp3 k) (Q := Q1 τ) a1 b2 c3 g1 g5 g9
        have hp : (deg S (fx τ.1) : ℝ) * deg S (fy τ.2.1) * deg S (fz τ.2.2) ≤ D := by
          rw [hDdef]
          exact mul_le_mul (mul_le_mul x1 y2 (hpos _) (by linarith)) z3 (hpos _) (by nlinarith)
        calc _ ≤ (((27 * (deg S (fx τ.1) * deg S (fy τ.2.1) * deg S (fz τ.2.2)) : ℕ)) : ℝ) := by
              exact_mod_cast this
          _ ≤ 27 * D := by push_cast; linarith
      · have := through_le_deg (exp3 k) (Q := Q2 τ) b1 c2 a3 g2 g6 g7
        have hp : (deg S (fy τ.1) : ℝ) * deg S (fz τ.2.1) * deg S (fx τ.2.2) ≤ D := by
          rw [hDdef]
          calc (deg S (fy τ.1) : ℝ) * deg S (fz τ.2.1) * deg S (fx τ.2.2)
              = deg S (fx τ.2.2) * deg S (fy τ.1) * deg S (fz τ.2.1) := by ring
            _ ≤ D1 * D2 * D3 :=
              mul_le_mul (mul_le_mul x3 y1 (hpos _) (by linarith)) z2 (hpos _) (by nlinarith)
        calc _ ≤ (((27 * (deg S (fy τ.1) * deg S (fz τ.2.1) * deg S (fx τ.2.2)) : ℕ)) : ℝ) := by
              exact_mod_cast this
          _ ≤ 27 * D := by push_cast; linarith
      · have := through_le_deg (exp3 k) (Q := Q3 τ) c1 a2 b3 g3 g4 g8
        have hp : (deg S (fz τ.1) : ℝ) * deg S (fx τ.2.1) * deg S (fy τ.2.2) ≤ D := by
          rw [hDdef]
          calc (deg S (fz τ.1) : ℝ) * deg S (fx τ.2.1) * deg S (fy τ.2.2)
              = deg S (fx τ.2.1) * deg S (fy τ.2.2) * deg S (fz τ.1) := by ring
            _ ≤ D1 * D2 * D3 :=
              mul_le_mul (mul_le_mul x2 y3 (hpos _) (by linarith)) z1 (hpos _) (by nlinarith)
        calc _ ≤ (((27 * (deg S (fz τ.1) * deg S (fx τ.2.1) * deg S (fy τ.2.2)) : ℕ)) : ℝ) := by
              exact_mod_cast this
          _ ≤ 27 * D := by push_cast; linarith
    have hsub : nbrs (S ×ˢ S ×ˢ S) (des τ) ⊆
        (des τ).biUnion (fun P => (linesIn (S ×ˢ S ×ˢ S)).filter (P ∈ ·)) := by
      intro L' hL'
      simp only [nbrs, mem_filter] at hL'
      obtain ⟨hL'X, -, P, hP⟩ := hL'
      rw [mem_inter] at hP
      exact mem_biUnion.2 ⟨P, hP.2, mem_filter.2 ⟨hL'X, hP.1⟩⟩
    have c1 : ((nbrs (S ×ˢ S ×ˢ S) (des τ)).card : ℝ) ≤
        ∑ P ∈ des τ, (((linesIn (S ×ˢ S ×ˢ S)).filter (P ∈ ·)).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    have c2 : ∑ P ∈ des τ, (((linesIn (S ×ˢ S ×ˢ S)).filter (P ∈ ·)).card : ℝ) ≤
        (des τ).card * (27 * D) := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hthr
    have c3 : ((des τ).card : ℝ) ≤ 3 := by exact_mod_cast card_le_three
    nlinarith
  -- the averaging inequality and the two identities
  have havg := avg_core hH (S ×ˢ S ×ˢ S) 𝒟 h𝒟 (81 * D) hnb (j := j) hvw
  set N0 := (Gr (ZMod 3) H j).card
  set N1 := ((Gr (ZMod 3) H j).filter (fun A => v ∈ A)).card
  set N2 := ((Gr (ZMod 3) H j).filter (fun A => v ∈ A ∧ w ∈ A)).card
  have hv : v ≠ 0 := hvw.ne_zero 0
  have id1 := Gr_id1 (K := ZMod 3) (j := j) hv
  have id2 := Gr_id2 (K := ZMod 3) (j := j) hvw
  rw [hH, ZMod.card] at id1 id2
  have hN0 : 1 ≤ N0 := card_pos.2 (Gr_nonempty (by omega))
  have hN21 : N2 ≤ N1 := card_le_card (fun A hA => by
    simp only [mem_filter] at hA ⊢; exact ⟨hA.1, hA.2.1⟩)
  have p1 : 1 ≤ 3 ^ (3 * k) := Nat.one_le_pow _ _ (by norm_num)
  have p2 : 3 ≤ 3 ^ j := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have p3 : 3 ≤ 3 ^ (3 * k) := p2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have r1 : ((3 : ℝ) ^ (3 * k) - 1) * N1 = N0 * ((3 : ℝ) ^ j - 1) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) id1
    push_cast [Nat.cast_sub p1, Nat.cast_sub (p2.trans' (by norm_num) : 1 ≤ 3 ^ j)] at this
    exact this
  have r2 : ((3 : ℝ) ^ (3 * k) - 3) * N2 = N1 * ((3 : ℝ) ^ j - 3) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) id2
    push_cast [Nat.cast_sub p3, Nat.cast_sub p2] at this
    exact this
  -- real arithmetic
  set q : ℝ := 3 ^ j with hq
  set Qn : ℝ := 3 ^ (3 * k) with hQ
  set a : ℝ := (𝒟.card : ℝ)
  set m : ℝ := (mp 3 j : ℝ)
  have hq3 : 3 ≤ q := by rw [hq]; exact_mod_cast p2
  have hn1 : (0 : ℝ) ≤ N1 := Nat.cast_nonneg _
  have hn2 : (0 : ℝ) ≤ N2 := Nat.cast_nonneg _
  have hn21 : (N2 : ℝ) ≤ N1 := by exact_mod_cast hN21
  have hn0 : (1 : ℝ) ≤ N0 := by exact_mod_cast hN0
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hQpos : 0 < Qn := by positivity
  -- (i) `N₂ Q ≤ N₁ q`
  have s1 : (N2 : ℝ) * Qn ≤ N1 * q := by nlinarith
  -- (ii) `81 D q N₂ ≤ (81/750) q N₁`
  have s2 : 81 * D * q * N2 ≤ 81 / 750 * q * N1 := by
    have hDq : D * q * 750 ≤ Qn := by nlinarith
    have : Qn * (81 * D * q * N2) ≤ Qn * (81 / 750 * q * N1) := by
      have e : Qn * (81 * D * q * N2) = 81 * D * q * (N2 * Qn) := by ring
      rw [e]
      calc 81 * D * q * (N2 * Qn) ≤ 81 * D * q * (N1 * q) := by
            apply mul_le_mul_of_nonneg_left s1; positivity
        _ = 81 * (D * q * 750) * (q * N1) / 750 := by ring
        _ ≤ 81 * Qn * (q * N1) / 750 := by gcongr
        _ = Qn * (81 / 750 * q * N1) := by ring
    exact le_of_mul_le_mul_left this hQpos
  -- (iii)
  have s3 : a * q * N1 * (669 / 750) ≤ N0 * Qn * m := by
    have : a * (81 * D) * q * N2 ≤ a * (81 / 750 * q * N1) := by
      have := mul_le_mul_of_nonneg_left s2 ha; linarith
    nlinarith
  -- (iv) `N₁ Q ≥ (2/3) q N₀`
  have s4 : 2 / 3 * q * N0 ≤ N1 * Qn := by nlinarith
  -- (v)
  have s5 : a * q ^ 2 * (2 / 3) * (669 / 750) ≤ Qn ^ 2 * m := by
    have h5 : a * q * (N1 * Qn) * (669 / 750) ≤ N0 * Qn ^ 2 * m := by nlinarith
    have h6 : a * q * (2 / 3 * q * N0) * (669 / 750) ≤ a * q * (N1 * Qn) * (669 / 750) := by
      have := mul_le_mul_of_nonneg_left s4 (show 0 ≤ a * q by positivity); nlinarith
    have h7 : N0 * (a * q ^ 2 * (2 / 3) * (669 / 750)) ≤ N0 * (Qn ^ 2 * m) := by nlinarith
    exact le_of_mul_le_mul_left h7 (by linarith)
  -- conclusion
  have hT3R : (T.card : ℝ) ^ 3 ≤ 6 * a := by
    have : ((T.card ^ 3 : ℕ) : ℝ) ≤ ((6 * 𝒟.card : ℕ) : ℝ) := Nat.cast_le.2 hT3
    push_cast at this; exact this
  have hpow : (3 : ℝ) ^ (2 * (3 * k - j)) * q ^ 2 = Qn ^ 2 := by
    have e : 2 * (3 * k - j) + j * 2 = 3 * k * 2 := by omega
    calc (3 : ℝ) ^ (2 * (3 * k - j)) * q ^ 2 = 3 ^ (2 * (3 * k - j)) * 3 ^ (j * 2) := by
          rw [hq, ← pow_mul]
      _ = 3 ^ (3 * k * 2) := by rw [← pow_add, e]
      _ = Qn ^ 2 := by rw [hQ, pow_mul]
  have hq2 : 0 < q ^ 2 := by positivity
  have s6 : a * q ^ 2 ≤ Qn ^ 2 * m * (2250 / 1338) := by linarith
  have s7 : (T.card : ℝ) ^ 3 * q ^ 2 ≤ 6 * a * q ^ 2 :=
    mul_le_mul_of_nonneg_right hT3R (by positivity)
  have hQm : 0 ≤ Qn ^ 2 * m := by positivity
  have : (T.card : ℝ) ^ 3 * q ^ 2 ≤ 18 * m * 3 ^ (2 * (3 * k - j)) * q ^ 2 := by
    rw [mul_assoc (18 * m), hpow]
    linarith
  exact le_of_mul_le_mul_right this hq2

end Countfin

end CompleteInstances

#print axioms CompleteInstances.countfin
