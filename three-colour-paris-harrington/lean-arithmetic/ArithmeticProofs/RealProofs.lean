import ArithmeticProofs.TraceBound
import AlphaCentauri.FirstOrder.Arithmetic.ProvablyTotal.Growth
import ArithmeticProofs.FastBridge
import ThreeColourProofs.PHProofPrice
/-! The cost of genuine arithmetical proofs of Paris–Harrington instances. -/
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace GPalette
open DescentPH
open FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof
open FFL.FirstOrder.Arithmetic.Bootstrapping.Uniform
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (substNumerals substNumerals_app_quote)

/-- A prenex `Σ₁` formula `φ(m,n) = ∃ N ⋯` whose witnesses are Paris–Harrington numbers. -/
structure Expresses (c : ℕ) (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty 2) : Prop where
  exs : ∃ ρ, φ.sigmaInv.val = ∃¹ ρ
  sound : ∀ N m n : ℕ, ℕ ⊧/(N :> ![m, n]) φ.sigmaInv.val → PH c m n N

/-- The sentence `φ(m,n)`, with numerals in place of the variables. -/
noncomputable def instanceOf (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty 2) (m n : ℕ) : ArithmeticSentence :=
  (Rew.subst fun i ↦ ↑(![m, n] i)) ▹ φ.val

/-- `p` codes a proof of `φ(m,n)` in a theory each of whose axioms is an axiom of `𝗜𝚺 (n - 2)`
or a true `Π₁` sentence. -/
def RealProof (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty 2) (n m p : ℕ) : Prop :=
  ∃ (T : ArithmeticTheory) (_ : T.Δ₁), (∀ σ ∈ T, σ ∈ 𝗜𝚺(n - 2) ∨ TruePi σ) ∧
    Proof T p (⌜instanceOf φ m n⌝ : ℕ)

lemma proofNote_eq (i d : ℕ) : proofNote i d = noteTower (i + 1) (2 * d + 1) := by
  rw [noteTower_iterate, Function.iterate_succ_apply]
  rfl

/-- The extraction hypothesis holds for genuine proofs. -/
theorem realProof_extracts {c : ℕ} {φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty 2} (hφ : Expresses c φ) :
    Extracts c (RealProof φ) := by
  obtain ⟨G, hG, mG, H⟩ := exists_uniform_bound
  have hq : Primrec fun p ↦ 3 ^ (G p + 2) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (.const 3) (Primrec.nat_add.comp hG (.const 2))
  refine ⟨_, Primrec.nat_iff.mp hq, ?_⟩
  rintro n m p w hn - - hpw ⟨T, iT, hT, hp⟩
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 4 := ⟨n - 4, by omega⟩
  have hp' : DerivationOf T p ({substNumerals (⌜φ.val⌝ : ℕ) ![m, i + 4]} : ℕ) := by
    have e := substNumerals_app_quote (V := ℕ) φ.val ![m, i + 4]
    simp only [natCast_nat] at e
    rw [e]
    exact hp
  obtain ⟨d, hd, N, hN, h⟩ := H i T hT 2 φ hφ.exs ![m, i + 4] p hp'
  refine ⟨N, hφ.sound N m (i + 4) h, hN.le.trans ?_⟩
  rw [proofNote_eq]
  have hdw : d ≤ G w := hd.le.trans (mG hpw)
  have hp3 : 3 ^ (d + 2) ≤ 3 ^ (G w + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlin : 2 * d + 1 ≤ 3 ^ (d + 2) := by
    have := Nat.lt_pow_self (n := d) (show 1 < 3 by norm_num)
    rw [pow_add]; omega
  exact noteTower_diagonal (h := i + 1) (by omega) (by omega) (by omega) hp3

/-- A function that `𝗣𝗔` proves total has an envelope. -/
theorem provablyTotal_envelope {J : ℕ → ℕ} (hJ : 𝗣𝗔.IsProvablyTotalFunction₁ J) :
    Envelope J := by
  obtain ⟨o, ho, N, hN⟩ := Peano.exists_eventually_le_fastGrowing_of_isProvablyTotalFunction₁ hJ
  obtain ⟨k, hk⟩ := ONote.tower_cofinal o ho
  have hk' : o < ONote.tower (k + 1 + 1) :=
    hk.trans (ONote.tower_strictMono (by omega : k < k + 1 + 1))
  have ht : ONote.tower (k + 1 + 1) = noteTower (k + 1) 1 := by
    rw [noteTower_iterate, ONote.tower, ONote.omegaTower, Function.iterate_succ_apply]
    rfl
  set M := N + ONote.norm o + 2 with hM
  set s := (Finset.range M).sup J with hs
  refine ⟨k + 2, fun x ↦ x + s, by omega,
    Primrec.nat_iff.mp (Primrec.nat_add.comp .id (.const s)), fun x ↦ ?_⟩
  by_cases hx : x < M
  · exact ((Finset.le_sup (f := J) (Finset.mem_range.mpr hx)).trans (Nat.le_add_left _ x)).trans
      (H_ge (k + 2) (x + s))
  · have h₁ : o.fastGrowing x < (ONote.tower (k + 1 + 1)).fastGrowing x := by
      apply ONote.fastGrowing_lt_of_lt_of_isSuccLimit (ONote.tower_NF _) _ ho hk' (by omega)
        (by omega)
      rw [ONote.repr_tower_succ]
      apply Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0
      rw [← ONote.repr_zero]
      exact (ONote.lt_def.1 (ONote.tower_zero ▸ ONote.tower_strictMono (by omega : 0 < k + 1))).ne'
    calc J x ≤ o.fastGrowing x := hN x (by omega)
      _ ≤ (noteTower (k + 1) 1).fastGrowing x := ht ▸ h₁.le
      _ ≤ diagonal (k + 2) x := noteTower_diagonal (by omega) le_rfl (by omega) le_rfl
      _ ≤ H (k + 2) (x + s) := (H_strict (by omega)).monotone (Nat.le_add_right x s)

/-- **Main theorem for genuine proofs.** -/
theorem real_price {c : ℕ} (hc : 3 ≤ c) {φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty 2} (hφ : Expresses c φ)
    {J : ℕ → ℕ} (hJ : 𝗣𝗔.IsProvablyTotalFunction₁ J) :
    ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n + 1, ∀ p, RealProof φ n m p → ∀ u ≤ v n m, J u < p :=
  price hc (realProof_extracts hφ) (provablyTotal_envelope hJ)

end GPalette
