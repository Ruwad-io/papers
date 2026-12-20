/-
# Article A, partie A2 (matroïdes et largeur de branche) — bords et recollement

* `eq:boundary` : `MatroidsBranchWidth.finrank_bd` (`dim ∂A + r(E) = r(A) + r(E∖A)`, i.e. `dim ∂A = λ(A) - 1`) ;
* `eq:bw-trivial` (au niveau d'une partie) : `MatroidsBranchWidth.lambda_le` (`λ(A) ≤ r(E) + 1`) ;
* `lem:bw-glue` (a) : `MatroidsBranchWidth.glue_a`, `MatroidsBranchWidth.glue_a_indep` ; (b) : `MatroidsBranchWidth.glue_b`.

Cadre : un matroïde représenté par une famille de vecteurs `v : E → W` d'un espace vectoriel sur un corps
`K` ; `I ⊆ E` est indépendant ssi `(v_e)_{e ∈ I}` est libre (`LinearIndepOn K v I`), `⟨A⟩ = span (v '' A)`,
`r(A) = dim ⟨A⟩`, `∂A = ⟨A⟩ ∩ ⟨E ∖ A⟩`.  C'est exactement la définition de l'article (§ `sec:bw`) ; le
corps n'a pas besoin d'être fini ici.  Aucun écart.
-/
import Mathlib

open Submodule Set

set_option linter.unusedSectionVars false

namespace MatroidsBranchWidth

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W] {E : Type*} (v : E → W)

/-- `⟨A⟩`, l'espace engendré par `{v_e : e ∈ A}`. -/
def sp (A : Set E) : Submodule K W := span K (v '' A)

/-- Le bord `∂A = ⟨A⟩ ∩ ⟨E ∖ A⟩`. -/
def bd (A : Set E) : Submodule K W := sp (K := K) v A ⊓ sp v Aᶜ

theorem sp_mono {A B : Set E} (h : A ⊆ B) : sp (K := K) v A ≤ sp v B := span_mono (image_mono h)

theorem sp_union (A B : Set E) : sp (K := K) v (A ∪ B) = sp (K := K) v A ⊔ sp v B := by
  simp [sp, image_union, span_union]

/-- **`lem:bw-glue` (a).**  `A₁, A₂` disjoints, `I₁ ⊆ A₁`, `I₂ ⊆ A₂`, `U_i = ⟨I_i⟩ ∩ ∂A_i` :
`⟨I₁⟩ ∩ ⟨I₂⟩ = U₁ ∩ U₂`. -/
theorem glue_a {A₁ A₂ I₁ I₂ : Set E} (hA : Disjoint A₁ A₂) (h₁ : I₁ ⊆ A₁) (h₂ : I₂ ⊆ A₂) :
    sp (K := K) v I₁ ⊓ sp v I₂ = (sp v I₁ ⊓ bd v A₁) ⊓ (sp v I₂ ⊓ bd v A₂) := by
  apply le_antisymm
  · have hA₂ : A₂ ⊆ A₁ᶜ := hA.subset_compl_left
    have hA₁ : A₁ ⊆ A₂ᶜ := hA.symm.subset_compl_left
    refine le_inf (le_inf inf_le_left ?_) (le_inf inf_le_right ?_)
    · exact le_inf (inf_le_left.trans (sp_mono v h₁)) (inf_le_right.trans (sp_mono v (h₂.trans hA₂)))
    · exact le_inf (inf_le_right.trans (sp_mono v h₂)) (inf_le_left.trans (sp_mono v (h₁.trans hA₁)))
  · exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)

/-- **`lem:bw-glue` (a), « en particulier ».**  Si `I₁, I₂` sont indépendants, `I₁ ∪ I₂` est indépendant
ssi `U₁ ∩ U₂ = 0`. -/
theorem glue_a_indep {A₁ A₂ I₁ I₂ : Set E} (hA : Disjoint A₁ A₂) (h₁ : I₁ ⊆ A₁) (h₂ : I₂ ⊆ A₂)
    (hi₁ : LinearIndepOn K v I₁) (hi₂ : LinearIndepOn K v I₂) :
    LinearIndepOn K v (I₁ ∪ I₂) ↔ (sp (K := K) v I₁ ⊓ bd v A₁) ⊓ (sp v I₂ ⊓ bd v A₂) = ⊥ := by
  rw [linearIndepOn_union_iff (hA.mono h₁ h₂), ← glue_a v hA h₁ h₂, disjoint_iff]
  simp [hi₁, hi₂, sp]

/-- **`lem:bw-glue` (b).**  `(⟨I₁⟩ + ⟨I₂⟩) ∩ ∂A = (U₁ + U₂) ∩ ∂A`, `A = A₁ ∪ A₂`. -/
theorem glue_b {A₁ A₂ I₁ I₂ : Set E} (hA : Disjoint A₁ A₂) (h₁ : I₁ ⊆ A₁) (h₂ : I₂ ⊆ A₂) :
    (sp (K := K) v I₁ ⊔ sp v I₂) ⊓ bd v (A₁ ∪ A₂) =
      ((sp v I₁ ⊓ bd v A₁) ⊔ (sp v I₂ ⊓ bd v A₂)) ⊓ bd v (A₁ ∪ A₂) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hxs, hxb⟩ := mem_inf.1 hx
    refine mem_inf.2 ⟨?_, hxb⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 hxs
    have hxc : a + b ∈ sp (K := K) v (A₁ ∪ A₂)ᶜ := (mem_inf.1 hxb).2
    -- `a = x - b ∈ ⟨E∖A⟩ + ⟨A₂⟩ ⊆ ⟨E∖A₁⟩`
    have hcompl₁ : (A₁ ∪ A₂)ᶜ ∪ A₂ ⊆ A₁ᶜ := by
      intro e he; rcases he with he | he
      · exact fun h => he (Or.inl h)
      · exact fun h => hA.ne_of_mem h he rfl
    have hcompl₂ : (A₁ ∪ A₂)ᶜ ∪ A₁ ⊆ A₂ᶜ := by
      intro e he; rcases he with he | he
      · exact fun h => he (Or.inr h)
      · exact fun h => hA.ne_of_mem he h rfl
    have ha' : a ∈ sp (K := K) v A₁ᶜ := by
      have : a = (a + b) - b := by abel
      rw [this]
      apply sp_mono v hcompl₁
      rw [sp_union]
      exact sub_mem (Submodule.mem_sup_left hxc) (Submodule.mem_sup_right (sp_mono v h₂ hb))
    have hb' : b ∈ sp (K := K) v A₂ᶜ := by
      have : b = (a + b) - a := by abel
      rw [this]
      apply sp_mono v hcompl₂
      rw [sp_union]
      exact sub_mem (Submodule.mem_sup_left hxc) (Submodule.mem_sup_right (sp_mono v h₁ ha))
    refine mem_sup.2 ⟨a, ?_, b, ?_, rfl⟩
    · exact mem_inf.2 ⟨ha, mem_inf.2 ⟨sp_mono v h₁ ha, ha'⟩⟩
    · exact mem_inf.2 ⟨hb, mem_inf.2 ⟨sp_mono v h₂ hb, hb'⟩⟩
  · exact inf_le_inf_right _ (sup_le_sup inf_le_left inf_le_left)

/-- `⟨A⟩ + ⟨E ∖ A⟩ = ⟨E⟩`. -/
theorem sp_sup_compl (A : Set E) : sp (K := K) v A ⊔ sp v Aᶜ = sp v univ := by
  rw [← sp_union, union_compl_self]

/-- **`eq:boundary`.**  `dim ∂A + r(E) = r(A) + r(E ∖ A)`, c'est-à-dire `dim ∂A = λ_𝓜(A) - 1`. -/
theorem finrank_bd [FiniteDimensional K W] (A : Set E) :
    Module.finrank K (bd (K := K) v A) + Module.finrank K (sp (K := K) v univ) =
      Module.finrank K (sp (K := K) v A) + Module.finrank K (sp (K := K) v Aᶜ) := by
  have := Submodule.finrank_sup_add_finrank_inf_eq (sp (K := K) v A) (sp v Aᶜ)
  rw [sp_sup_compl] at this
  rw [bd]; omega

/-- **`eq:bw-trivial`** (pour une partie) : `λ(A) = r(A) + r(E∖A) - r(E) + 1 ≤ r(E) + 1`. -/
theorem lambda_le [FiniteDimensional K W] (A : Set E) :
    Module.finrank K (sp (K := K) v A) + Module.finrank K (sp (K := K) v Aᶜ) + 1 ≤
      2 * Module.finrank K (sp (K := K) v univ) + 1 := by
  have h1 := Submodule.finrank_mono (sp_mono (K := K) v (subset_univ A))
  have h2 := Submodule.finrank_mono (sp_mono (K := K) v (subset_univ Aᶜ))
  omega

end MatroidsBranchWidth

#print axioms MatroidsBranchWidth.glue_a
#print axioms MatroidsBranchWidth.glue_b
#print axioms MatroidsBranchWidth.finrank_bd
#print axioms MatroidsBranchWidth.lambda_le
