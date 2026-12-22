import ThreeStateMaxPlus.RegisterLang
import ThreeStateMaxPlus.RegTwo
import ThreeStateMaxPlus.TwoOne
import ThreeStateMaxPlus.TargetGraph
import ThreeStateMaxPlus.TropicalBlock
import ThreeStateMaxPlus.TropicalCode

/-!
The predicate of positivity on nonempty words is not recursively enumerable on tables with a
fixed finite alphabet and three states. All states are initial and final and the boundary
weights are zero.
-/

open Relation Encodable
open Nat.Partrec Nat.Partrec.Code
open scoped Classical
noncomputable section

namespace GMachine

def seed (n : ℕ) : ℕ := 2 ^ (2 ^ n : ℕ)

theorem one_universal :
    ∃ r, Gen One r ∧ ∀ c : Code, (eval c 0).Dom ↔ r (seed (encode c)) 1 := by
  obtain ⟨R,hR,hur⟩ := universal
  obtain ⟨T,hT,hs⟩ := reg_two hR
  obtain ⟨U,hU,hu⟩ := two_one (.seq hT erase_two)
  refine ⟨U,hU,fun c => ?_⟩
  have he (n : ℕ) : (seed n : ℤ) = encode₂ (encodeR (start n)) := by
    rw [encodeR_start,baseR_eq_two]
    simp [seed,encode₂]
  rw [hur, he, hu]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨(0,0),⟨encodeR z,(hs _ _).mpr ⟨z,hz,rfl⟩,rfl⟩,by simp [encode₂]⟩
  · rintro ⟨_,⟨w,hw,_⟩,_⟩
    obtain ⟨z,hz,_⟩ := (hs _ _).mp hw
    exact ⟨z,hz⟩

namespace Tropical

theorem pow_prim : _root_.Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  exact Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem seed_prim : Primrec seed :=
  pow_prim.comp (.const 2) (pow_prim.comp (.const 2) .id)

theorem number_prim {V : Type} [Fintype V] (p : V) : Primrec (fun n => number p (seed n)) :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (.const (Fintype.card V + 1)) seed_prim) (.const (digit p)))) (.const 1)

/-- The matrices of the ordinary letters and the terminal reading are fixed. One integer, computed
by primitive recursion, suffices for the reset letter. -/
theorem family :
    ∃ (A : Type) (_ : Fintype A) (M : A → Weights) (τ : Scores) (h : ℕ → ℕ),
      Primrec h ∧ ∀ c : Code,
        Positive (extendedWeights M (tone 2 (h (encode c))) τ) ↔ ¬(eval c 0).Dom := by
  obtain ⟨r,hr,hd⟩ := one_universal
  obtain ⟨V,hV,E,s,t,_,hg,h⟩ := targetGraph hr
  let _ : Fintype V := hV
  obtain ⟨M,_,hm⟩ := fixed_ordinary (act_matrix E)
  refine ⟨Alphabet E,inferInstance,M,finalWeight (t,2),fun n => number s (seed n),
    number_prim s,fun c => ?_⟩
  rw [number_code,← hm]
  exact (graphTest E (s,seed (encode c)) (t,2) hg).trans
    (not_congr ((hd c).trans (h _))).symm

theorem no_re_family :
    ∃ (A : Type) (_ : Fintype A) (M : A → Weights) (τ : Scores) (h : ℕ → ℕ),
      Primrec h ∧ ¬ REPred (fun n => Positive (extendedWeights M
        (fun j => if j = 2 then 2*(h n:ℤ) else -(h n:ℤ)) τ)) := by
  obtain ⟨A,hA,M,τ,h,ph,hc⟩ := family
  refine ⟨A,hA,M,τ,h,ph,fun he => ?_⟩
  have ha : REPred (fun c : Code => Positive (extendedWeights M (tone 2 (h (encode c))) τ)) :=
    Partrec.comp he Primrec.encode.to_comp
  exact ComputablePred.halting_problem_not_re 0 (ha.of_eq hc)

/-- Main result. On an alphabet of fixed size, universal positivity is not even semidecidable with
three states. -/
theorem three_state_not_re : ∃ k : ℕ, 0 < k ∧ ¬ REPred (@TablePositive k) :=
  non_re_of_family no_re_family

theorem three_state_undecidable :
    ∃ k : ℕ, 0 < k ∧ ¬ ComputablePred (@TablePositive k) := by
  obtain ⟨k,hk,h⟩ := three_state_not_re
  exact ⟨k,hk,fun hc => h hc.to_re⟩

#print axioms GMachine.one_universal
#print axioms GMachine.Tropical.family
#print axioms GMachine.Tropical.no_re_family
#print axioms GMachine.Tropical.three_state_not_re
#print axioms GMachine.Tropical.three_state_undecidable

end Tropical
end GMachine
end
