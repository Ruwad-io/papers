import ThreeStateMaxPlus.OrdinaryThree

/-!
Both radii on the same instances. One length L, the least length of a valid
word, gives the tropical radius -1/(L+1) and the lower spectral radius
2^(-1/(L+1)). The ordinary matrices have dyadic nonnegative entries and no
zero row or column.
-/

open Relation Encodable
open Nat.Partrec Nat.Partrec.Code
open scoped Classical
noncomputable section

namespace GMachine.Ordinary
open GMachine.Tropical

variable {V : Type} [Fintype V]

def Spread (P : Mat) : Prop := (∀ i, ∃ j, 0 < P i j) ∧ ∀ j, ∃ i, 0 < P i j

theorem spread_unary (D : ℤ) : Spread (unaryMat D) :=
  ⟨fun i => ⟨i,by simp [unaryMat,pw_pos]⟩,fun i => ⟨i,by simp [unaryMat,pw_pos]⟩⟩

theorem spread_gate (a : I) (d : Shape) (p q : ℤ) : Spread (gateMat a d p q) := by
  constructor
  · intro i
    by_cases h : i = a
    · exact ⟨B d,by simp [gateMat,h,pw_pos]⟩
    · exact ⟨C d,by simp [gateMat,h,(BC d).symm,pw_pos]⟩
  · intro j
    by_cases h : j = B d
    · exact ⟨a,by simp [gateMat,h,pw_pos]⟩
    · exact ⟨L a,by simp [gateMat,h,l_ne,pw_pos]⟩

theorem spread_full (E : Edges V) (ι τ : Scores) (z) :
    Spread (full (letter E) (left ι) (right τ) z) := by
  rcases z with _|_|_|⟨e,a⟩
  · have h (i j) : 0 < jump (left ι) (right τ) i j := by
      change 0 < (1/2:ℝ) * (right τ i * left ι j)
      have := mul_pos (mul_pos (theta_pos i) (pw_pos (τ i))) (pw_pos (ι j))
      exact mul_pos (by norm_num) this
    exact ⟨fun i => ⟨0,h i 0⟩,fun j => ⟨0,h 0 j⟩⟩
  · exact ⟨fun i => ⟨i,by simp [full]⟩,fun i => ⟨i,by simp [full]⟩⟩
  · exact spread_unary _
  · exact spread_gate _ _ _ _

/-- The two radii are governed by the same length. Only the letter with
index none depends on the input, through one natural number. -/
theorem joint_family :
    ∃ (A : Type) (_ : Fintype A) (F : A → Op) (M : A → Weights) (W : A → Mat)
      (τ : Scores) (h : ℕ → ℕ),
      Primrec h ∧ (∀ a, Represents (M a) (F a)) ∧
      (∀ n z, Spread (full W (left (tone 2 (h n))) (right τ) z) ∧
        ∀ i j, Dyadic (full W (left (tone 2 (h n))) (right τ) z i j)) ∧
      ∀ c : Code,
        let ι := tone 2 (h (encode c))
        (¬(eval c 0).Dom →
          Radius (extendedWeights (neutralWeights M) ι τ) 0 ∧
          LowerRadius (full W (left ι) (right τ)) 1) ∧
        ((eval c 0).Dom → ∃ L : ℕ,
          IsLeast {l | ∃ w, Valid F ι τ w ∧ w.length = l} L ∧
          Radius (extendedWeights (neutralWeights M) ι τ) (-1/(L+1)) ∧
          LowerRadius (full W (left ι) (right τ)) (2^(-1/((L:ℝ)+1)))) := by
  obtain ⟨r,hr,hd⟩ := one_universal
  obtain ⟨V,hV,E,s,t,_,hg,h⟩ := targetGraph hr
  let _ : Fintype V := hV
  obtain ⟨M,hM,_⟩ := fixed_ordinary (act_matrix E)
  refine ⟨Alphabet E,inferInstance,act E,M,letter E,finalWeight (t,2),
    fun n => number s (seed n),number_prim s,hM,
    fun n z => ⟨spread_full E _ _ z,dyadic_full E _ _ z⟩,fun c => ?_⟩
  dsimp only
  rw [number_code]
  have hv := (graph_valid E (s,seed (encode c)) (t,2) hg).trans ((hd c).trans (h _)).symm
  have hgood := good E (s,seed (encode c)) (t,2)
  obtain ⟨h1,h2⟩ := radius_general hM (graph_nonneg E (s,seed (encode c)) (t,2))
  constructor
  · intro hc
    have hn := fun w hw => hc (hv.mp ⟨w,hw⟩)
    exact ⟨h2 hn,lower_none hgood hn⟩
  · intro hc
    obtain ⟨w,hw⟩ := hv.mpr hc
    have hne : ∃ l, ∃ w, Valid (act E) (originScores (s,(seed (encode c):ℤ)))
      (finalWeight (t,2)) w ∧ w.length = l := ⟨_,w,hw,rfl⟩
    have hl : IsLeast {l | ∃ w, Valid (act E) (originScores (s,(seed (encode c):ℤ)))
      (finalWeight (t,2)) w ∧ w.length = l} (Nat.find hne) :=
      ⟨Nat.find_spec hne,fun _ hb => Nat.find_min' hne hb⟩
    exact ⟨_,hl,h1 _ hl,lower_valid hgood hl⟩

/-- Neither the value zero of the tropical radius nor the value one of the
lower spectral radius is a recursively enumerable property. -/
theorem joint_not_re :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (M : A → Weights) (W : B → Mat)
      (τ : Scores) (h : ℕ → ℕ), Primrec h ∧
      ¬ REPred (fun n => Radius (extendedWeights M (tone 2 (h n)) τ) 0) ∧
      ¬ REPred (fun n => LowerRadius (full W (left (tone 2 (h n))) (right τ)) 1) := by
  obtain ⟨A,hA,F,M,W,τ,h,ph,_,_,H⟩ := joint_family
  have hneg (L : ℕ) : (-1:ℝ)/(L+1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  refine ⟨Option A,A,inferInstance,hA,neutralWeights M,W,τ,h,ph,fun he => ?_,fun he => ?_⟩
  · have ha := Partrec.comp he (Primrec.encode (α := Code)).to_comp
    refine ComputablePred.halting_problem_not_re 0 (REPred.of_eq ha fun c => ⟨fun hR hc => ?_,
      fun hc => ((H c).1 hc).1⟩)
    obtain ⟨L,_,hL,_⟩ := (H c).2 hc
    exact (hneg L).ne (hL.unique hR)
  · have ha := Partrec.comp he (Primrec.encode (α := Code)).to_comp
    refine ComputablePred.halting_problem_not_re 0 (REPred.of_eq ha fun c => ⟨fun hR hc => ?_,
      fun hc => ((H c).1 hc).2⟩)
    obtain ⟨L,_,_,hL⟩ := (H c).2 hc
    exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (hneg L)).ne (hL.unique hR)

#print axioms joint_family
#print axioms joint_not_re

end GMachine.Ordinary
end
