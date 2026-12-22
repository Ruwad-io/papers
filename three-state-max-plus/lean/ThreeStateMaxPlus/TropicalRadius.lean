import ThreeStateMaxPlus.TropicalThree
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Bounds.Basic

/-!
Exact value of the tropical joint spectral radius on the instances with
three states. If L is the least length of a word whose three terminal
scores are all nonpositive, the radius is -1/(L+1). Without such a word
it is zero.
-/

open Relation Encodable
open Nat.Partrec Nat.Partrec.Code
open scoped Classical
noncomputable section

namespace GMachine.Tropical

variable {A : Type} {F : A → Op} {M : A → Weights} {ι τ : Scores} {L : ℕ}

/-- All three terminal scores are nonpositive. -/
def Valid (F : A → Op) (ι τ : Scores) (w : List A) : Prop :=
  ∀ j, run F w ι j + τ j ≤ 0

/-- Largest entry of the product along a word. -/
def value (F : A → Op) (w : List A) : ℤ := upper (run F w (fun _ => 0))

theorem value_paths (h : ∀ a, Represents (M a) (F a)) (w : List A) :
    IsGreatest {s | ∃ i j, PathScore M i w j s} (value F w) := by
  constructor
  · obtain ⟨j,hj⟩ := upper_eq (run F w (fun _ => 0))
    obtain ⟨i,s,hp,hs⟩ := run_attained h w (fun _ => 0) j
    refine ⟨i,j,?_⟩
    have : value F w = s := by unfold value; rw [hj,hs]; simp
    rwa [this]
  · rintro s ⟨i,j,hp⟩
    have h1 := hp.le_run h (fun _ => 0)
    have h2 := le_upper (run F w (fun _ => 0)) j
    unfold value
    omega

/-- Each completed valid block costs one unit and L+1 letters. -/
theorem orbit_bound (hF : ∀ a, ShiftBound (F a))
    (h0 : ∀ w, ∃ j, 0 ≤ run F w ι j + τ j)
    (hL : ∀ w, Valid F ι τ w → L ≤ w.length) (v : List (Option A)) :
    ∃ (u : List A) (k : ℕ), (L+1)*k + u.length ≤ v.length ∧
      ∀ i, run F u ι i ≤ run (extended F ι τ) v ι i + k := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨[],0,by simp,by simp⟩
  | append_singleton v a ih =>
    obtain ⟨u,k,hk,hu⟩ := ih
    rw [run_append]
    cases a with
    | some a =>
      refine ⟨u ++ [a],k,by simp; omega,?_⟩
      rw [run_append]
      exact hF a _ _ _ hu
    | none =>
      by_cases hv : Valid F ι τ u
      · obtain ⟨j,hj⟩ := h0 u
        refine ⟨[],k+1,?_,fun i => ?_⟩
        · have := hL u hv
          simp only [List.length_nil,List.length_append,List.length_singleton]
          rw [Nat.mul_succ]
          omega
        · have hh := le_upper (fun i => run (extended F ι τ) v ι i + τ i) j
          specialize hu j
          change ι i ≤ upper (fun k => run (extended F ι τ) v ι k + τ k) - 1 + ι i + (k+1:ℕ)
          push_cast
          omega
      · unfold Valid at hv
        push Not at hv
        obtain ⟨j,hj⟩ := hv
        refine ⟨[],k,by simp; omega,fun i => ?_⟩
        have hh := le_upper (fun i => run (extended F ι τ) v ι i + τ i) j
        specialize hu j
        change ι i ≤ upper (fun k => run (extended F ι τ) v ι k + τ k) - 1 + ι i + k
        omega

def rep (w : List A) : ℕ → List A
  | 0 => []
  | n+1 => rep w n ++ w

theorem rep_length (w : List A) (n : ℕ) : (rep w n).length = n * w.length := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep,List.length_append,ih,Nat.succ_mul]

theorem rep_ne {w : List A} (hw : w ≠ []) (n : ℕ) : rep w (n+1) ≠ [] := by
  simp [rep,hw]

theorem run_rep (hF : ∀ a, ShiftBound (F a)) (w : List A) (n : ℕ) (j : Fin 3) :
    run F (rep w n) (fun _ => 0) j ≤ n * value F w := by
  induction n generalizing j with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep,run_append]
    have h := run_shift hF w (run F (rep w n) (fun _ => 0)) (fun _ => 0) (n*value F w)
      (by intro i; simpa using ih i) j
    have hu := le_upper (run F w (fun _ => 0)) j
    have : ((n+1:ℕ):ℤ) * value F w = n * value F w + value F w := by push_cast; ring
    rw [this]
    change _ ≤ value F w at hu
    omega

/-- Removal of a bounded error by taking powers. -/
theorem absorb {a b : ℤ} (c : ℤ) (h : ∀ n : ℕ, n*a ≤ n*b + c) : a ≤ b := by
  by_contra hn
  have h1 := h (c.toNat+1)
  have h2 : (c.toNat+1:ℕ)*(b+1) ≤ (c.toNat+1:ℕ)*a :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have h3 : c ≤ c.toNat := Int.self_le_toNat c
  push_cast at *
  nlinarith

theorem value_lower (hF : ∀ a, ShiftBound (F a))
    (h0 : ∀ w, ∃ j, 0 ≤ run F w ι j + τ j)
    (hL : ∀ w, Valid F ι τ w → L ≤ w.length) (w : List (Option A)) :
    -(w.length:ℤ) ≤ (L+1) * value (extended F ι τ) w := by
  have he := extended_shift hF ι τ
  apply absorb ((L+1)*(upper ι + upper τ))
  intro n
  obtain ⟨u,k,hk,hu⟩ := orbit_bound hF h0 hL (rep w n)
  obtain ⟨j,hj⟩ := h0 u
  specialize hu j
  have h1 := run_shift he (rep w n) ι (fun _ => 0) (upper ι)
    (by intro i; have := le_upper ι i; omega) j
  have h2 := run_rep he w n j
  have h3 := le_upper τ j
  have h4 : -(k:ℤ) ≤ n * value (extended F ι τ) w + (upper ι + upper τ) := by omega
  have h5 := mul_le_mul_of_nonneg_left h4 (show (0:ℤ) ≤ L+1 by omega)
  rw [rep_length] at hk
  have hk' : ((L:ℤ)+1)*k ≤ n*w.length := by
    exact_mod_cast (Nat.le_add_right _ _).trans hk
  nlinarith

/-- Without a valid word every value is nonnegative. -/
theorem value_nonneg (hF : ∀ a, ShiftBound (F a))
    (h0 : ∀ w, ∃ j, 0 ≤ run F w ι j + τ j)
    (hn : ∀ w, ¬Valid F ι τ w) (w : List (Option A)) :
    0 ≤ value (extended F ι τ) w := by
  have h := value_lower (L := w.length) hF h0 (fun u hu => (hn u hu).elim) w
  by_contra hc
  have h1 := mul_le_mul_of_nonneg_left (show value (extended F ι τ) w ≤ -1 by omega)
    (show (0:ℤ) ≤ w.length+1 by omega)
  omega

def loopWord (v : List A) : List (Option A) := none :: v.map some

theorem value_upper (hF : ∀ a, ShiftBound (F a)) {v : List A}
    (hv : Valid F ι τ v) (n : ℕ) :
    value (extended F ι τ) (rep (loopWord v) (n+1)) ≤
      upper τ + upper (run F v ι) - (n+1) := by
  have key (x : Scores) (j : Fin 3) : run (extended F ι τ) (loopWord v) x j ≤
      run F v ι j + (upper (fun i => x i + τ i) - 1) := by
    rw [loopWord,run_cons,extended_some]
    exact run_shift hF v _ _ _ (fun i => by
      change upper (fun i => x i + τ i) - 1 + ι i ≤ _; omega) j
  have all : ∀ n : ℕ, ∀ j, run (extended F ι τ) (rep (loopWord v) (n+1)) (fun _ => 0) j ≤
      run F v ι j + (upper τ - (n+1)) := by
    intro n
    induction n with
    | zero =>
      intro j
      have h := key (fun _ => 0) j
      simpa [rep] using h
    | succ n ih =>
      intro j
      rw [rep,run_append]
      refine (key _ j).trans ?_
      obtain ⟨i,hi⟩ := upper_eq (fun i =>
        run (extended F ι τ) (rep (loopWord v) (n+1)) (fun _ => 0) i + τ i)
      rw [hi]
      have h1 := ih i
      have h2 := hv i
      push_cast
      omega
  obtain ⟨j,hj⟩ := upper_eq (run (extended F ι τ) (rep (loopWord v) (n+1)) (fun _ => 0))
  have h1 := all n j
  have h2 := le_upper (run F v ι) j
  unfold value
  rw [hj]
  omega

/-- The joint spectral radius as an infimum over nonempty words of the
largest path weight divided by the length. -/
def Radius (M : A → Weights) (r : ℝ) : Prop :=
  IsGLB {x : ℝ | ∃ w : List A, w ≠ [] ∧ ∃ s : ℤ,
    IsGreatest {s | ∃ i j, PathScore M i w j s} s ∧ x = s / w.length} r

theorem radius_iff (h : ∀ a, Represents (M a) (F a)) (r : ℝ) :
    Radius M r ↔ IsGLB {x : ℝ | ∃ w : List A, w ≠ [] ∧ x = value F w / w.length} r := by
  unfold Radius
  have : {x : ℝ | ∃ w : List A, w ≠ [] ∧ ∃ s : ℤ,
      IsGreatest {s | ∃ i j, PathScore M i w j s} s ∧ x = s / w.length} =
      {x : ℝ | ∃ w : List A, w ≠ [] ∧ x = value F w / w.length} := by
    ext x
    constructor
    · rintro ⟨w,hw,s,hs,rfl⟩
      exact ⟨w,hw,by rw [hs.unique (value_paths h w)]⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w,hw,_,value_paths h w,rfl⟩
  rw [this]

theorem length_pos {w : List A} (hw : w ≠ []) : (0:ℝ) < w.length := by
  exact_mod_cast List.length_pos_iff.mpr hw

theorem radius_valid (hF : ∀ a, ShiftBound (F a))
    (h0 : ∀ w, ∃ j, 0 ≤ run F w ι j + τ j)
    (hL : IsLeast {l | ∃ w, Valid F ι τ w ∧ w.length = l} L) :
    IsGLB {x : ℝ | ∃ w : List (Option A), w ≠ [] ∧
      x = value (extended F ι τ) w / w.length} (-1/(L+1)) := by
  have hp : (0:ℝ) < L+1 := by positivity
  constructor
  · rintro x ⟨w,hw,rfl⟩
    have h := value_lower hF h0 (fun u hu => hL.2 ⟨u,hu,rfl⟩) w
    have h' : -(w.length:ℝ) ≤ (L+1) * value (extended F ι τ) w := by exact_mod_cast h
    rw [div_le_div_iff₀ hp (length_pos hw)]
    linarith
  · intro b hb
    obtain ⟨v,hv,hl⟩ := hL.1
    let c : ℝ := (upper τ + upper (run F v ι) : ℤ)
    have hh (n : ℕ) : b ≤ (c/(L+1)) * (1/((n:ℝ)+1)) + (-1/(L+1)) := by
      have hx := hb ⟨rep (loopWord v) (n+1),rep_ne (by simp [loopWord]) n,rfl⟩
      refine hx.trans ?_
      have hlen : ((rep (loopWord v) (n+1)).length:ℝ) = (n+1)*(L+1) := by
        rw [rep_length]; simp [loopWord,hl]
      have hu : ((value (extended F ι τ) (rep (loopWord v) (n+1)):ℤ):ℝ) ≤ c - (n+1) := by
        have := value_upper hF hv n
        unfold c
        exact_mod_cast this
      rw [hlen]
      have hn : (0:ℝ) < n+1 := by positivity
      calc _ ≤ (c-(n+1))/((n+1)*(L+1)) := by gcongr
        _ = _ := by field_simp; ring
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (c/(L+1))
    have ht' := ht.add_const (-1/((L:ℝ)+1))
    rw [mul_zero,zero_add] at ht'
    exact ge_of_tendsto' ht' hh

theorem radius_none (hF : ∀ a, ShiftBound (F a))
    (h0 : ∀ w, ∃ j, 0 ≤ run F w ι j + τ j) (hn : ∀ w, ¬Valid F ι τ w)
    (a : A) (ha : F a = id) :
    IsGLB {x : ℝ | ∃ w : List (Option A), w ≠ [] ∧
      x = value (extended F ι τ) w / w.length} 0 := by
  constructor
  · rintro x ⟨w,hw,rfl⟩
    have h := value_nonneg hF h0 hn w
    have h' : (0:ℝ) ≤ value (extended F ι τ) w := by exact_mod_cast h
    positivity
  · intro b hb
    refine hb ⟨[some a],by simp,?_⟩
    have : value (extended F ι τ) [some a] = 0 := by
      unfold value
      obtain ⟨j,hj⟩ := upper_eq (run (extended F ι τ) [some a] (fun _ => 0))
      rw [hj]
      change F a (fun _ => 0) j = 0
      rw [ha]; rfl
    simp [this]

/- A neutral letter. -/
def neutral (F : A → Op) : Option A → Op
  | Option.none => id
  | some a => F a

def neutralWeights (M : A → Weights) : Option A → Weights
  | Option.none => fun i j => if i = j then some 0 else Option.none
  | some a => M a

theorem neutral_represents (h : ∀ a, Represents (M a) (F a)) (a : Option A) :
    Represents (neutralWeights M a) (neutral F a) := by
  cases a with
  | some a => exact h a
  | none =>
    intro x j
    refine ⟨⟨j,0,by simp [neutralWeights],by simp [neutral]⟩,?_⟩
    intro i e he
    simp only [neutralWeights] at he
    split at he
    · rename_i hij
      cases he
      simp [neutral,hij]
    · contradiction

theorem neutral_run (w : List (Option A)) (x : Scores) :
    run (neutral F) w x = run F (w.filterMap id) x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => cases a <;> exact ih _

theorem neutral_some (w : List A) : (w.map some).filterMap id = w := by simp

/-- The neutral letter does not change the shortest valid length. -/
theorem neutral_least (hL : IsLeast {l | ∃ w, Valid F ι τ w ∧ w.length = l} L) :
    IsLeast {l | ∃ w, Valid (neutral F) ι τ w ∧ w.length = l} L := by
  obtain ⟨⟨v,hv,hl⟩,hm⟩ := hL
  constructor
  · refine ⟨v.map some,?_,by simpa using hl⟩
    intro j
    rw [neutral_run,neutral_some]
    exact hv j
  · rintro l ⟨w,hw,rfl⟩
    refine (hm ⟨w.filterMap id,?_,rfl⟩).trans (List.length_filterMap_le _ _)
    intro j
    rw [← neutral_run]
    exact hw j

/-- General statement for matrices with three states. -/
theorem radius_general (h : ∀ a, Represents (M a) (F a))
    (h0 : ∀ w, ∃ j, 0 ≤ run F w ι j + τ j) :
    (∀ L, IsLeast {l | ∃ w, Valid F ι τ w ∧ w.length = l} L →
      Radius (extendedWeights (neutralWeights M) ι τ) (-1/(L+1))) ∧
    ((∀ w, ¬Valid F ι τ w) → Radius (extendedWeights (neutralWeights M) ι τ) 0) := by
  have hr := neutral_represents h
  have hs : ∀ a, ShiftBound (neutral F a) := fun a => MatrixLetter.shiftBound ⟨_,hr a⟩
  have h0' : ∀ w, ∃ j, 0 ≤ run (neutral F) w ι j + τ j := fun w => by
    rw [neutral_run]; exact h0 _
  constructor
  · intro L hL
    rw [radius_iff (extended_represents hr ι τ)]
    exact radius_valid hs h0' (neutral_least hL)
  · intro hn
    rw [radius_iff (extended_represents hr ι τ)]
    refine radius_none hs h0' (fun w hw => hn (w.filterMap id) ?_) Option.none rfl
    intro j
    rw [← neutral_run]
    exact hw j

section Graph
variable {V : Type} [Fintype V]

theorem graph_nonneg (E : Edges V) (o t : V × ℤ) (w : List (Alphabet E)) :
    ∃ j, 0 ≤ run (act E) w (originScores o) j + finalWeight t j := by
  by_contra hn
  push Not at hn
  have h := (invariant E o w).1
  have h' := mass_tone 2 (code t.1 t.2)
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  unfold mass at *
  unfold finalWeight originScores at *
  omega

theorem graph_valid (E : Edges V) (o t : V × ℤ)
    (hd : ∀ v a, (v,a,t.1) ∈ E → a.d = Shape.aa) :
    (∃ w, Valid (act E) (originScores o) (finalWeight t) w) ↔
      ReflTransGen (arc E) o t := by
  have h := graphTest E o t hd
  rw [← not_iff_not,← h]
  unfold Valid
  push Not
  exact forall_congr' fun w => exists_congr fun j => by omega

end Graph

/-- Finitely many fixed matrices with three states and one further matrix
that depends on the input through a primitive recursive number. The joint
spectral radius is zero if the computation diverges. If it halts, the
radius is -1/(L+1), with L the shortest length of a valid word. -/
theorem radius_family :
    ∃ (A : Type) (_ : Fintype A) (F : A → Op) (M : A → Weights) (τ : Scores) (h : ℕ → ℕ),
      Primrec h ∧ (∀ a, Represents (M a) (F a)) ∧ ∀ c : Code,
        let ι := tone 2 (h (encode c))
        (¬(eval c 0).Dom → Radius (extendedWeights (neutralWeights M) ι τ) 0) ∧
        ((eval c 0).Dom → ∃ L : ℕ, IsLeast {l | ∃ w, Valid F ι τ w ∧ w.length = l} L ∧
          Radius (extendedWeights (neutralWeights M) ι τ) (-1/(L+1))) := by
  obtain ⟨r,hr,hd⟩ := one_universal
  obtain ⟨V,hV,E,s,t,_,hg,h⟩ := targetGraph hr
  let _ : Fintype V := hV
  obtain ⟨M,hM,_⟩ := fixed_ordinary (act_matrix E)
  refine ⟨Alphabet E,inferInstance,act E,M,finalWeight (t,2),fun n => number s (seed n),
    number_prim s,hM,fun c => ?_⟩
  dsimp only
  rw [number_code]
  have hv := (graph_valid E (s,seed (encode c)) (t,2) hg).trans ((hd c).trans (h _)).symm
  obtain ⟨h1,h2⟩ := radius_general hM (graph_nonneg E (s,seed (encode c)) (t,2))
  constructor
  · intro hc
    exact h2 fun w hw => hc (hv.mp ⟨w,hw⟩)
  · intro hc
    obtain ⟨w,hw⟩ := hv.mpr hc
    have hne : ∃ l, ∃ w, Valid (act E) (originScores (s,(seed (encode c):ℤ)))
      (finalWeight (t,2)) w ∧ w.length = l := ⟨_,w,hw,rfl⟩
    have hl : IsLeast {l | ∃ w, Valid (act E) (originScores (s,(seed (encode c):ℤ)))
      (finalWeight (t,2)) w ∧ w.length = l} (Nat.find hne) :=
      ⟨Nat.find_spec hne,fun _ hb => Nat.find_min' hne hb⟩
    exact ⟨_,hl,h1 _ hl⟩

/-- The sign of the radius decides halting. -/
theorem radius_not_re :
    ∃ (A : Type) (_ : Fintype A) (M : A → Weights) (τ : Scores) (h : ℕ → ℕ),
      Primrec h ∧ ¬ REPred (fun n => ∃ r : ℝ, 0 ≤ r ∧
        Radius (extendedWeights M (tone 2 (h n)) τ) r) := by
  obtain ⟨A,hA,F,M,τ,h,ph,_,H⟩ := radius_family
  refine ⟨Option A,inferInstance,neutralWeights M,τ,h,ph,fun he => ?_⟩
  have ha := Partrec.comp he (Primrec.encode (α := Code)).to_comp
  refine ComputablePred.halting_problem_not_re 0 (REPred.of_eq ha fun c => ?_)
  constructor
  · rintro ⟨r,hr,hR⟩ hc
    obtain ⟨L,_,hL⟩ := (H c).2 hc
    have := hR.unique hL
    have hn : (-1:ℝ)/(L+1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    linarith
  · intro hc
    exact ⟨0,le_rfl,(H c).1 hc⟩

#print axioms value_paths
#print axioms radius_general
#print axioms radius_family
#print axioms radius_not_re

end GMachine.Tropical
end
