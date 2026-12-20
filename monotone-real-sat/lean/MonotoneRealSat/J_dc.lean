import Mathlib

/-!
# Article J — `lem:dc` (différence de circuits monotones), Lean 4 + Mathlib, preuves complètes

Circuits = programmes en ligne droite (`List (Gate n)`), chaque porte ne référant qu'à des portes
antérieures (`Circuit`) ; portes : entrée, constante réelle, `+`, `-`, multiplication par un scalaire
réel, `max`. Taille = nombre de portes. Théorème `dc` : un circuit de taille `s` se transforme en
UN circuit de taille exactement `4s` dont toutes les portes sont `max`, `+`, scalaires `≥ 0`,
constantes `≥ 0` (`Gate.Pos`), et où, pour chaque porte `k` d'origine, les portes `4k+2` (`G`) et
`4k+3` (`H`) calculent des fonctions croissantes avec `v_k = G - H`. C'est l'énoncé de l'article
(« `G`, `H` de taille totale `≤ 4s` », circuits partagés), avec la construction de sa preuve.
-/

noncomputable section

namespace MonotoneRealSat

/-! ### `lem:dc`: circuits as straight-line programs -/

/-- Gates of a real circuit on `n` inputs; arguments are indices of earlier gates. -/
inductive Gate (n : ℕ) : Type
  | input (i : Fin n)
  | const (c : ℝ)
  | add (a b : ℕ)
  | sub (a b : ℕ)
  | smul (c : ℝ) (a : ℕ)
  | mx (a b : ℕ)

namespace Gate
variable {n : ℕ}

/-- Value of a gate given the values `vals` of the earlier gates. -/
def val (x : Fin n → ℝ) (vals : List ℝ) : Gate n → ℝ
  | input i => x i
  | const c => c
  | add a b => vals.getD a 0 + vals.getD b 0
  | sub a b => vals.getD a 0 - vals.getD b 0
  | smul c a => c * vals.getD a 0
  | mx a b => max (vals.getD a 0) (vals.getD b 0)

/-- Gates allowed in a monotone circuit: `max`, `+`, multiplication by a non-negative scalar,
inputs and non-negative constants. -/
def Pos : Gate n → Prop
  | input _ => True
  | const c => 0 ≤ c
  | add _ _ => True
  | sub _ _ => False
  | smul c _ => 0 ≤ c
  | mx _ _ => True

/-- Arguments of the gate are `< k`. -/
def WF (k : ℕ) : Gate n → Prop
  | input _ => True
  | const _ => True
  | add a b => a < k ∧ b < k
  | sub a b => a < k ∧ b < k
  | smul _ a => a < k
  | mx a b => a < k ∧ b < k

end Gate

open Gate

variable {n : ℕ}

/-- Values of all gates of a program. -/
def eval (x : Fin n → ℝ) (gs : List (Gate n)) : List ℝ :=
  gs.foldl (fun vals g => vals ++ [g.val x vals]) []

/-- A circuit: each gate only refers to earlier gates. -/
def Circuit (gs : List (Gate n)) : Prop := ∀ k (h : k < gs.length), (gs[k]).WF k

lemma eval_append (x : Fin n → ℝ) (l₁ l₂ : List (Gate n)) :
    eval x (l₁ ++ l₂) = l₂.foldl (fun vals g => vals ++ [g.val x vals]) (eval x l₁) := by
  simp [eval, List.foldl_append]

lemma eval_snoc (x : Fin n → ℝ) (l : List (Gate n)) (g : Gate n) :
    eval x (l ++ [g]) = eval x l ++ [g.val x (eval x l)] := by
  simp [eval_append]

lemma length_eval (x : Fin n → ℝ) (l : List (Gate n)) : (eval x l).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [eval]
  | append_singleton l g ih => simp [eval_snoc, ih]

lemma getD_snoc (l : List ℝ) (v : ℝ) (m : ℕ) :
    (l ++ [v]).getD m 0 = if m < l.length then l.getD m 0 else if m = l.length then v else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (by simp; omega)]; rfl

lemma getD_app_left (l l' : List ℝ) (m : ℕ) (h : m < l.length) :
    (l ++ l').getD m 0 = l.getD m 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_snoc_eq (l : List ℝ) (v : ℝ) (m : ℕ) (h : m = l.length) :
    (l ++ [v]).getD m 0 = v := by
  subst h; simp

/-- The block of four gates replacing gate number `k`; `G_a` sits at `4a+2`, `H_a` at `4a+3`. -/
def block (k : ℕ) : Gate n → List (Gate n)
  | input i => [const 0, const 0, input i, const 0]
  | const c => [const 0, const 0, const (max c 0), const (max (-c) 0)]
  | add a b => [const 0, const 0, add (4*a+2) (4*b+2), add (4*a+3) (4*b+3)]
  | sub a b => [const 0, const 0, add (4*a+2) (4*b+3), add (4*a+3) (4*b+2)]
  | smul c a => if 0 ≤ c then [const 0, const 0, smul c (4*a+2), smul c (4*a+3)]
      else [const 0, const 0, smul (-c) (4*a+3), smul (-c) (4*a+2)]
  | mx a b => [add (4*a+2) (4*b+3), add (4*b+2) (4*a+3), mx (4*k) (4*k+1),
      add (4*a+3) (4*b+3)]

def transAux : ℕ → List (Gate n) → List (Gate n)
  | _, [] => []
  | k, g :: gs => block k g ++ transAux (k+1) gs

/-- The transformed (monotone) circuit. -/
def trans (gs : List (Gate n)) : List (Gate n) := transAux 0 gs

lemma length_block (k : ℕ) (g : Gate n) : (block k g).length = 4 := by
  cases g <;> simp [block]; split_ifs <;> simp

lemma transAux_snoc (k : ℕ) (gs : List (Gate n)) (g : Gate n) :
    transAux k (gs ++ [g]) = transAux k gs ++ block (k + gs.length) g := by
  induction gs generalizing k with
  | nil => simp [transAux]
  | cons h t ih => simp [transAux, ih]; ring_nf

lemma trans_snoc (gs : List (Gate n)) (g : Gate n) :
    trans (gs ++ [g]) = trans gs ++ block gs.length g := by
  simp [trans, transAux_snoc]

lemma length_trans (gs : List (Gate n)) : (trans gs).length = 4 * gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [trans, transAux]
  | append_singleton l g ih => simp [trans_snoc, ih, length_block]; ring

lemma pos_block (k : ℕ) (g : Gate n) : ∀ g' ∈ block k g, g'.Pos := by
  cases g with
  | smul c a =>
    simp only [block]; split_ifs with h <;> simp [Gate.Pos, h]; linarith
  | _ => simp [block, Gate.Pos]

lemma pos_trans (gs : List (Gate n)) : ∀ g' ∈ trans gs, g'.Pos := by
  induction gs using List.reverseRecOn with
  | nil => simp [trans, transAux]
  | append_singleton l g ih =>
    intro g' hg'
    rw [trans_snoc, List.mem_append] at hg'
    rcases hg' with h | h
    · exact ih g' h
    · exact pos_block _ g g' h

lemma getD_len_add (l l' : List ℝ) (j : ℕ) : (l ++ l').getD (l.length + j) 0 = l'.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega)]
  simp

lemma getD_len (l l' : List ℝ) : (l ++ l').getD l.length 0 = l'.getD 0 0 := by
  simpa using getD_len_add l l' 0

set_option hygiene false in
/-- Unfolds the evaluation of a block of four gates appended to `V`. -/
macro "simp_block" : tactic => `(tactic|
  (simp only [block, List.foldl_cons, List.foldl_nil, Gate.val, List.append_assoc,
     List.singleton_append]
   rw [show 4 * l.length + 2 = V.length + 2 by omega, show 4 * l.length + 3 = V.length + 3 by omega]
   try rw [show 4 * l.length + 1 = V.length + 1 by omega]
   try rw [show 4 * l.length = V.length by omega]
   simp only [getD_len_add, getD_len, List.cons_append, List.nil_append, List.getD_cons_succ,
     List.getD_cons_zero]))

/-- Main invariant of `lem:dc`. -/
lemma trans_correct (x : Fin n → ℝ) (gs : List (Gate n)) (hgs : Circuit gs) :
    ∀ k < gs.length, (eval x (trans gs)).getD (4*k+2) 0 - (eval x (trans gs)).getD (4*k+3) 0
      = (eval x gs).getD k 0 := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton l g ih =>
    have hl : Circuit l := by
      intro k hk
      have := hgs k (by simp; omega)
      simpa [List.getElem_append_left hk] using this
    have hg : g.WF l.length := by
      have := hgs l.length (by simp)
      simpa using this
    have ih := ih hl
    generalize hV : eval x (trans l) = V at ih
    have hVlen : V.length = 4 * l.length := by rw [← hV, length_eval, length_trans]
    have hold : ∀ m < 4 * l.length, (eval x (trans (l ++ [g]))).getD m 0 = V.getD m 0 := by
      intro m hm
      rw [trans_snoc, eval_append, hV]
      have hb := length_block l.length g
      generalize block l.length g = bl at hb ⊢
      match bl, hb with
      | [g0, g1, g2, g3], _ =>
        simp only [List.foldl_cons, List.foldl_nil, getD_snoc, List.length_append,
          List.length_singleton, hVlen]
        split_ifs <;> first | rfl | omega
    intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    rw [eval_snoc, getD_snoc, length_eval]
    rcases Nat.lt_or_ge k l.length with hkl | hkl
    · rw [if_pos hkl, hold _ (by omega), hold _ (by omega)]
      exact ih k hkl
    · have hk' : k = l.length := by omega
      subst hk'
      rw [if_neg (lt_irrefl _), if_pos rfl]
      have hsel : ∀ a < l.length, V.getD (4*a+2) 0 - V.getD (4*a+3) 0 = (eval x l).getD a 0 :=
        ih
      rw [trans_snoc, eval_append, hV]
      cases g with
      | input i => simp_block; ring
      | const c =>
        simp_block
        rw [max_def, max_def]; split_ifs <;> linarith
      | add a b =>
        obtain ⟨ha, hb⟩ := hg
        simp_block
        simp only [fun l' => getD_app_left V l' (4*a+2) (by omega),
          fun l' => getD_app_left V l' (4*b+2) (by omega),
          fun l' => getD_app_left V l' (4*a+3) (by omega),
          fun l' => getD_app_left V l' (4*b+3) (by omega)]
        linarith [hsel a ha, hsel b hb]
      | sub a b =>
        obtain ⟨ha, hb⟩ := hg
        simp_block
        simp only [fun l' => getD_app_left V l' (4*a+2) (by omega),
          fun l' => getD_app_left V l' (4*b+2) (by omega),
          fun l' => getD_app_left V l' (4*a+3) (by omega),
          fun l' => getD_app_left V l' (4*b+3) (by omega)]
        linarith [hsel a ha, hsel b hb]
      | smul c a =>
        have ha : a < l.length := hg
        have e1 := hsel a ha
        by_cases hc : 0 ≤ c
        · simp only [block, if_pos hc]
          simp_block
          simp only [fun l' => getD_app_left V l' (4*a+2) (by omega),
            fun l' => getD_app_left V l' (4*a+3) (by omega)]
          rw [← e1]; ring
        · simp only [block, if_neg hc]
          simp_block
          simp only [fun l' => getD_app_left V l' (4*a+2) (by omega),
            fun l' => getD_app_left V l' (4*a+3) (by omega)]
          rw [← e1]; ring
      | mx a b =>
        obtain ⟨ha, hb⟩ := hg
        simp_block
        simp only [fun l' => getD_app_left V l' (4*b+2) (by omega),
          fun l' => getD_app_left V l' (4*a+3) (by omega),
          fun l' => getD_app_left V l' (4*b+3) (by omega)]
        rw [← hsel a ha, ← hsel b hb, ← max_sub_sub_right]
        congr 1 <;> ring

/-- A program made of `Pos` gates computes non-decreasing functions at every gate. -/
lemma eval_mono (gs : List (Gate n)) (hpos : ∀ g ∈ gs, g.Pos) {x y : Fin n → ℝ} (hxy : x ≤ y) :
    ∀ m, (eval x gs).getD m 0 ≤ (eval y gs).getD m 0 := by
  induction gs using List.reverseRecOn with
  | nil => simp [eval]
  | append_singleton l g ih =>
    have ih := ih (fun g' h => hpos g' (List.mem_append_left _ h))
    have hg : g.Pos := hpos g (by simp)
    intro m
    rw [eval_snoc, eval_snoc, getD_snoc, getD_snoc, length_eval, length_eval]
    split_ifs
    · exact ih m
    · cases g with
      | input i => exact hxy i
      | const c => exact le_rfl
      | add a b => exact add_le_add (ih a) (ih b)
      | sub a b => exact absurd hg id
      | smul c a => exact mul_le_mul_of_nonneg_left (ih a) hg
      | mx a b => exact max_le_max (ih a) (ih b)
    · exact le_rfl

/-- `lem:dc`. Every circuit `gs` with gates `max, +, -`, real scalars and real constants, of size
`s = gs.length`, is turned into one circuit of size exactly `4s` (hence at most `4s`) with gates
`max`, `+`, non-negative scalars and non-negative constants only, in which, for every gate `k` of
`gs`, two gates `G = 4k+2` and `H = 4k+3` compute non-decreasing functions with `v_k = G - H`. -/
theorem dc (gs : List (Gate n)) (hgs : Circuit gs) :
    ∃ gs' : List (Gate n), gs'.length = 4 * gs.length ∧ (∀ g ∈ gs', g.Pos) ∧
      ∀ k < gs.length,
        (∀ x, (eval x gs).getD k 0 = (eval x gs').getD (4*k+2) 0 - (eval x gs').getD (4*k+3) 0) ∧
        Monotone (fun x => (eval x gs').getD (4*k+2) 0) ∧
        Monotone (fun x => (eval x gs').getD (4*k+3) 0) :=
  ⟨trans gs, length_trans gs, pos_trans gs, fun k hk =>
    ⟨fun x => (trans_correct x gs hgs k hk).symm,
     fun _ _ hxy => eval_mono _ (pos_trans gs) hxy _,
     fun _ _ hxy => eval_mono _ (pos_trans gs) hxy _⟩⟩

end MonotoneRealSat

end

#print axioms MonotoneRealSat.dc
