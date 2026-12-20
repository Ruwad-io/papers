/-
# Article A, partie A2 — circuits tropicaux avec partage (pour `thm:bw-upper`)

`Circ s fs` : il existe un circuit tropical **avec partage** (programme en ligne droite) dont les portes
sont des entrées `w_e`, la constante `0`, des `max` binaires et des `+`, ayant **exactement `s` portes `+`**,
et dont la liste des fonctions calculées par ses portes est `fs` (la dernière porte en tête).  Pas de porte
scalaire, pas d'autre constante que `0` : c'est le modèle « tropical circuit without scalar gates, with no
constant other than 0 » de `thm:bw-upper`.  Un `max` d'arité `k` est un peigne de `k-1` `max` binaires (qui
ne coûtent rien).
-/
import Mathlib

set_option linter.unusedSectionVars false

namespace MatroidsBranchWidth

variable {E : Type}

/-- Fonctions de `ℝ^E` dans `ℝ`. -/
abbrev Fn (E : Type) := (E → ℝ) → ℝ

/-- Programme en ligne droite (circuit avec partage) : `Circ s fs`. -/
inductive Circ : ℕ → List (Fn E) → Prop
  | nil : Circ 0 []
  | var {s : ℕ} {fs : List (Fn E)} (e : E) : Circ s fs → Circ s ((fun w => w e) :: fs)
  | zero {s : ℕ} {fs : List (Fn E)} : Circ s fs → Circ s ((fun _ => 0) :: fs)
  | max {s : ℕ} {fs : List (Fn E)} {f g : Fn E} : Circ s fs → f ∈ fs → g ∈ fs →
      Circ s ((fun w => Max.max (f w) (g w)) :: fs)
  | add {s : ℕ} {fs : List (Fn E)} {f g : Fn E} : Circ s fs → f ∈ fs → g ∈ fs →
      Circ (s + 1) ((fun w => f w + g w) :: fs)

/-- Mise en séquence de deux circuits. -/
theorem Circ.append {s₁ : ℕ} {fs₁ : List (Fn E)} (h₁ : Circ s₁ fs₁) :
    ∀ {s₂ : ℕ} {fs₂ : List (Fn E)}, Circ s₂ fs₂ → Circ (s₁ + s₂) (fs₂ ++ fs₁) := by
  intro s₂ fs₂ h₂
  induction h₂ with
  | nil => simpa using h₁
  | var e _ ih => exact Circ.var e ih
  | zero _ ih => exact Circ.zero ih
  | max _ hf hg ih => exact Circ.max ih (List.mem_append_left _ hf) (List.mem_append_left _ hg)
  | add _ hf hg ih => exact Circ.add ih (List.mem_append_left _ hf) (List.mem_append_left _ hg)

/-- Maximum d'une liste non vide de fonctions (peigne de `max` binaires). -/
def lmax : List (Fn E) → Fn E
  | [] => fun _ => 0
  | [f] => f
  | f :: g :: l => fun w => Max.max (f w) (lmax (g :: l) w)

theorem lmax_spec : ∀ (l : List (Fn E)), l ≠ [] → ∀ w,
    (∀ f ∈ l, f w ≤ lmax l w) ∧ ∃ f ∈ l, lmax l w = f w
  | [], h, _ => absurd rfl h
  | [f], _, w => ⟨by simp [lmax], f, by simp [lmax]⟩
  | f :: g :: l, _, w => by
      obtain ⟨h1, f', hf', he⟩ := lmax_spec (g :: l) (by simp) w
      refine ⟨?_, ?_⟩
      · intro f'' hf''
        simp only [List.mem_cons] at hf''
        simp only [lmax]
        rcases hf'' with rfl | hf''
        · exact le_max_left _ _
        · exact le_max_of_le_right (h1 f'' (by simpa using hf''))
      · simp only [lmax]
        rcases le_total (f w) (lmax (g :: l) w) with h | h
        · exact ⟨f', List.mem_cons_of_mem _ hf', by rw [max_eq_right h, he]⟩
        · exact ⟨f, by simp, by rw [max_eq_left h]⟩

/-- On peut ajouter le maximum d'une liste non vide de portes existantes, sans porte `+`. -/
theorem Circ.addLmax {s : ℕ} {fs : List (Fn E)} (h : Circ s fs) :
    ∀ l : List (Fn E), l ≠ [] → (∀ f ∈ l, f ∈ fs) →
      ∃ fs', Circ s fs' ∧ lmax l ∈ fs' ∧ ∀ f ∈ fs, f ∈ fs'
  | [], hl, _ => absurd rfl hl
  | [f], _, hsub => ⟨fs, h, by simpa [lmax] using hsub f (by simp), fun _ hf => hf⟩
  | f :: g :: l, _, hsub => by
      obtain ⟨fs', h', hm, hsub'⟩ := h.addLmax (g :: l) (by simp)
        (fun f' hf' => hsub f' (List.mem_cons_of_mem _ hf'))
      refine ⟨_ :: fs', Circ.max h' (hsub' f (hsub f (by simp))) hm, by simp [lmax], ?_⟩
      intro f' hf'; exact List.mem_cons_of_mem _ (hsub' f' hf')

/-- On peut ajouter les maxima d'une famille de listes non vides. -/
theorem Circ.addLmaxs {s : ℕ} {fs : List (Fn E)} (h : Circ s fs) :
    ∀ Ls : List (List (Fn E)), (∀ l ∈ Ls, l ≠ [] ∧ ∀ f ∈ l, f ∈ fs) →
      ∃ fs', Circ s fs' ∧ (∀ l ∈ Ls, lmax l ∈ fs') ∧ ∀ f ∈ fs, f ∈ fs'
  | [], _ => ⟨fs, h, by simp, fun _ hf => hf⟩
  | l :: Ls, hL => by
      obtain ⟨fs', h', hm, hsub⟩ := h.addLmaxs Ls (fun l' hl' => hL l' (by simp [hl']))
      obtain ⟨fs'', h'', hm', hsub'⟩ := h'.addLmax l (hL l (by simp)).1
        (fun f hf => hsub f ((hL l (by simp)).2 f hf))
      refine ⟨fs'', h'', ?_, fun f hf => hsub' f (hsub f hf)⟩
      intro l' hl'
      simp only [List.mem_cons] at hl'
      rcases hl' with rfl | hl'
      · exact hm'
      · exact hsub' _ (hm l' hl')

/-- On peut ajouter les sommes d'une liste de paires de portes existantes : une porte `+` par paire. -/
theorem Circ.addPairs {s : ℕ} {fs : List (Fn E)} (h : Circ s fs) :
    ∀ P : List (Fn E × Fn E), (∀ p ∈ P, p.1 ∈ fs ∧ p.2 ∈ fs) →
      ∃ fs', Circ (s + P.length) fs' ∧ (∀ p ∈ P, (fun w => p.1 w + p.2 w) ∈ fs') ∧
        ∀ f ∈ fs, f ∈ fs'
  | [], _ => ⟨fs, by simpa using h, by simp, fun _ hf => hf⟩
  | p :: P, hP => by
      obtain ⟨fs', h', hm, hsub⟩ := h.addPairs P (fun p' hp' => hP p' (by simp [hp']))
      have hp := hP p (by simp)
      refine ⟨_ :: fs', by simpa [Nat.add_assoc, Nat.add_comm 1] using Circ.add h' (hsub _ hp.1) (hsub _ hp.2),
        ?_, fun f hf => List.mem_cons_of_mem _ (hsub f hf)⟩
      intro p' hp'
      simp only [List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · simp
      · exact List.mem_cons_of_mem _ (hm p' hp')

end MatroidsBranchWidth

#print axioms MatroidsBranchWidth.Circ.addLmax
