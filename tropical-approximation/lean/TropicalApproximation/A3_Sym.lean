/-
# Article A, partie A3 — symétrisation (`sec:as-sym`) : `lem:as-sym`, `thm:as-sym`

* `lem:as-sym` (a) : `TropicalApproximation.adds_symm`, `TropicalApproximation.eval_symm` ;
  (b) : `TropicalApproximation.as_sym_min`, `TropicalApproximation.as_sym_sum`, `TropicalApproximation.as_sym_transitive` ;
  (c) : `TropicalApproximation.as_sym_upper`, `TropicalApproximation.as_sym_lower`.
* `thm:as-sym` : `TropicalApproximation.thm_as_sym_relations` (les relations affichées et la taille),
  `TropicalApproximation.thm_as_sym_a` (partie (a)), `TropicalApproximation.thm_as_sym_b` (partie (b)).

Écarts (à lire) :
* `lem:as-sym` est énoncé pour un groupe fini **quelconque** `G` agissant sur l'ensemble des arêtes
  (l'article : un groupe de permutations des sommets, agissant sur les arêtes) ; c'est plus général.
  Dans (c), `H` est une fonction quelconque invariante sous `G` (l'article : `H = H_n`, invariante car une
  permutation des sommets envoie arbres couvrants sur arbres couvrants ; cette invariance de `H_n`
  n'est pas formalisée ici, d'où « partiel » pour (c)).
* `thm:as-sym` : sommets = `ℙ¹(𝔽_q)` (`n = q + 1` points), `G` = groupe de `lem:as-pgl`.  La partie (a)
  utilise `thm:three`(b) (partie A1) comme **hypothèse explicite** `ThreeB` ; la partie (b) prend, comme
  l'article, la borne `L` en hypothèse.
* Modèle en arbre : le nombre de portes `+` est compté dans l'arbre (voir `A3_Basic`).
-/
import TropicalApproximation.A3_Basic
import TropicalApproximation.A3_PGL

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace TropicalApproximation

/-! ## Renommage, sommes de portes -/

section Rename

variable {E : Type}

/-- Le circuit renommé : chaque entrée `w_e` devient `w_{f(e)}`. -/
def Gate.rename (f : E → E) : Gate E → Gate E
  | .var i => .var (f i)
  | .zero => .zero
  | .max a b => .max (a.rename f) (b.rename f)
  | .add a b => .add (a.rename f) (b.rename f)
  | .smul c hc a => .smul c hc (a.rename f)

theorem eval_rename (f : E → E) (w : E → ℝ) : ∀ g : Gate E, (g.rename f).eval w = g.eval (w ∘ f)
  | .var i => rfl
  | .zero => rfl
  | .max a b => by simp [Gate.rename, Gate.eval, eval_rename f w a, eval_rename f w b]
  | .add a b => by simp [Gate.rename, Gate.eval, eval_rename f w a, eval_rename f w b]
  | .smul c hc a => by simp [Gate.rename, Gate.eval, eval_rename f w a]

theorem adds_rename (f : E → E) : ∀ g : Gate E, (g.rename f).adds = g.adds
  | .var i => rfl
  | .zero => rfl
  | .max a b => by simp [Gate.rename, Gate.adds, adds_rename f a, adds_rename f b]
  | .add a b => by simp [Gate.rename, Gate.adds, adds_rename f a, adds_rename f b]
  | .smul c hc a => by simp [Gate.rename, Gate.adds, adds_rename f a]

/-- Somme d'une liste de portes avec `len - 1` portes `+`. -/
def gsum : List (Gate E) → Gate E
  | [] => .zero
  | [g] => g
  | g :: h :: l => .add g (gsum (h :: l))

theorem eval_gsum (w : E → ℝ) : ∀ l : List (Gate E), (gsum l).eval w = (l.map (Gate.eval w)).sum
  | [] => by simp [gsum, Gate.eval]
  | [g] => by simp [gsum]
  | g :: h :: l => by
      rw [gsum, Gate.eval, eval_gsum w (h :: l)]; simp

theorem adds_gsum : ∀ l : List (Gate E), l ≠ [] → (gsum l).adds + 1 = (l.map Gate.adds).sum + l.length
  | [], h => absurd rfl h
  | [g], _ => by simp [gsum]
  | g :: h :: l, _ => by
      have := adds_gsum (h :: l) (by simp)
      simp only [gsum, Gate.adds, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
      omega

end Rename

/-! ## Moyenne sur un groupe fini -/

section Avg

variable {E : Type} [Fintype E] [DecidableEq E]
variable {G : Type} [Group G] [Fintype G] [MulAction G E]

/-- `Φ_G = (1/|G|) ∑_{π ∈ G} Φ^π`, avec `Φ^π(w) = Φ(π·w)`, `(π·w)_e = w_{π e}`. -/
noncomputable def symm (G : Type) [Group G] [Fintype G] [MulAction G E] (Φ : Gate E) : Gate E :=
  .smul (1 / (Fintype.card G : ℝ)) (by have := Fintype.card_pos (α := G); positivity)
    (gsum ((Finset.univ : Finset G).toList.map (fun π => Φ.rename (fun e => π • e))))

theorem eval_symm (Φ : Gate E) (w : E → ℝ) :
    (symm G Φ).eval w = (1 / (Fintype.card G : ℝ)) * ∑ π : G, Φ.eval (fun e => w (π • e)) := by
  simp only [symm, Gate.eval, eval_gsum, List.map_map]
  congr 1
  rw [Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  intro π _
  simp [Function.comp_def, eval_rename]

/-- **`lem:as-sym` (a).**  `Φ_G` est calculé par un circuit à `|G|(s+1) - 1` portes `+`. -/
theorem adds_symm (Φ : Gate E) : (symm G Φ).adds + 1 = Fintype.card G * (Φ.adds + 1) := by
  simp only [symm, Gate.adds]
  rw [adds_gsum _ (by simp [Finset.toList_eq_nil, Finset.univ_nonempty.ne_empty])]
  simp [List.map_map, Function.comp_def, adds_rename, Finset.length_toList]
  ring

/-- `π • F = {π e : e ∈ F}`. -/
def act (π : G) (F : Finset E) : Finset E := F.image (π • ·)

theorem act_mul (a b : G) (F : Finset E) : act (a * b) F = act a (act b F) := by
  simp [act, Finset.image_image, Function.comp_def, mul_smul]

theorem act_one (F : Finset E) : act (1 : G) F = F := by simp [act]

theorem act_inv_act (a : G) (F : Finset E) : act a⁻¹ (act a F) = F := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (a : G) (F : Finset E) : act a (act a⁻¹ F) = F := by
  rw [← act_mul, mul_inv_cancel, act_one]

/-- `𝟙_F ∘ (π •) = 𝟙_{π⁻¹ F}`. -/
theorem ind_comp_smul (π : G) (F : Finset E) : (fun e => ind F (π • e)) = ind (act π⁻¹ F) := by
  funext e
  simp only [ind, act, Finset.mem_image]
  congr 1
  apply propext
  constructor
  · intro h; exact ⟨π • e, h, by simp⟩
  · rintro ⟨x, hx, rfl⟩; simpa using hx

/-- La moyenne abstraite `f_G(F) = (1/|G|) ∑_π f(π⁻¹ F)`. -/
noncomputable def avg (G : Type) [Group G] [Fintype G] [MulAction G E] (f : Finset E → ℝ)
    (F : Finset E) : ℝ :=
  (1 / (Fintype.card G : ℝ)) * ∑ π : G, f (act π⁻¹ F)

theorem eval_symm_ind (Φ : Gate E) (F : Finset E) :
    (symm G Φ).eval (ind F) = avg G (fun F => Φ.eval (ind F)) F := by
  rw [eval_symm, avg]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  rw [ind_comp_smul]

/-- Famille invariante. -/
def Invariant (G : Type) [Group G] [MulAction G E] (𝓕 : Finset (Finset E)) : Prop :=
  ∀ π : G, ∀ F ∈ 𝓕, act π F ∈ 𝓕

/-- **`lem:as-sym` (b), minimum.** -/
theorem as_sym_min (f : Finset E → ℝ) {𝓕 : Finset (Finset E)} (h𝓕 : Invariant G 𝓕) (m : ℝ)
    (hm : ∀ F' ∈ 𝓕, m ≤ f F') {F : Finset E} (hF : F ∈ 𝓕) : m ≤ avg G f F := by
  have hpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [avg]
  have : ∑ _π : G, m ≤ ∑ π : G, f (act π⁻¹ F) :=
    Finset.sum_le_sum fun π _ => hm _ (h𝓕 π⁻¹ F hF)
  simp only [sum_const, card_univ, nsmul_eq_mul] at this
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos]
  linarith

/-- Une permutation d'une famille invariante ne change pas la somme. -/
theorem sum_act (f : Finset E → ℝ) {𝓕 : Finset (Finset E)} (h𝓕 : Invariant G 𝓕) (σ : G) :
    ∑ F ∈ 𝓕, f (act σ F) = ∑ F ∈ 𝓕, f F := by
  apply Finset.sum_nbij' (act σ) (act σ⁻¹)
  · intro F hF; exact h𝓕 σ F hF
  · intro F hF; exact h𝓕 σ⁻¹ F hF
  · intro F _; exact act_inv_act σ F
  · intro F _; exact act_act_inv σ F
  · intro F _; rfl

/-- **`lem:as-sym` (b), moyenne.**  `∑_{F ∈ 𝓕} Φ_G(𝟙_F) = ∑_{F ∈ 𝓕} Φ(𝟙_F)`. -/
theorem as_sym_sum (f : Finset E → ℝ) {𝓕 : Finset (Finset E)} (h𝓕 : Invariant G 𝓕) :
    ∑ F ∈ 𝓕, avg G f F = ∑ F ∈ 𝓕, f F := by
  have hpos : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [avg, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [sum_act f h𝓕]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- `f_G` est constante sur les orbites. -/
theorem avg_act (f : Finset E → ℝ) (σ : G) (F : Finset E) : avg G f (act σ F) = avg G f F := by
  simp only [avg]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft σ⁻¹)
  intro π
  simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv]
  rw [act_mul]

/-- **`lem:as-sym` (b), cas transitif.**  Si `G` est transitif sur `𝓕`, alors pour `F ∈ 𝓕`,
`Φ_G(𝟙_F)` est la moyenne de `Φ(𝟙_{F'})` sur `F' ∈ 𝓕`. -/
theorem as_sym_transitive (f : Finset E → ℝ) {𝓕 : Finset (Finset E)} (h𝓕 : Invariant G 𝓕)
    (htr : ∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, ∃ π : G, act π F = F') {F : Finset E} (hF : F ∈ 𝓕) :
    avg G f F = (∑ F' ∈ 𝓕, f F') / 𝓕.card := by
  have hconst : ∀ F' ∈ 𝓕, avg G f F' = avg G f F := by
    intro F' hF'
    obtain ⟨π, hπ⟩ := htr F hF F' hF'
    rw [← hπ, avg_act]
  have hsum := as_sym_sum (G := G) f h𝓕
  rw [Finset.sum_congr rfl hconst, sum_const, nsmul_eq_mul] at hsum
  have hc : (𝓕.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨F, hF⟩).ne'
  rw [← hsum]; field_simp

/-- **`lem:as-sym` (c), borne supérieure.**  Si `H` est invariante sous `G` et `Φ ≤ H` sur `ℝ^E_{≥0}`,
alors `Φ_G ≤ H` sur `ℝ^E_{≥0}`. -/
theorem as_sym_upper (Φ : Gate E) (H : (E → ℝ) → ℝ)
    (hH : ∀ (π : G) (w : E → ℝ), H (fun e => w (π • e)) = H w)
    (hΦ : ∀ w : E → ℝ, 0 ≤ w → Φ.eval w ≤ H w) (w : E → ℝ) (hw : 0 ≤ w) :
    (symm G Φ).eval w ≤ H w := by
  have hpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [eval_symm]
  have : ∑ π : G, Φ.eval (fun e => w (π • e)) ≤ ∑ _π : G, H w := by
    apply Finset.sum_le_sum; intro π _
    rw [← hH π w]; exact hΦ _ (fun e => hw _)
  simp only [sum_const, card_univ, nsmul_eq_mul] at this
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
  linarith

/-- **`lem:as-sym` (c), borne inférieure.**  Si `Φ ≥ (1-ε) H` sur `ℝ^E_{≥0}`, de même pour `Φ_G`. -/
theorem as_sym_lower (Φ : Gate E) (H : (E → ℝ) → ℝ) (ε : ℝ)
    (hH : ∀ (π : G) (w : E → ℝ), H (fun e => w (π • e)) = H w)
    (hΦ : ∀ w : E → ℝ, 0 ≤ w → (1 - ε) * H w ≤ Φ.eval w) (w : E → ℝ) (hw : 0 ≤ w) :
    (1 - ε) * H w ≤ (symm G Φ).eval w := by
  have hpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [eval_symm]
  have : ∑ _π : G, (1 - ε) * H w ≤ ∑ π : G, Φ.eval (fun e => w (π • e)) := by
    apply Finset.sum_le_sum; intro π _
    rw [← hH π w]; exact hΦ _ (fun e => hw _)
  simp only [sum_const, card_univ, nsmul_eq_mul] at this
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos]
  linarith

end Avg

/-! ## Le graphe complet `K_V` -/

section Kn

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Arêtes du graphe complet sur `V`. -/
abbrev Edge (V : Type) := {s : Sym2 V // ¬ s.IsDiag}

/-- `E(S)` : arêtes à deux extrémités dans `S`. -/
def ES (S : Finset V) : Finset (Edge V) := univ.filter (fun e => ∀ v ∈ e.1, v ∈ S)

/-- La famille des triangles `E(S)`, `|S| = 3`. -/
def triangles (V : Type) [Fintype V] [DecidableEq V] : Finset (Finset (Edge V)) :=
  (univ.filter (fun S : Finset V => S.card = 3)).image ES

/-- Les arêtes d'un chemin hamiltonien `σ(0), σ(1), …, σ(n-1)`. -/
def pathEdges (σ : Fin (Fintype.card V) ≃ V) : Finset (Edge V) :=
  univ.filter (fun e => ∃ i j : Fin (Fintype.card V), j.val = i.val + 1 ∧ e.1 = s(σ i, σ j))

/-- La famille des chemins hamiltoniens (comme ensembles d'arêtes). -/
noncomputable def hamPaths (V : Type) [Fintype V] [DecidableEq V] : Finset (Finset (Edge V)) :=
  univ.image (pathEdges (V := V))

/-- Les singletons d'arêtes. -/
def singles (V : Type) [Fintype V] [DecidableEq V] : Finset (Finset (Edge V)) :=
  univ.image (fun e : Edge V => ({e} : Finset (Edge V)))

variable {G : Type} [Group G] [Fintype G] [MulAction G V]

/-- Action d'un groupe agissant sur les sommets, sur les arêtes : `π • {a,b} = {π a, π b}`. -/
instance edgeAction : MulAction G (Edge V) where
  smul π e := ⟨Sym2.map (π • ·) e.1, by
    obtain ⟨s, hs⟩ := e
    induction s using Sym2.ind with
    | mk a b => simpa [Sym2.mk_isDiag_iff] using hs⟩
  one_smul e := by
    apply Subtype.ext
    change Sym2.map (fun v => (1 : G) • v) e.1 = e.1
    simp
  mul_smul a b e := by
    apply Subtype.ext
    change Sym2.map (fun v => (a * b) • v) e.1 = Sym2.map (a • ·) (Sym2.map (b • ·) e.1)
    rw [Sym2.map_map]; congr 1; funext v; simp [mul_smul]

theorem smul_edge_val' (π : G) (e : Edge V) : (π • e).1 = Sym2.map (π • ·) e.1 := rfl

theorem act_ES (π : G) (S : Finset V) : act π (ES S) = ES (S.image (π • ·)) := by
  ext e
  simp only [act, ES, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨e', he', rfl⟩ v hv
    rw [smul_edge_val', Sym2.mem_map] at hv
    obtain ⟨a, ha, rfl⟩ := hv
    exact ⟨a, he' a ha, rfl⟩
  · intro h
    refine ⟨π⁻¹ • e, ?_, by simp⟩
    intro v hv
    rw [smul_edge_val', Sym2.mem_map] at hv
    obtain ⟨a, ha, rfl⟩ := hv
    obtain ⟨b, hb, hba⟩ := h a ha
    rw [← hba]; simpa using hb

theorem triangles_invariant : Invariant G (triangles V) := by
  intro π F hF
  simp only [triangles, mem_image, mem_filter, mem_univ, true_and] at hF ⊢
  obtain ⟨S, hS, rfl⟩ := hF
  refine ⟨S.image (π • ·), ?_, (act_ES π S).symm⟩
  rw [card_image_of_injective _ (MulAction.injective π), hS]

theorem singles_invariant : Invariant G (singles V) := by
  intro π F hF
  simp only [singles, mem_image, mem_univ, true_and] at hF ⊢
  obtain ⟨e, rfl⟩ := hF
  exact ⟨π • e, by simp [act]⟩

theorem act_pathEdges (π : G) (σ : Fin (Fintype.card V) ≃ V) :
    act π (pathEdges σ) = pathEdges (σ.trans (MulAction.toPerm π)) := by
  ext e
  simp only [act, pathEdges, mem_image, mem_filter, mem_univ, true_and, Equiv.trans_apply,
    MulAction.toPerm_apply]
  constructor
  · rintro ⟨e', ⟨i, j, hij, he'⟩, rfl⟩
    exact ⟨i, j, hij, by rw [smul_edge_val', he']; simp⟩
  · rintro ⟨i, j, hij, he⟩
    refine ⟨π⁻¹ • e, ⟨i, j, hij, ?_⟩, by simp⟩
    rw [smul_edge_val', he]; simp

theorem hamPaths_invariant : Invariant G (hamPaths V) := by
  intro π F hF
  simp only [hamPaths, mem_image, mem_univ, true_and] at hF ⊢
  obtain ⟨σ, rfl⟩ := hF
  exact ⟨σ.trans (MulAction.toPerm π), (act_pathEdges π σ).symm⟩

theorem univ_invariant : Invariant G ({univ} : Finset (Finset (Edge V))) := by
  intro π F hF
  simp only [mem_singleton] at hF ⊢
  subst hF
  ext e; simp only [act, mem_image, mem_univ, true_and, iff_true]
  exact ⟨π⁻¹ • e, by simp⟩

/-- `E(S)` détermine `S` quand `|S| ≥ 2`. -/
theorem ES_injOn : Set.InjOn (ES (V := V)) {S | 2 ≤ S.card} := by
  have key : ∀ S : Finset V, 2 ≤ S.card → ∀ v, v ∈ S ↔ ∃ e ∈ ES S, v ∈ e.1 := by
    intro S hS v
    constructor
    · intro hv
      obtain ⟨w, hw, hwv⟩ : ∃ w ∈ S, w ≠ v := by
        by_contra h; push Not at h
        have : S ⊆ {v} := fun x hx => by simp [h x hx]
        have := card_le_card this; simp at this; omega
      refine ⟨⟨s(v, w), by simpa [Sym2.mk_isDiag_iff] using hwv.symm⟩, ?_, by simp⟩
      simp only [ES, mem_filter, mem_univ, true_and, Sym2.mem_iff]
      rintro x (rfl | rfl) <;> assumption
    · rintro ⟨e, he, hve⟩
      simp only [ES, mem_filter, mem_univ, true_and] at he
      exact he v hve
  intro S hS T hT h
  ext v
  rw [key S hS, key T hT, h]

end Kn

/-! ## `thm:as-sym` : `V = ℙ¹(𝔽_q)`, `G` = groupe de `lem:as-pgl` -/

section ThmSym

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

noncomputable instance (K : Type) [Field K] [Fintype K] [DecidableEq K] : Fintype (pglGroup K) :=
  Fintype.ofFinite _

/-- Les tests (i), (ii), (iii), et `(iv_ε)` pour tous les chemins hamiltoniens. -/
def TestI {V : Type} [Fintype V] [DecidableEq V] (Φ : Gate (Edge V)) : Prop :=
  ∀ e : Edge V, Φ.eval (ind {e}) ≤ 1
def TestII {V : Type} [Fintype V] [DecidableEq V] (Φ : Gate (Edge V)) : Prop :=
  ∀ S : Finset V, S.card = 3 → Φ.eval (ind (ES S)) ≤ 2
def TestIII {V : Type} [Fintype V] [DecidableEq V] (Φ : Gate (Edge V)) : Prop :=
  Φ.eval (ind univ) ≤ (Fintype.card V : ℝ) - 1
def TestIVeps {V : Type} [Fintype V] [DecidableEq V] (ε : ℝ) (Φ : Gate (Edge V)) : Prop :=
  ∀ T ∈ hamPaths V, (1 - ε) * ((Fintype.card V : ℝ) - 1) ≤ Φ.eval (ind T)

/-- Moyennes uniformes sur les arêtes, les triangles (= sur les parties à 3 éléments, `E(·)` étant
injective) et les chemins hamiltoniens. -/
noncomputable def avgEdge {V : Type} [Fintype V] [DecidableEq V] (Φ : Gate (Edge V)) : ℝ :=
  (∑ e : Edge V, Φ.eval (ind {e})) / Fintype.card (Edge V)
noncomputable def avgTri {V : Type} [Fintype V] [DecidableEq V] (Φ : Gate (Edge V)) : ℝ :=
  (∑ S ∈ univ.filter (fun S : Finset V => S.card = 3), Φ.eval (ind (ES S))) /
    (univ.filter (fun S : Finset V => S.card = 3)).card
noncomputable def avgPath {V : Type} [Fintype V] [DecidableEq V] (Φ : Gate (Edge V)) : ℝ :=
  (∑ T ∈ hamPaths V, Φ.eval (ind T)) / (hamPaths V).card

variable (K)

/-- Le groupe `G` agit sur `ℙ¹` (sous-groupe de permutations). -/
local notation "GP" => (pglGroup K)

theorem sum_triangles (f : Finset (Edge (P1 K)) → ℝ) :
    ∑ F ∈ triangles (P1 K), f F = ∑ S ∈ univ.filter (fun S : Finset (P1 K) => S.card = 3), f (ES S) := by
  rw [triangles, sum_image]
  intro S hS T hT h
  simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS hT
  exact ES_injOn (by simp [hS]) (by simp [hT]) h

theorem card_triangles :
    (triangles (P1 K)).card = (univ.filter (fun S : Finset (P1 K) => S.card = 3)).card := by
  rw [triangles, card_image_of_injOn]
  intro S hS T hT h
  simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS hT
  exact ES_injOn (by simp [hS]) (by simp [hT]) h

theorem singles_transitive :
    ∀ F ∈ singles (P1 K), ∀ F' ∈ singles (P1 K), ∃ π : GP, act π F = F' := by
  intro F hF F' hF'
  simp only [singles, mem_image, mem_univ, true_and] at hF hF'
  obtain ⟨⟨e, he⟩, rfl⟩ := hF
  obtain ⟨⟨e', he'⟩, rfl⟩ := hF'
  induction e using Sym2.ind with
  | mk a b =>
  induction e' using Sym2.ind with
  | mk c d =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using he
    have hcd : c ≠ d := by simpa [Sym2.mk_isDiag_iff] using he'
    obtain ⟨π, hπ, h⟩ := pgl_edge_transitive a b c d hab hcd
    refine ⟨⟨π, hπ⟩, ?_⟩
    simp only [act, image_singleton, singleton_inj]
    apply Subtype.ext
    rw [smul_edge_val']
    convert h

theorem triangles_transitive :
    ∀ F ∈ triangles (P1 K), ∀ F' ∈ triangles (P1 K), ∃ π : GP, act π F = F' := by
  intro F hF F' hF'
  simp only [triangles, mem_image, mem_filter, mem_univ, true_and] at hF hF'
  obtain ⟨S, hS, rfl⟩ := hF
  obtain ⟨S', hS', rfl⟩ := hF'
  obtain ⟨π, hπ, h⟩ := pgl_triangle_transitive S S' hS hS'
  refine ⟨⟨π, hπ⟩, ?_⟩
  rw [act_ES]; congr 1

/-- **`thm:as-sym`, relations affichées et taille.**  Pour `Φ` sur `K_n`, `n = q+1`, et `Φ_G` sa
moyenne sur le groupe de `lem:as-pgl` :
`Φ_G` a `|G|(s+1) - 1 ≤ n(n-1)(n-2)(s+1) - 1` portes `+`, `Φ_G(𝟙_e) = 𝔼_e Φ(𝟙_e)`,
`Φ_G(𝟙_C) = 𝔼_C Φ(𝟙_C)`, `Φ_G(𝟙_E) = Φ(𝟙_E)`, `min_T Φ_G(𝟙_T) ≥ min_T Φ(𝟙_T)`,
`𝔼_T Φ_G(𝟙_T) = 𝔼_T Φ(𝟙_T)`. -/
theorem thm_as_sym_relations (Φ : Gate (Edge (P1 K))) :
    ((symm GP Φ).adds + 1 ≤
        Fintype.card (P1 K) * (Fintype.card (P1 K) - 1) * (Fintype.card (P1 K) - 2) * (Φ.adds + 1)) ∧
    (∀ e : Edge (P1 K), (symm GP Φ).eval (ind {e}) = avgEdge Φ) ∧
    (∀ S : Finset (P1 K), S.card = 3 → (symm GP Φ).eval (ind (ES S)) = avgTri Φ) ∧
    ((symm GP Φ).eval (ind univ) = Φ.eval (ind univ)) ∧
    (∀ m : ℝ, (∀ T ∈ hamPaths (P1 K), m ≤ Φ.eval (ind T)) →
        ∀ T ∈ hamPaths (P1 K), m ≤ (symm GP Φ).eval (ind T)) ∧
    (avgPath (symm GP Φ) = avgPath Φ) := by
  set f : Finset (Edge (P1 K)) → ℝ := fun F => Φ.eval (ind F)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [adds_symm]
    apply Nat.mul_le_mul_right
    have := card_pglGroup_le (K := K)
    simp only [Nat.card_eq_fintype_card] at this
    exact this
  · intro e
    rw [eval_symm_ind, as_sym_transitive f singles_invariant (singles_transitive K)
      (by simp [singles])]
    simp only [avgEdge, singles, f]
    rw [sum_image (fun a _ b _ h => by simpa using h), card_image_of_injective _
      (fun a b h => by simpa using h), card_univ]
  · intro S hS
    rw [eval_symm_ind, as_sym_transitive f triangles_invariant (triangles_transitive K)
      (by simp only [triangles, mem_image, mem_filter, mem_univ, true_and]; exact ⟨S, hS, rfl⟩)]
    simp only [avgTri]
    rw [sum_triangles K f, card_triangles K]
  · rw [eval_symm_ind, as_sym_transitive f univ_invariant
      (by intro F hF F' hF'; simp only [mem_singleton] at hF hF'; subst hF hF'; exact ⟨1, act_one _⟩)
      (mem_singleton_self _)]
    simp [f]
  · intro m hm T hT
    rw [eval_symm_ind]
    exact as_sym_min f hamPaths_invariant m hm hT
  · simp only [avgPath]
    congr 1
    simp only [eval_symm_ind]
    exact as_sym_sum f hamPaths_invariant

/-- `thm:three`(b) de la partie A1, prise comme **hypothèse** : tout circuit sur `K_V` satisfaisant
(i), (ii), (iv) a au moins `S` portes `+`. -/
def ThreeB (V : Type) [Fintype V] [DecidableEq V] (S : ℝ) : Prop :=
  ∀ Ψ : Gate (Edge V), TestI Ψ → TestII Ψ → TestIVeps 0 Ψ → S ≤ Ψ.adds

/-- **`thm:as-sym` (a).**  Si `Φ` satisfait `𝔼_e Φ(𝟙_e) ≤ 1`, `𝔼_C Φ(𝟙_C) ≤ 2` et (iv), alors
`size_+(Φ) ≥ (S+1)/(n(n-1)(n-2)) - 1`, où `S` est la borne de `thm:three`(b) (hypothèse `ThreeB`). -/
theorem thm_as_sym_a (S : ℝ) (hthree : ThreeB (P1 K) S) (Φ : Gate (Edge (P1 K)))
    (hI : avgEdge Φ ≤ 1) (hII : avgTri Φ ≤ 2) (hIV : TestIVeps 0 Φ) :
    (S + 1) / ((Fintype.card (P1 K) : ℝ) * (Fintype.card (P1 K) - 1) * (Fintype.card (P1 K) - 2)) - 1
      ≤ Φ.adds := by
  obtain ⟨hsize, he, hC, -, hmin, -⟩ := thm_as_sym_relations K Φ
  have hn : Fintype.card (P1 K) = Fintype.card K + 1 := by
    rw [← Nat.card_eq_fintype_card, card_P1]
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hS : S ≤ (symm GP Φ).adds := by
    apply hthree
    · intro e; rw [he]; exact hI
    · intro T hT; rw [hC T hT]; exact hII
    · intro T hT; exact hmin _ (fun T' hT' => hIV T' hT') T hT
  set n := Fintype.card (P1 K)
  have hn3 : (3 : ℝ) ≤ n := by rw [hn]; exact_mod_cast (by omega : 3 ≤ Fintype.card K + 1)
  have hN : (0 : ℝ) < (n : ℝ) * (n - 1) * (n - 2) := by
    have : (0 : ℝ) < n - 2 := by linarith
    exact mul_pos (mul_pos (by linarith) (by linarith)) this
  have hsizeR : ((symm GP Φ).adds : ℝ) + 1 ≤ (n : ℝ) * (n - 1) * (n - 2) * (Φ.adds + 1) := by
    have := hsize
    have h1 : (n - 1 : ℕ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h2 : (n - 2 : ℕ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have := (Nat.cast_le (α := ℝ)).2 this
    push_cast at this
    rw [h1, h2] at this
    linarith
  rw [div_sub_one hN.ne', div_le_iff₀ hN]
  nlinarith

/-- **`thm:as-sym` (b).**  Si `Φ` satisfait les tests moyennés `𝔼_e Φ(𝟙_e) ≤ 1`, `𝔼_C Φ(𝟙_C) ≤ 2`, et
(iii) et `(iv_ε)` pour tous les chemins, alors `Φ_G` satisfait (i), (ii), (iii), `(iv_ε)` ; donc si tout
circuit satisfaisant (i)–(iii) et `(iv_ε)` a au moins `L` portes `+`, `Φ` en a au moins
`(L+1)/(n(n-1)(n-2)) - 1`. -/
theorem thm_as_sym_b (ε : ℝ) (Φ : Gate (Edge (P1 K)))
    (hI : avgEdge Φ ≤ 1) (hII : avgTri Φ ≤ 2) (hIII : TestIII Φ) (hIV : TestIVeps ε Φ) :
    (TestI (symm GP Φ) ∧ TestII (symm GP Φ) ∧ TestIII (symm GP Φ) ∧ TestIVeps ε (symm GP Φ)) ∧
    ∀ L : ℝ, (∀ Ψ : Gate (Edge (P1 K)), TestI Ψ → TestII Ψ → TestIII Ψ → TestIVeps ε Ψ → L ≤ Ψ.adds) →
      (L + 1) / ((Fintype.card (P1 K) : ℝ) * (Fintype.card (P1 K) - 1) * (Fintype.card (P1 K) - 2)) - 1
        ≤ Φ.adds := by
  obtain ⟨hsize, he, hC, hE, hmin, -⟩ := thm_as_sym_relations K Φ
  have hT : TestI (symm GP Φ) ∧ TestII (symm GP Φ) ∧ TestIII (symm GP Φ) ∧
      TestIVeps ε (symm GP Φ) := by
    refine ⟨fun e => by rw [he]; exact hI, fun T hT => by rw [hC T hT]; exact hII,
      by unfold TestIII; rw [hE]; exact hIII, fun T hT => hmin _ (fun T' hT' => hIV T' hT') T hT⟩
  refine ⟨hT, fun L hL => ?_⟩
  have hS : L ≤ (symm GP Φ).adds := hL _ hT.1 hT.2.1 hT.2.2.1 hT.2.2.2
  have hn : Fintype.card (P1 K) = Fintype.card K + 1 := by
    rw [← Nat.card_eq_fintype_card, card_P1]
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  set n := Fintype.card (P1 K)
  have hn3 : (3 : ℝ) ≤ n := by rw [hn]; exact_mod_cast (by omega : 3 ≤ Fintype.card K + 1)
  have hN : (0 : ℝ) < (n : ℝ) * (n - 1) * (n - 2) := by
    have : (0 : ℝ) < n - 2 := by linarith
    exact mul_pos (mul_pos (by linarith) (by linarith)) this
  have hsizeR : ((symm GP Φ).adds : ℝ) + 1 ≤ (n : ℝ) * (n - 1) * (n - 2) * (Φ.adds + 1) := by
    have h1 : (n - 1 : ℕ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h2 : (n - 2 : ℕ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have := (Nat.cast_le (α := ℝ)).2 hsize
    push_cast at this
    rw [h1, h2] at this
    linarith
  rw [div_sub_one hN.ne', div_le_iff₀ hN]
  nlinarith

end ThmSym

end TropicalApproximation

#print axioms TropicalApproximation.as_sym_min
#print axioms TropicalApproximation.as_sym_sum
#print axioms TropicalApproximation.as_sym_transitive
#print axioms TropicalApproximation.as_sym_upper
#print axioms TropicalApproximation.as_sym_lower
#print axioms TropicalApproximation.thm_as_sym_relations
#print axioms TropicalApproximation.thm_as_sym_a
#print axioms TropicalApproximation.thm_as_sym_b
