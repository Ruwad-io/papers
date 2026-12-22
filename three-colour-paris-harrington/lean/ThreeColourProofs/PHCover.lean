import ThreeColourProofs.PHMissing

/-! A finite oracle cover gives a derivation by asking each oracle once.
Two additional candidate terms handle the identity and the finite exceptions. -/
namespace GCut.Syntax
namespace Cover
variable {n d b : ℕ} {u : Fin n} {P Q : Rule} {L : List Rule} {Γ : Seqn n}

def request (P : Rule) (u : Fin n) : Formula n :=
  .ex (.atom (fun ρ => P (ρ u.succ) (ρ 0)))

def counter (n : ℕ) (Q : Rule) : Formula n :=
  .ex (.all (.atom (fun ρ => ¬ Q (ρ 1) (ρ 0))))

def ok (Γ : Seqn n) (ρ : Env n) := ∃ S, Formula.atom S ∈ Γ ∧ S ρ

theorem ok.more {ρ : Env n} (h : ok Γ ρ) (A : Formula n) : ok (A :: Γ) ρ := by
  obtain ⟨S,hs,hS⟩ := h
  exact ⟨S,.tail _ hs,hS⟩

theorem ok.lift {ρ : Env (n+1)} (h : ok Γ (tail ρ)) : ok (Γ.map Formula.weaken) ρ := by
  obtain ⟨S,hs,hS⟩ := h
  exact ⟨S ∘ tail,List.mem_map.mpr ⟨.atom S,hs,rfl⟩,hS⟩

theorem terminal (hp : request P u ∈ Γ)
    (h : ∀ ρ, ok Γ ρ ∨ P (ρ u) (ρ u) ∨ P (ρ u) b) : Z d b 2 Γ := by
  let R : Env (n+1) → Prop := fun ρ => P (ρ u.succ) (ρ 0)
  let A := (Formula.atom R).inst (.var u)
  let B := (Formula.atom R).inst (.numeral n b)
  apply Z.ex (A := .atom R) (u := .var u) (b := 1) (Δ := A :: Γ) hp
    (Nat.zero_le _) (by decide) (List.Subset.refl _)
  apply Z.ex (A := .atom R) (u := .numeral n b) (b := 0) (Δ := B :: A :: Γ)
    (.tail _ hp) (by simp) (by decide) (List.Subset.refl _)
  apply Z.ax
  intro ρ
  rcases h ρ with h₀|h₁|h₂
  · exact (h₀.more _).more _
  · exact ⟨fun σ => P (σ u) (σ u),.tail _ (.head _),h₁⟩
  · exact ⟨fun σ => P (σ u) ((Term.numeral n b).eval σ),.head _,by simpa using h₂⟩

theorem by_list (hp : request P u ∈ Γ) (hl : ∀ Q ∈ L, counter n Q ∈ Γ)
    (h : ∀ ρ, ok Γ ρ ∨ P (ρ u) (ρ u) ∨ P (ρ u) b ∨
      ∃ Q ∈ L, ∀ y, Q (ρ u) y → P (ρ u) y) :
    Z d b (3*L.length+2) Γ := by
  induction L generalizing n with
  | nil =>
    apply terminal hp
    intro ρ
    simpa using h ρ
  | cons Q L ih =>
    let R : Env (n+1) → Prop := fun ρ => ¬ Q (ρ u.succ) (ρ 0)
    let A : Formula (n+1) := .all (.atom (fun ρ => ¬ Q (ρ 1) (ρ 0)))
    let T : Env (n+1) → Prop := fun ρ => P (ρ u.succ) (ρ 0)
    have N : counter n Q ∈ Γ := hl Q (List.mem_cons_self ..)
    apply Z.ex (A := A) (u := .var u) (b := 3*L.length+4)
      (Δ := .all (.atom R) :: Γ) N (Nat.zero_le _) (by simp; omega) (List.Subset.refl _)
    apply Z.all (A := .atom R) (b := 3*L.length+3)
      (Δ := .atom R :: Γ.map Formula.weaken) (.head _) (by omega)
    · apply List.cons_subset_cons
      simp only [List.map_cons]
      exact List.subset_cons_of_subset _ (List.Subset.refl _)
    have hP : request P u.succ ∈ Γ.map Formula.weaken :=
      List.mem_map.mpr ⟨_,hp,rfl⟩
    apply Z.ex (A := .atom (fun ρ => P (ρ u.succ.succ) (ρ 0))) (u := .var 0)
      (b := 3*L.length+2) (Δ := .atom T :: .atom R :: Γ.map Formula.weaken)
      (.tail _ hP) (Nat.zero_le _) (by omega) (List.Subset.refl _)
    apply ih (u := u.succ) (.tail _ (.tail _ hP))
    · intro B hb
      exact .tail _ (.tail _ (List.mem_map.mpr ⟨_,hl _ (.tail _ hb),rfl⟩))
    intro ρ
    rcases h (tail ρ) with h₀|h₁|h₂|⟨B,hB,h₃⟩
    · exact .inl ((h₀.lift.more _).more _)
    · exact .inr (.inl h₁)
    · exact .inr (.inr (.inl h₂))
    rcases List.mem_cons.mp hB with eq|hb
    · subst B
      by_cases hr : Q (ρ u.succ) (ρ 0)
      · exact .inl ⟨T,.head _,h₃ _ hr⟩
      · exact .inl ⟨R,.tail _ (.head _),hr⟩
    · exact .inr (.inr (.inr ⟨B,hb,h₃⟩))

end Cover
open Cover

theorem Z.cover {P : Rule} {L : List Rule} {b : ℕ} (d : ℕ)
    (h : ∀ x, P x x ∨ P x b ∨ ∃ Q ∈ L, ∀ y, Q x y → P x y) :
    Z d b (3*L.length+3) (relative P L) := by
  apply Z.all (A := request P 0) (b := 3*L.length+2)
    (Δ := request P 0 :: L.map (counter 1)) (.head _) (by omega)
  · apply List.cons_subset_cons
    intro B hB
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hB
    exact .tail _ (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,hQ,rfl⟩,rfl⟩)
  apply by_list (u := 0) (P := P) (.head _)
  · exact fun _ hQ => .tail _ (List.mem_map.mpr ⟨_,hQ,rfl⟩)
  · exact fun ρ => .inr (h (ρ 0))

end GCut.Syntax
#print axioms GCut.Syntax.Z.cover
