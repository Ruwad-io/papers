import ThreeColourProofs.UniformRiseMeet

/-!
Common bounds for the codes of ordinals and the changes of parameters of the jump. The size k of
the base varies with the profile.
-/
namespace GCut.Syntax.Rise.Uniform
open DescentPH
noncomputable section

open Profile
variable {d n h k s : ℕ}

theorem append_le (a : family (h+1) k) (e : family h k) (i : ℕ) :
    norm (appendTerm a e i) ≤ norm a + (norm e + i + 1) := by
  let c := appendTerm (nilCNF (h+1) k) e i
  have heq : appendTerm a e i = natural a c := by
    apply coeff_inj
    simp [c]
  rw [heq]
  apply (natural_norm _ _).trans
  apply Nat.add_le_add_left
  apply app_norm_le
  · simp
  · simp
  · omega
  · omega

theorem pair_le {a b c e : ℕ} (h : a ≤ b) (h' : c ≤ e) :
    Nat.pair a c ≤ Nat.pair b e := by
  have hm : Monotone (fun i => Nat.pair i c) :=
    (show StrictMono (fun i => Nat.pair i c) from fun _ _ h => Nat.pair_lt_pair_left _ h).monotone
  have hn : Monotone (Nat.pair b) :=
    (show StrictMono (Nat.pair b) from fun _ _ h => Nat.pair_lt_pair_right _ h).monotone
  exact (hm h).trans (hn h')

theorem cap_base (h j : ℕ) : Monotone (fun k => cap h k j) := by
  induction h with
  | zero => intro a b hab; simp [cap]; omega
  | succ h ih =>
    intro a b hab
    change cap (h+1) a j ≤ cap (h+1) b j
    rw [cap,cap]
    exact Nat.pow_le_pow_right (by omega) (ih hab)

theorem cap_prim (h : ℕ) {f : ℕ → ℕ} (hf : Primrec f) :
    Primrec (fun x => cap h (x+1) (f x)) := by
  induction h with
  | zero =>
    simp only [cap,max_eq_left (Nat.le_add_left 1 _)]
    exact Primrec.nat_add.comp Primrec.id (Primrec.const 1)
  | succ h ih =>
    exact (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp
      (Primrec.nat_add.comp hf (Primrec.const 1)) ih

def putMax (h : ℕ) (f : ℕ → ℕ) (x : ℕ) := Nat.pair (f x) (cap h (x+1) (f x))

theorem putMax_prim (h : ℕ) {f : ℕ → ℕ} (hf : Primrec f) : Primrec (putMax h f) :=
  Primrec₂.natPair.comp hf (cap_prim h hf)

theorem put_le {x : ℕ} {a : family h (k+1)} {f : ℕ → ℕ} (hk : k ≤ x)
    (ha : norm a ≤ f x) : put a ≤ putMax h f x := by
  apply pair_le ha
  have hu := (book h (k+1) (norm a) ⟨a,le_rfl⟩).isLt
  exact hu.le.trans ((cap_mono _ _ ha).trans (cap_base _ _ (Nat.succ_le_succ hk)))

abbrev Line (h s : ℕ) := ∀ k : ℕ, Seed → Profile h (k+1) s

def Jump (P : Line (h+1) s) : Line h (s+1) := fun k g => (P k g).jump

def Controlled (P : Line h s) :=
  ∀ f : ℕ → ℕ, Primrec f → ∃ p : ℕ → ℕ, Primrec p ∧
    ∀ k (g : Seed) (a : family h (k+1)) i x, k ≤ x → i ≤ x → norm a ≤ f x →
      (P k g).adjust a i ≤ p x

theorem control_jump {P : Line (h+1) s} (H : Controlled P) : Controlled (Jump P) := by
  intro f hf
  let u := fun x => x + (f x + 1 + 1)
  have hu : Primrec u := Primrec.nat_add.comp Primrec.id
    (Primrec.nat_add.comp (Primrec.nat_add.comp hf (Primrec.const 1)) (Primrec.const 1))
  obtain ⟨p,hp,hp'⟩ := H u hu
  refine ⟨_,Primrec₂.natPair.comp (putMax_prim (h+1) Primrec.id) hp,?_⟩
  intro k g a i x hk hi ha
  let b := selectPrefix a (Nat.unpair i).1
  have hb : norm b ≤ x := (select_norm _ _).trans ((Nat.unpair_left_le _).trans hi)
  apply pair_le (put_le (f := id) hk hb)
  apply hp' _ _ _ _ _ hk ((Nat.unpair_right_le _).trans hi)
  exact (append_le b a 1).trans (by unfold u; omega)

def entry (x : ℕ) := (x+1)*(2*x+2)

def spare (x : ℕ) := entry x + 4*x+8

theorem spare_prim : Primrec spare := by
  have f : Primrec (fun x : ℕ => x+1) := Primrec.nat_add.comp Primrec.id (Primrec.const 1)
  have h (c : ℕ) : Primrec (fun x : ℕ => c*x) := Primrec.nat_mul.comp (Primrec.const c) Primrec.id
  have p : Primrec entry := Primrec.nat_mul.comp f (Primrec.nat_add.comp (h 2) (Primrec.const 2))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp p (h 4)) (Primrec.const 8)

def Fits (A : Env n → family h (k+1)) (f : ℕ → ℕ) :=
  ∀ ρ x, Room k ρ x → norm (A ρ) ≤ f x

def Modest (q : Amount n) := ∀ ρ x, (∀ i, ρ i ≤ x) → q ρ ≤ x

end
#print axioms put_le
#print axioms control_jump
#print axioms spare_prim
end GCut.Syntax.Rise.Uniform
