import ThreeColourProofs.RelBoundLaw
import ThreeColourProofs.PHCover

/-!
The least simultaneous bound on all answers is the price of the library at a point. If this
price is positive, a law that fails at the predecessor of the price is a cover by itself. The
empty list is allowed.
-/
namespace GCut.Syntax
open DescentPH Rise
noncomputable section
open scoped Classical

variable {d m t l x y : ℕ} {P Q : Rule} {L : List Rule}

def TotalLaws (L : List Rule) : Prop := ∀ Q ∈ L, ∀ i, ∃ y, Q i y

def joint (L : List Rule) : Rule := fun x y => ∀ R ∈ L, ∃ z ≤ y, R x z

theorem joint_mono (h : joint L x m) (hm : m ≤ y) : joint L x y := by
  intro R hR
  obtain ⟨z,hz,hr⟩ := h _ hR
  exact ⟨z,hz.trans hm,hr⟩

theorem TotalLaws.joint_total (h : TotalLaws L) (x : ℕ) : ∃ y, joint L x y := by
  induction L with
  | nil => exact ⟨0,fun _ hR => False.elim (List.not_mem_nil hR)⟩
  | cons Q L ih =>
    obtain ⟨y,hy⟩ := h Q (.head _) x
    obtain ⟨b,hb⟩ := ih (fun R hR => h R (.tail _ hR))
    refine ⟨max y b,?_⟩
    intro R hR
    rcases List.mem_cons.mp hR with rfl|hr
    · exact ⟨y,le_max_left ..,hy⟩
    exact joint_mono hb (le_max_right ..) R hr

def librarySeed (h : TotalLaws L) := replySeed h.joint_total

theorem TotalLaws.answers (h : TotalLaws L) : Answers (librarySeed h) L := by
  intro R hR i
  obtain ⟨y,hy,hj⟩ := reply_answer h.joint_total (le_rfl : i ≤ i)
  obtain ⟨z,hz,hr⟩ := hj _ hR
  exact ⟨z,hz.trans hy,hr⟩

theorem joint_cover (h : TotalLaws L) (x : ℕ) :
    joint L x 0 ∨ ∃ R ∈ L, ∀ y, R x y → joint L x y := by
  have ht := h.joint_total x
  have hn := Nat.find_spec ht
  cases he : Nat.find ht with
  | zero => exact .inl (he ▸ hn)
  | succ b =>
    have hb : ¬ joint L x b := Nat.find_min ht (by omega)
    unfold joint at hb
    push Not at hb
    obtain ⟨R,hR,hr⟩ := hb
    refine .inr ⟨R,hR,?_⟩
    intro y hy
    exact joint_mono hn (by have := not_le.mp (fun h => hr y h hy); omega)

theorem Z.joint (d : ℕ) (h : TotalLaws L) :
    Z d 0 (3*L.length+3) (relative (joint L) L) := by
  apply Z.cover
  intro x
  exact .inr (joint_cover h x)

theorem Z.library_bound (p : Z d t l (relative P L)) (hd : 2 ≤ d) (h : TotalLaws L) (x : ℕ) :
    ∃ y ≤ (librarySeed h).endPoint d (l+1) (shift l t+x), P x y :=
  p.seed_bound hd h.answers (by unfold shift; omega)
    (by unfold shift; omega) (by unfold shift; omega) x

theorem library_suffices (hd : 2 ≤ d) (h : TotalLaws L)
    (hb : PrimBound (librarySeed h) d P) : ∃ l t, Z d t l (relative P L) :=
  reply_library hd h.joint_total (Pr.ofZ (Z.joint d h)) hb

theorem library_iff (hd : 2 ≤ d) (h : TotalLaws L) :
    (∃ l t, Z d t l (relative P L)) ↔ PrimBound (librarySeed h) d P := by
  constructor
  · rintro ⟨_,_,p⟩
    exact (p.seed_shift hd h.answers).primitive
  exact library_suffices hd h

theorem library_shift_iff (hd : 2 ≤ d) (h : TotalLaws L) :
    (∃ l t, Z d t l (relative P L)) ↔ ShiftBound (librarySeed h) d P := by
  constructor
  · rintro ⟨_,_,p⟩
    exact p.seed_shift hd h.answers
  exact fun hb => library_suffices hd h hb.primitive

theorem library_one (hd : 2 ≤ d) (h : TotalLaws L) :
    (∃ l t, Z d t l (relative P L)) ↔ (∃ l t, Z d t l (relative P [joint L])) :=
  (library_iff hd h).trans (reply_iff hd h.joint_total).symm

end
#print axioms Z.joint
#print axioms Z.library_bound
#print axioms library_iff
#print axioms library_shift_iff
#print axioms library_one
end GCut.Syntax
