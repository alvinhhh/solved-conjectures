import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

namespace ActionTable
open Classical
variable {I X : Type}

/-- Entry (i,a,j,b) permits simultaneous values a at i and b at j. -/
abbrev Table (I X : Type) := I → X → I → X → Prop

noncomputable def vote (a b c : X) : X := if b = c then b else a

def Closed (r : X → X → Prop) : Prop :=
  ∀ ⦃a b c d e f⦄, r a b → r c d → r e f → r (vote a c e) (vote b d f)

def Regular (R : Table I X) : Prop :=
  (∀ i a j b, R i a j b → R j b i a) ∧ (∀ i a b, R i a i b → a = b) ∧
    ∀ i j, Closed (fun a b => R i a j b)

def Fits (R : Table I X) (v : I → X) : Prop := ∀ i j, R i (v i) j (v j)

def sweep (R : Table I X) : Table I X := fun i a j b =>
  R i a j b ∧ ∀ k, ∃ c, R i a k c ∧ R k c j b

def stage (R : Table I X) : ℕ → Table I X
  | 0 => R
  | n+1 => sweep (stage R n)

private theorem sweep_ok {R : Table I X} (h : Regular R) : Regular (sweep R) := by
  refine ⟨?_, fun i a b e => h.2.1 i a b e.1, ?_⟩
  · intro i a j b e
    refine ⟨h.1 i a j b e.1, fun k => ?_⟩
    obtain ⟨c,u,v⟩ := e.2 k
    exact ⟨c, h.1 _ _ _ _ v, h.1 _ _ _ _ u⟩
  · intro i j a b c d e f x y z
    refine ⟨h.2.2 i j x.1 y.1 z.1, fun k => ?_⟩
    obtain ⟨p,u,v⟩ := x.2 k
    obtain ⟨q,w,t⟩ := y.2 k
    obtain ⟨r,m,n⟩ := z.2 k
    exact ⟨vote p q r,h.2.2 i k u w m,h.2.2 k j v t n⟩

private theorem descending (R : Table I X) {n m : ℕ} (h : n ≤ m) :
    ∀ i a j b, stage R m i a j b → stage R n i a j b := by
  induction h with
  | refl => exact fun _ _ _ _ e => e
  | step _ ih => exact fun _ _ _ _ e => ih _ _ _ _ e.1

private theorem hit {R : Table I X} {n m : ℕ} (h : n < m) (e : stage R n = stage R m) :
    sweep (stage R n) = stage R n := by
  funext i a j b
  apply propext
  refine ⟨fun x => x.1, fun x => ?_⟩
  rw [e] at x
  exact descending R (n := n+1) h i a j b x

theorem stabilizes [Finite I] [Finite X] (R : Table I X) :
    ∃ n, sweep (stage R n) = stage R n := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite X
  obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite (stage R)
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨i, hit h e⟩
  · exact ⟨j, hit h e.symm⟩

/-- Iterate the three-coordinate test to stability. -/
noncomputable def normalize [Finite I] [Finite X] (R : Table I X) : Table I X :=
  stage R (stabilizes R).choose

theorem regular_normalize [Finite I] [Finite X] {R : Table I X} (h : Regular R) :
    Regular (normalize R) := by
  suffices ∀ n, Regular (stage R n) from this _
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact sweep_ok ih

theorem stable [Finite I] [Finite X] (R : Table I X) :
    sweep (normalize R) = normalize R := (stabilizes R).choose_spec

theorem fits_normalize [Finite I] [Finite X] {R : Table I X} {v : I → X} :
    Fits (normalize R) v ↔ Fits R v := by
  constructor
  · exact fun h i j => descending R (Nat.zero_le (stabilizes R).choose) i _ j _ (h i j)
  · intro h
    suffices ∀ n, Fits (stage R n) v from this _
    intro n
    induction n with
    | zero => exact h
    | succ n ih => exact fun i j => ⟨ih i j, fun k => ⟨v k,ih i k,ih k j⟩⟩

end ActionTable

#print axioms ActionTable.stabilizes
#print axioms ActionTable.regular_normalize
#print axioms ActionTable.stable
#print axioms ActionTable.fits_normalize
