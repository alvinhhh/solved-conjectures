import Init

namespace WordChains

universe u v

variable {X : Type u} {Z : Type v} [Add X]

/-- Apply the increments from left to right, starting at the given boundary. -/
def boundary (B : Z → X) : X → List Z → X
  | x, [] => x
  | x, z :: zs => boundary B (x + B z) zs

/-- Test each increment against the boundary immediately before it. -/
def accepted (R : X → Z) (B : Z → X) (A : Z → Z) : X → List Z → Prop
  | _, [] => True
  | x, z :: zs => R x = A z ∧ accepted R B A (x + B z) zs

/-- The seed is the right hand side of the first equation. Each later
    equation has the form A zᵢ = T zᵢ₋₁. -/
def chain (A T : Z → Z) : Z → List Z → Prop
  | _, [] => True
  | s, z :: zs => A z = s ∧ chain A T (T z) zs

/-- Use the preceding increment only when the list is empty. -/
def lastOr : Z → List Z → Z
  | prev, [] => prev
  | _, z :: zs => lastOr z zs

variable {R : X → Z} {B : Z → X} {A T : Z → Z}

theorem boundary_append (B : Z → X) (xs ys : List Z) (x : X) :
    boundary B x (xs ++ ys) = boundary B (boundary B x xs) ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons z zs ih => exact ih (x + B z)

theorem accepted_append (R : X → Z) (B : Z → X) (A : Z → Z)
    (xs ys : List Z) (x : X) :
    accepted R B A x (xs ++ ys) ↔
      accepted R B A x xs ∧ accepted R B A (boundary B x xs) ys := by
  induction xs generalizing x with
  | nil => exact ⟨fun h => ⟨True.intro, h⟩, fun h => h.2⟩
  | cons z zs ih =>
    constructor
    · intro h
      have tail := (ih (x + B z)).mp h.2
      exact ⟨⟨h.1, tail.1⟩, tail.2⟩
    · intro h
      exact ⟨h.1.1, (ih (x + B z)).mpr ⟨h.1.2, h.2⟩⟩

/-- One can check the outgoing row instead of the incoming row. -/
theorem accepted_cons_iff
    (compat : ∀ x z, R (x + B z) = T z ↔ R x = A z)
    (x : X) (z : Z) (zs : List Z) :
    accepted R B A x (z :: zs) ↔
      R (x + B z) = T z ∧ accepted R B A (x + B z) zs :=
  ⟨fun h => ⟨(compat x z).mpr h.1, h.2⟩,
   fun h => ⟨(compat x z).mp h.1, h.2⟩⟩

theorem accepted_iff_chain
    (compat : ∀ x z, R (x + B z) = T z ↔ R x = A z)
    (x : X) (zs : List Z) :
    accepted R B A x zs ↔ chain A T (R x) zs := by
  induction zs generalizing x with
  | nil => exact Iff.rfl
  | cons z zs ih =>
    constructor
    · intro h
      have step := (accepted_cons_iff compat x z zs).mp h
      have tail := (ih (x + B z)).mp step.2
      rw [step.1] at tail
      exact ⟨h.1.symm, tail⟩
    · intro h
      have out := (compat x z).mpr h.1.symm
      apply (accepted_cons_iff compat x z zs).mpr
      refine ⟨out, (ih (x + B z)).mpr ?_⟩
      rw [out]
      exact h.2

/-- The right hand side for the next copy is the row of the final boundary. -/
theorem endpoint
    (compat : ∀ x z, R (x + B z) = T z ↔ R x = A z)
    (zs : List Z) : ∀ (x : X) (prev : Z), R x = T prev →
      accepted R B A x zs → R (boundary B x zs) = T (lastOr prev zs) := by
  induction zs with
  | nil => exact fun _ _ hx _ => hx
  | cons z zs ih =>
    intro x _ _ h
    exact ih (x + B z) z ((compat x z).mpr h.1) h.2

variable [Zero X] [Zero Z]

theorem zero_iff_chain
    (hR : R 0 = 0) (compat : ∀ x z, R (x + B z) = T z ↔ R x = A z)
    (zs : List Z) :
    accepted R B A 0 zs ↔ chain A T 0 zs := by
  have h := accepted_iff_chain compat 0 zs
  rw [hR] at h
  exact h

theorem trailing_zero
    (hR : R 0 = 0) (hT : T 0 = 0)
    (compat : ∀ x z, R (x + B z) = T z ↔ R x = A z)
    (zs : List Z) (ha : accepted R B A 0 zs) (hb : boundary B 0 zs = 0) :
    T (lastOr 0 zs) = 0 :=
  (endpoint compat zs 0 0 (hR.trans hT.symm) ha).symm.trans
    ((congrArg R hb).trans hR)

/-- Closing the bottom supplies the last coefficient equation, including
    for the empty list. The bottom condition itself remains necessary. -/
theorem closed_iff
    (hR : R 0 = 0) (hT : T 0 = 0)
    (compat : ∀ x z, R (x + B z) = T z ↔ R x = A z)
    (zs : List Z) :
    (accepted R B A 0 zs ∧ boundary B 0 zs = 0) ↔
      chain A T 0 zs ∧ boundary B 0 zs = 0 ∧ T (lastOr 0 zs) = 0 :=
  ⟨fun h => ⟨(zero_iff_chain hR compat zs).mp h.1, h.2,
              trailing_zero hR hT compat zs h.1 h.2⟩,
   fun h => ⟨(zero_iff_chain hR compat zs).mpr h.1, h.2.1⟩⟩

/-- The same length and bottom constraint on either side allow counting
    free bottoms (P always true) and closed bottoms (P y means y = 0). -/
abbrev Paths (R : X → Z) (B : Z → X) (A : Z → Z) (k : Nat) (P : X → Prop) :=
  {zs : List Z // zs.length = k ∧ accepted R B A 0 zs ∧ P (boundary B 0 zs)}

abbrev Chains (B : Z → X) (A T : Z → Z) (k : Nat) (P : X → Prop) :=
  {zs : List Z // zs.length = k ∧ chain A T 0 zs ∧ P (boundary B 0 zs)}

variable {k : Nat} {P : X → Prop}

def toChain (hR : R 0 = 0) (compat : ∀ x z, R (x + B z) = T z ↔ R x = A z)
    (p : Paths R B A k P) : Chains B A T k P :=
  ⟨p.val, p.property.1, (zero_iff_chain hR compat p.val).mp p.property.2.1,
    p.property.2.2⟩

def toPath (hR : R 0 = 0) (compat : ∀ x z, R (x + B z) = T z ↔ R x = A z)
    (c : Chains B A T k P) : Paths R B A k P :=
  ⟨c.val, c.property.1, (zero_iff_chain hR compat c.val).mpr c.property.2.1,
    c.property.2.2⟩

theorem toPath_toChain
    (hR : R 0 = 0) (compat : ∀ x z, R (x + B z) = T z ↔ R x = A z)
    (p : Paths R B A k P) : toPath hR compat (toChain hR compat p) = p := rfl

theorem toChain_toPath
    (hR : R 0 = 0) (compat : ∀ x z, R (x + B z) = T z ↔ R x = A z)
    (c : Chains B A T k P) : toChain hR compat (toPath hR compat c) = c := rfl

end WordChains
