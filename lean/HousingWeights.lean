import HousingSlots
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A representation of Simpson scores and the order equivalence needed
for sign-preserving reduction of the concatenated rational weights. -/

noncomputable section
namespace Housing

variable {L D X : Type*}

/-- Aggregate contribution from labels that no agent carries is hidden in B.
The variables t are the numbers of occupants of the agent labels. -/
theorem square_expansion (J : Finset L) (c t : L → ℚ) (B : ℚ) :
    B + (∑ l ∈ J, (c l + t l)^2) =
      (B + ∑ l ∈ J, (c l)^2) + (∑ l ∈ J, 2*c l*t l) + ∑ l ∈ J, (t l)^2 := by
  rw [add_assoc B, add_assoc B, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

def dot (J : Finset D) (w : D → ℚ) (b : D → ℤ) : ℚ :=
  ∑ i ∈ J, w i * (b i : ℚ)

theorem dot_difference (J : Finset D) (w : D → ℚ) (b d : D → ℤ) :
    dot J w (fun i => b i - d i) = dot J w b - dot J w d := by
  simp only [dot, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

/-- Coefficients for one score can include individual counts and their
sum of squares. All coordinates are nonnegative and bounded by C. -/
theorem comparison_preserved (J : Finset D) (w z : D → ℚ) (C : ℤ)
    (preserve : ∀ b : D → ℤ, (∀ i ∈ J, -C ≤ b i ∧ b i ≤ C) →
      (0 ≤ dot J w b ↔ 0 ≤ dot J z b))
    (b d : D → ℤ) (hb : ∀ i ∈ J, 0 ≤ b i ∧ b i ≤ C)
    (hd : ∀ i ∈ J, 0 ≤ d i ∧ d i ≤ C) :
    -dot J w b ≤ -dot J w d ↔ -dot J z b ≤ -dot J z d := by
  have h := preserve (fun i => b i - d i) (by
    intro i hi
    obtain ⟨_, _⟩ := hb i hi
    obtain ⟨_, _⟩ := hd i hi
    constructor <;> omega)
  simpa only [dot_difference, sub_nonneg, neg_le_neg_iff] using h

def StableAt (moves : Set (X × X × X)) (mode : Bool) (s : X → ℚ) : Prop :=
  ∀ a b c, (a,b,c) ∈ moves → ¬block mode (s a) (s b) (s c)

/-- Every potential deviation has a triple of features for its agent,
its unit and the common destination. All ties are preserved. -/
theorem compression_correct (J : Finset D) (w z : D → ℚ) (C : ℤ)
    (preserve : ∀ b : D → ℤ, (∀ i ∈ J, -C ≤ b i ∧ b i ≤ C) →
      (0 ≤ dot J w b ↔ 0 ≤ dot J z b))
    (code : X → D → ℤ) (bound : ∀ a i, i ∈ J → 0 ≤ code a i ∧ code a i ≤ C)
    (moves : Set (X × X × X)) (mode : Bool) :
    StableAt moves mode (fun a => -dot J w (code a)) ↔
      StableAt moves mode (fun a => -dot J z (code a)) := by
  have same := fun a b => comparison_preserved J w z C preserve (code a) (code b)
    (bound a) (bound b)
  unfold StableAt block
  simp only [lt_iff_not_ge, same]

#print axioms square_expansion
#print axioms dot_difference
#print axioms comparison_preserved
#print axioms compression_correct

end Housing
end
