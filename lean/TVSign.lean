import TVOrder

/-!
# A rational sign test for the lattice slice

Only two physical coordinates are needed. If an integer functional H
has entries of opposite signs, the two linear equations N·z = t and
H·z = 1 have a solution strictly inside the unit cube. In particular
testing the open slice suffices without passing to its boundary.
-/

namespace ThreeVote.Farey

variable {ι : Type*}

/-- Strict upper bound on the two-coordinate rational slices of N.
The pair of tested coordinates is (r/D,s/D). -/
def slice (N H : ι → ℤ) (t : ℤ) : Prop :=
  ∀ i j, i ≠ j → ∀ r s D : ℤ, 0 < D → -D < r → r < D → -D < s → s < D →
    N i * r + N j * s = t * D → H i * r + H j * s < D

theorem one_sign {N H : ι → ℤ} {t : ℤ} (ht : 0 < t) (hN : ∀ i, t < N i)
    (bound : slice N H t) : (∀ i, H i ≤ 0) ∨ (∀ i, 0 ≤ H i) := by
  by_cases h : ∀ i, H i ≤ 0
  · exact Or.inl h
  push Not at h
  obtain ⟨i,hi⟩ := h
  right
  intro j
  by_contra! hj
  have ij : i ≠ j := by rintro rfl; omega
  let D := N j * H i - N i * H j
  let r := N j - t * H j
  let s := t * H i - N i
  have ni := hN i
  have nj := hN j
  have ni₀ := ht.trans ni
  have nj₀ := ht.trans nj
  have rpos : 0 < r := sub_pos.mpr ((mul_neg_of_pos_of_neg ht hj).trans nj₀)
  have rhi : r < D := by
    have a := mul_le_mul_of_nonneg_left (show 1 ≤ H i by omega) nj₀.le
    have b := mul_lt_mul_of_neg_right ni hj
    unfold r D
    linarith
  have pos := rpos.trans rhi
  have slo : -D < s := by
    have a := mul_le_mul_of_nonneg_left (show H j ≤ -1 by omega) ni₀.le
    unfold s D
    linarith only [a, mul_pos ht hi, mul_pos nj₀ hi]
  have shi : s < D := by
    unfold s D
    linarith only [mul_lt_mul_of_pos_right nj hi, ni₀, mul_neg_of_pos_of_neg ni₀ hj]
  have eqN : N i*r+N j*s = t*D := by unfold r s D; ring
  have eqH : H i*r+H j*s = D := by unfold r s D; ring
  exact (bound i j ij r s D pos (by omega) rhi slo shi eqN).ne eqH

/-- At the lower-parent slice, the lattice sign estimate supplies
the two endpoint tests for d C₂ and -d C₃. -/
theorem ordered_of_slice {X P Q N : ι → ℤ} {a b t : ℤ}
    (ht : 0 < t) (hN : ∀ i, t < N i) (hx : ∀ i, 0 ≤ X i)
    (lo : ∀ i, Q i - P i ≤ a * X i) (hi : ∀ i, P i - Q i ≤ b * X i)
    (upper : slice N (fun i => a*X i + P i - Q i) t)
    (lower : slice N (fun i => -b*X i + P i - Q i) t) : ordered X P Q := by
  intro j
  by_cases h₁ : j ≤ -b
  · left
    intro i
    linarith only [hi i,mul_le_mul_of_nonneg_right h₁ (hx i)]
  by_cases h₂ : a ≤ j
  · right
    intro i
    linarith only [lo i,mul_le_mul_of_nonneg_right h₂ (hx i)]
  have mid : slice N (fun i => j*X i + P i - Q i) t := by
    intro i k hik r s D hD hr hr' hs hs' eq
    by_cases e : 0 ≤ X i*r + X k*s
    · have up := upper i k hik r s D hD hr hr' hs hs' eq
      linarith only [up, mul_le_mul_of_nonneg_right (le_of_not_ge h₂) e]
    · have down := lower i k hik r s D hD hr hr' hs hs' eq
      linarith only [down, mul_le_mul_of_nonpos_right (le_of_not_ge h₁) (le_of_not_ge e)]
  rcases one_sign ht hN mid with h | h
  · exact Or.inl fun i => sub_nonpos.mp (h i)
  · exact Or.inr fun i => sub_nonneg.mp (h i)

end ThreeVote.Farey

#print axioms ThreeVote.Farey.one_sign
#print axioms ThreeVote.Farey.ordered_of_slice
