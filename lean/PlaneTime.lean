import PlaneWindow

/-! Collection times in Steiner 2-designs under independent uniform block draws. -/

namespace SteinerTime
universe u

/-- An absolute estimate uniform in both the number of points and the block size. -/
theorem gap_bound :
    ∃ C R : ℝ, 0 < C ∧ 2 ≤ R ∧
      ∀ (β : Type u) [Fintype β] [DecidableEq β] (D : Family β) (s : ℕ),
      Steiner D s → R ≤ rep β s →
      |scaledGap D s - tau β s / (6 * (rep β s)^2) * center (Fintype.card β)|
        ≤ C * (Real.log (rep β s))^4 / (rep β s)^4 :=
  gap_of_window window

/-- Equivalently, the excess mean is asymptotic to
τ (log n)² / (6 p r²), uniformly over the designs. -/
theorem ratio_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (β : Type u) [Fintype β] [DecidableEq β] (D : Family β) (s : ℕ),
      Steiner D s → N ≤ Fintype.card β →
        |6 * (rep β s)^2 * (prob β s * (mean D - mean (full β s))) /
          (tau β s * (Real.log (sizeR β))^2) - 1| < ε :=
  ratio_uniform_of_estimate gap_bound ε hε

/-- Any such design with sufficiently many points is slower in expectation
than the full family of blocks of the same size. -/
theorem eventually_slower :
    ∃ N : ℕ, ∀ (β : Type u) [Fintype β] [DecidableEq β] (D : Family β) (s : ℕ),
      Steiner D s → N ≤ Fintype.card β → mean (full β s) < mean D :=
  eventually_slower_of_estimate gap_bound

/-- The leading constant is the same for projective and affine planes. -/
theorem planes_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ (q : ℕ), Q ≤ q →
      ∀ (β : Type u) [Fintype β] [DecidableEq β] (D : Family β) (s : ℕ),
      Steiner D s →
      ((Fintype.card β = q^2 + q + 1 ∧ s = q+1) ∨
       (Fintype.card β = q^2 ∧ s = q)) →
      |6 * (q:ℝ)^2 * (mean D - mean (full β s)) / (Real.log (sizeR β))^2 - 1| < ε :=
  planes_uniform_of_estimate gap_bound ε hε

end SteinerTime

#print axioms SteinerTime.gap_bound
#print axioms SteinerTime.ratio_uniform
#print axioms SteinerTime.eventually_slower
#print axioms SteinerTime.planes_uniform
