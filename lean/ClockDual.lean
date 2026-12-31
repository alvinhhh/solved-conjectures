import ClockCone
import ClockNormalize
import ClockWeights
import ClockSwitch

namespace ClockDual

/-- In the absence of a strict reversal in the attainable cone, the
system coordinate can be normalized and every generator tested at once. -/
theorem weights_of_no_witness {n : ℕ}
    (C : Set (Option (Fin n) → ℝ)) (hC : Convex ℝ C)
    (hz : (0 : Option (Fin n) → ℝ) ∈ C)
    (z : Option (Fin n) → ℝ) (hin : z ∈ C) (hp : ∀ i, 0 < z (some i))
    (hd : ∀ x ∈ C, ¬ ∀ i, 0 < x i) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧
      ∀ x ∈ C, (∑ i, w i * x (some i)) ≤ -x none := by
  obtain ⟨g, hg, hpos, hnn⟩ := ClockCone.separator C hC hz hd
  obtain ⟨w, hw, hl⟩ := ClockNormalize.normalize g hpos hnn z hp (hg z hin)
  exact ⟨w, hw, fun x hx => hl x (hg x hx)⟩


theorem weights_iff {n : ℕ}
    (C : Set (Option (Fin n) → ℝ)) (hC : Convex ℝ C)
    (hz : (0 : Option (Fin n) → ℝ) ∈ C)
    (z : Option (Fin n) → ℝ) (hin : z ∈ C) (hp : ∀ i, 0 < z (some i)) :
    (∀ x ∈ C, ¬ ∀ i, 0 < x i) ↔
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧
      ∀ x ∈ C, (∑ i, w i * x (some i)) ≤ -x none := by
  refine ⟨weights_of_no_witness C hC hz z hin hp, ?_⟩
  rintro ⟨w, hw, hl⟩ x hx hxpos
  have h₀ : 0 ≤ ∑ i, w i * x (some i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hxpos (some i)).le
  exact (neg_neg_of_pos (hxpos none)).not_ge (h₀.trans (hl x hx))


end ClockDual
