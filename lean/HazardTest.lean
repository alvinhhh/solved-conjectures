import HazardGap
import HazardPrefix
import HazardSeparation
import HazardSlope
import HazardVelocity

open Filter Topology

namespace HazardTest

/-- A feasible test records the two marginal and transformed power differences
at a time with cumulative order. A positive first difference is assumed to
guarantee the marginal prefix inequalities for this particular test. -/
theorem separation_at_limits {r x y : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (b c : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (lb : Tendsto b atTop (𝓝 (x ^ r))) (lc : Tendsto c atTop (𝓝 (y ^ r)))
    (feasible : ℝ → ℝ → Prop)
    (realize : ∀ n, ∃ C : ℝ, ∀ X Y : ℝ, 0 < Y → Y < X →
      ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧
        feasible (X - Y + u) (C + b n * X - c n * Y + v))
    (preserve : ∀ P W, feasible P W → 0 < P → 0 ≤ W) :
    y ≤ x := by
  apply HazardSlope.le_of_rpow_le hr hx hy
  apply le_of_tendsto_of_tendsto lc lb
  filter_upwards with n
  obtain ⟨C, hC⟩ := realize n
  apply HazardGap.separation_of_no_reversal (C := C) (hb n) zero_lt_one
  intro X Y hY hXY
  obtain ⟨u, v, hu, hv, hf⟩ := hC X Y hY hXY
  exact ⟨u, v, hu, hv, preserve _ _ hf⟩


/-- With a common distortion, the comparison of arbitrary levels has no
preferred direction, so the factor is constant on the tested set. -/
theorem constant_factor {α : Type*} [Nonempty α] (a : α → ℝ)
    (pos : ∀ i, 0 < a i) (separate : ∀ i j, a j ≤ a i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, a i = c := by
  obtain ⟨j⟩ := ‹Nonempty α›
  exact ⟨a j, pos j, fun i => le_antisymm (separate j i) (separate i j)⟩


end HazardTest
