import ElephantInterpolation
import ElephantLift
import ElephantInverseLinear
import ElephantFixed

noncomputable section
open Elephant.Inversion
namespace Elephant.Interpolation

theorem real_interpolation :
    ∃ a₀ : ℝ, 3/4 < a₀ ∧ a₀ < 1 ∧ ∀ a : ℝ, a₀ < a → a < 1 →
      ∀ m : SeqR, GLRS a m → Interpolates a m := by
  apply interpolation_interval
    (fun hf hg => Small.mix_regular hf hg)
    (fun hf hx => Small.atom_regular hf hx) opposing_regular
  exact small_fixed_point (fun hf hg => Small.mix_small hf hg)
    (fun hf => Small.atom_small (a := 1) hf (by norm_num))
    (fun hf => Small.atom_small (a := -1) hf (by norm_num))
    (fun hf => Small.zero_atom_small hf)
    opposing_small zero_one_small (fun hg => Small.linear_inverse hg)

theorem real_interpolation_full :
    ∃ a₀ : ℝ, 3/4 < a₀ ∧ a₀ < 1 ∧ ∀ a : ℝ, a₀ < a → a < 1 →
      ∀ m : SeqR, m 0 = 1 → m 1 = 1 →
        (∀ n : ℕ, (1+a*n)*m n = ∑ i ∈ Finset.range (n+1),
          (if Even i then (1:ℝ) else a)*m i*m (n-i)) →
        ∃ ρ d : ℝ, ∃ w : ℝ → ℝ, 0 < ρ ∧ 3/4 ≤ 2*a/(1+a) ∧ |1/a-1| ≤ 1/8 ∧
          |d| < 1/16 ∧ Weighted (3/2) w ∧ wnorm (3/2) w < 1/16 ∧
          |d| ≤ 6800000*(1-a) ∧ wnorm (3/2) w ≤ 12800000*(1-a) ∧
          ∀ n : ℕ, denom (2*a/(1+a)) (1/a) d w ↑(2*n) = m (2*n) / ρ^(2*n) := by
  obtain ⟨a₀,h₀,h₁,h⟩ := real_interpolation
  exact ⟨a₀,h₀,h₁,fun a ha ha' m hz ho hr => h a ha ha' m (glrs_of_full hz ho hr)⟩

#print axioms real_interpolation_full

end Elephant.Interpolation
