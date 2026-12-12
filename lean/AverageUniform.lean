import AverageLimits
import AverageDense
import AverageBounded

/-! Uniform sharpness of maximum support over all aspect ratios. -/
noncomputable section
namespace Transport.Average

theorem uniform_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n → (1-ε)*U m n ≤ (D m n:ℝ) :=
  combine dense bounded ε hε

theorem uniform_ratio (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n → |(D m n:ℝ)/U m n - 1| < ε :=
  ratio_of_uniform uniform_lower ε hε

theorem mean_ratios (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n →
      ∃ x y : ℝ, IsGreatest (means m n) (x,y) ∧
        |(x - (n:ℝ)/m)/(U m n/m) - 1| < ε ∧ |(y-1)/(U m n/n) - 1| < ε :=
  mean_ratios_of_uniform uniform_lower ε hε

theorem leading (ε : ℝ) (hε : 0 < ε) :
    ∃ (δ : ℝ) (M : ℕ), 0 < δ ∧ ∀ m n : ℕ, M ≤ m → m ≤ n →
      (n:ℝ) ≤ δ*m^2 → |(D m n:ℝ)/((m:ℝ)*Real.sqrt n) - 1| < ε :=
  leading_of_uniform uniform_lower ε hε

open Filter
open scoped Topology
variable {ι : Type*} {l : Filter ι} {m n : ι → ℕ}

theorem ratio_tendsto (hm : Tendsto m l atTop) (hmn : ∀ᶠ i in l, m i ≤ n i) :
    Tendsto (fun i => (D (m i) (n i):ℝ) / U (m i) (n i)) l (𝓝 1) :=
  ratio_tendsto_of_uniform uniform_lower hm hmn

theorem leading_tendsto (hm : Tendsto m l atTop) (hmn : ∀ᶠ i in l, m i ≤ n i)
    (hs : Tendsto (fun i => (n i:ℝ) / (m i:ℝ)^2) l (𝓝 0)) :
    Tendsto (fun i => (D (m i) (n i):ℝ) / ((m i:ℝ)*Real.sqrt (n i))) l (𝓝 1) :=
  leading_tendsto_of_uniform uniform_lower hm hmn hs

#print axioms ratio_tendsto
#print axioms leading_tendsto
#print axioms uniform_lower
#print axioms uniform_ratio
#print axioms mean_ratios
#print axioms leading
end Transport.Average
