import FosGame
import FosLayer
import FosBias
import FosTail

/-! Expected signed bias of the lower median in an even sample. -/

namespace Fos
open MeasureTheory

noncomputable def approxBias {n : ℕ} (k : ℕ) (y : Fin n → ℝ) : ℝ :=
  let w := raw (rankValue y k) / ((n:ℝ) * raw (average y))
  (n:ℝ)^2 * (w + w^2 - w/(n:ℝ) - raw (rankValue y k) / ((n:ℝ) * mix (rankValue y k)))

private theorem average_bounds (n : ℕ) (hn : 0 < n) :
    ∀ᵐ y ∂cube n, average y ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [cube_bounds n] with y h
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => (h i).1) hp.le
  · unfold average
    rw [div_le_iff₀ hp, one_mul]
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2))

private theorem observation_bounds (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    ∀ᵐ y ∂cube n, rankValue y k ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [cube_bounds n,cube_injective n] with y h hy
  obtain ⟨i,hi,_⟩ := unique_rank y hy k hk hn
  rw [rank_value y hy k i hi]
  exact h i

theorem sample_bias (n k : ℕ) (hn : 0 < n) (hk : 2*k = n) :
    Integrable (approxBias (n := n) k) (cube n) ∧
    Integrable (fun y : Fin n → ℝ => raw (rankValue y k) /
      ((n:ℝ) * mix (rankValue y k))) (cube n) ∧
    (∫ y, approxBias k y ∂cube n) ≤ -(eps/32) := by
  have h1 : 1 ≤ k := by omega
  have h2 : k ≤ n := by omega
  have hp : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hz := measurable_rankValue n k
  have hy : Measurable (@average n) := by unfold average; fun_prop
  have hzb := observation_bounds n k h1 h2
  have hyb := average_bounds n hn
  obtain ⟨hm,hv⟩ := median_moments (cube n) n k hn hk _ hz hzb
    (fun t ht => tail_probability n k h1 h2 t ht)
  exact ⟨bias_integrable (cube n) n hp _ _ hz hy hzb hyb,
    prediction_integrable (cube n) n hp _ hz hzb,
    bias (cube n) n hp _ _ hz hy hzb hyb hm (average_mean n hn) hv (average_variance n hn)⟩

end Fos

#print axioms Fos.sample_bias
