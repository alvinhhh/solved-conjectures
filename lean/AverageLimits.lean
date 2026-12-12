import AverageLeading

/-! Filter formulations of the two sharpness estimates. -/
noncomputable section
namespace Transport.Average
open Filter
open scoped Topology
variable {ι : Type*} {l : Filter ι} {m n : ι → ℕ}

theorem ratio_tendsto_of_uniform (hu : UniformEstimate)
    (hm : Tendsto m l atTop) (hmn : ∀ᶠ i in l, m i ≤ n i) :
    Tendsto (fun i => (D (m i) (n i):ℝ) / U (m i) (n i)) l (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := ratio_of_uniform hu ε hε
  filter_upwards [hm.eventually (eventually_ge_atTop M),hmn] with i hi h
  rw [Real.dist_eq]
  exact hM _ _ hi h

theorem leading_tendsto_of_uniform (hu : UniformEstimate)
    (hm : Tendsto m l atTop) (hmn : ∀ᶠ i in l, m i ≤ n i)
    (hs : Tendsto (fun i => (n i:ℝ) / (m i:ℝ)^2) l (𝓝 0)) :
    Tendsto (fun i => (D (m i) (n i):ℝ) / ((m i:ℝ)*Real.sqrt (n i))) l (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,M,hδ,hM⟩ := leading_of_uniform hu ε hε
  filter_upwards [hm.eventually (eventually_ge_atTop (max M 1)),hmn,
    hs.eventually (gt_mem_nhds hδ)] with i hi h hiδ
  have hp : (0:ℝ) < m i := by
    exact_mod_cast (show 0 < m i from (le_max_right M 1).trans hi)
  rw [Real.dist_eq]
  exact hM _ _ ((le_max_left M 1).trans hi) h
    ((div_lt_iff₀ (pow_pos hp 2)).mp hiδ).le

#print axioms U_le_original
#print axioms original_le_U_add
#print axioms leading_of_uniform
#print axioms ratio_tendsto_of_uniform
#print axioms leading_tendsto_of_uniform
end Transport.Average
