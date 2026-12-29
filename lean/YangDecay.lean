import YangBase

open Set Filter Topology
noncomputable section
namespace YangSharp

def decay (z : ℝ) : ℝ := (Real.sqrt (1 + z^2) * Real.arsinh z / z - 1) / z^2

private theorem root_deriv (z : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sqrt (1 + t^2)) (z / Real.sqrt (1 + z^2)) z := by
  simpa only [Real.cosh_arsinh, Real.sinh_arsinh, div_eq_mul_inv] using
    (Real.hasDerivAt_arsinh z).cosh

private theorem pos_from_zero {f g : ℝ → ℝ} (h₀ : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (g t) t) (hp : ∀ t, 0 < t → 0 < g t)
    {z : ℝ} (hz : 0 < z) : 0 < f z := by
  have hm : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    exact hp t ht
  simpa only [h₀] using hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz.le) hz

private theorem arsinh_gap_pos {z : ℝ} (hz : 0 < z) :
    0 < Real.arsinh z - z / Real.sqrt (1 + z^2) := by
  refine pos_from_zero (f := fun t => Real.arsinh t - t / Real.sqrt (1 + t^2))
    (g := fun t => t^2 / Real.sqrt (1 + t^2)^3) (by simp) ?_ (by intros; positivity) hz
  intro t
  have hs : 0 < Real.sqrt (1 + t^2) := by positivity
  convert (Real.hasDerivAt_arsinh t).sub
    ((hasDerivAt_id' t).div (root_deriv t) hs.ne') using 1
  field_simp
  ring

private def gap (z : ℝ) : ℝ :=
  (3 + 2 * z^2) * Real.arsinh z - 3 * z * Real.sqrt (1 + z^2)

private theorem gap_pos {z : ℝ} (hz : 0 < z) : 0 < gap z := by
  refine pos_from_zero (g := fun t => 4 * t * (Real.arsinh t - t / Real.sqrt (1 + t^2)))
    (by simp [gap]) ?_ (fun t ht => mul_pos (by positivity) (arsinh_gap_pos ht)) hz
  intro t
  have hs : 0 < Real.sqrt (1 + t^2) := by positivity
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + t^2 by positivity)
  have hi := hasDerivAt_id' t
  convert ((((hi.pow 2).const_mul 2).const_add 3).mul (Real.hasDerivAt_arsinh t)).sub
    ((hi.const_mul 3).mul (root_deriv t)) using 1
  · rfl
  norm_num
  field_simp
  rw [hsq]
  ring

private theorem decay_deriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt decay (-(gap z / (z^4 * Real.sqrt (1 + z^2)))) z := by
  have hs : 0 < Real.sqrt (1 + z^2) := by positivity
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + z^2 by positivity)
  have hi := hasDerivAt_id' z
  convert (((((root_deriv z).mul (Real.hasDerivAt_arsinh z)).div hi hz.ne').sub_const 1).div
    (hi.pow 2) (by dsimp; positivity)) using 1
  · rfl
  norm_num [gap]
  field_simp
  rw [hsq]
  ring_nf
  rw [hsq]
  ring

theorem decay_anti : StrictAntiOn decay (Ioi (0 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun _ hz => (decay_deriv hz).continuousAt.continuousWithinAt)
  intro z hz
  have hz' : 0 < z := interior_subset hz
  rw [(decay_deriv hz').deriv]
  exact neg_neg_of_pos (div_pos (gap_pos hz') (by positivity))

end YangSharp
