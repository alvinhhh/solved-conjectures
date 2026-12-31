import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Filter
open scoped Topology

namespace DescentStep

theorem numerator_neg {a b c F G : ℝ}
    (hleft : a * G < b * F) (hright : c * F < b * G) :
    (c - b) * F - G * (b - a) < 0 := by
  rw [sub_lt_zero, sub_mul, mul_sub, mul_comm G b, mul_comm G a]
  exact sub_lt_sub hright hleft

theorem ratio_deriv_neg {F G : ℝ → ℝ} {a b c t : ℝ}
    (hF : 0 < F t) (dF : HasDerivAt F (b - a) t) (dG : HasDerivAt G (c - b) t)
    (hleft : a * G t < b * F t) (hright : c * F t < b * G t) :
    deriv (fun u => G u / F u) t < 0 := by
  rw [(dG.fun_div dF hF.ne').deriv]
  exact div_neg_of_neg_of_pos (numerator_neg hleft hright) (sq_pos_of_pos hF)

theorem ratio_strictAntiOn {a b c F G : ℝ → ℝ}
    (hF : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < F t)
    (dF : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (b t - a t) t)
    (dG : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt G (c t - b t) t)
    (hleft : ∀ t ∈ Ioo (0 : ℝ) 1, a t * G t < b t * F t)
    (hright : ∀ t ∈ Ioo (0 : ℝ) 1, c t * F t < b t * G t) :
    StrictAntiOn (fun u => G u / F u) (Ioo (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ ?_
  · intro t ht
    exact ((dG t ht).fun_div (dF t ht) (hF t ht).ne').continuousAt.continuousWithinAt
  · intro t ht
    have h := interior_subset ht
    exact ratio_deriv_neg (hF t h) (dF t h) (dG t h) (hleft t h) (hright t h)

theorem cross_lt_of_ratio_limits {H F G : ℝ → ℝ} {L x y : ℝ}
    (hGF : StrictAntiOn (fun u => G u / F u) (Ioo (0 : ℝ) 1))
    (hFH : StrictAntiOn (fun u => F u / H u) (Ioo (0 : ℝ) 1))
    (hzero : Tendsto (fun u => G u / F u) (𝓝[>] 0) (𝓝 L))
    (hone : Tendsto (fun u => F u / H u) (𝓝[<] 1) (𝓝 L))
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hFx : 0 < F x) (hHy : 0 < H y) :
    G x * H y < F x * F y := by
  obtain ⟨z, hz, hzx⟩ := exists_between hx.1
  have hzI : z ∈ Ioo (0 : ℝ) 1 := ⟨hz, hzx.trans hx.2⟩
  have hzL : G z / F z ≤ L := by
    apply ge_of_tendsto hzero
    filter_upwards [Ioo_mem_nhdsGT hz] with u hu
    exact (hGF ⟨hu.1, hu.2.trans hzI.2⟩ hzI hu.2).le
  have hLy : L ≤ F y / H y := by
    apply le_of_tendsto hone
    filter_upwards [Ioo_mem_nhdsLT hy.2] with u hu
    exact (hFH hy ⟨hy.1.trans hu.1, hu.2⟩ hu.1).le
  rw [mul_comm (F x) (F y)]
  exact (div_lt_div_iff₀ hFx hHy).mp ((hGF hzI hx hzx).trans_le (hzL.trans hLy))

theorem cross_lt {H F G : ℝ → ℝ} {x y : ℝ}
    (hGF : StrictAntiOn (fun u => G u / F u) (Ioo (0 : ℝ) 1))
    (hFH : StrictAntiOn (fun u => F u / H u) (Ioo (0 : ℝ) 1))
    (hG : ContinuousOn G (Icc (0 : ℝ) 1))
    (hF : ContinuousOn F (Icc (0 : ℝ) 1))
    (hH : ContinuousOn H (Icc (0 : ℝ) 1))
    (hGF_end : G 0 = F 1) (hFH_end : F 0 = H 1) (hden : H 1 ≠ 0)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hFx : 0 < F x) (hHy : 0 < H y) :
    G x * H y < F x * F y := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m0 := Icc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)
  have m1 := Icc_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)
  refine cross_lt_of_ratio_limits (L := F 1 / H 1) hGF hFH ?_ ?_ hx hy hFx hHy
  · rw [← hGF_end, ← hFH_end]
    exact ((hG 0 h0).mono_of_mem_nhdsWithin m0).tendsto.div
      ((hF 0 h0).mono_of_mem_nhdsWithin m0).tendsto (by rw [hFH_end]; exact hden)
  · exact ((hF 1 h1).mono_of_mem_nhdsWithin m1).tendsto.div
      ((hH 1 h1).mono_of_mem_nhdsWithin m1).tendsto hden

end DescentStep
