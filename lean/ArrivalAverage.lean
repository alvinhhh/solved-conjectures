import ArrivalCompress
import Mathlib.Algebra.BigOperators.Field

/-! Average over both orientations and all copies, regardless of how the
ordered algorithm treats individual labels. -/
namespace Arrivals
open Finset
open scoped Classical

variable {n d : ℕ} {g : Net (Fin n)} {x : Weights (Site n d)}

noncomputable def backMap (x : Weights (Site n d)) : Weights (Fin n) :=
  fun i j => (core x i j + core x j i) / (2 * ((d:ℝ)*d))

theorem back_symmetric (x : Weights (Site n d)) (i j : Fin n) :
    backMap x i j = backMap x j i := by
  unfold backMap
  rw [add_comm]

theorem back_legal (hd : 0 < d) (hg : ∀ i j, g i j ↔ g j i) (hx : Legal (board d g) x) :
    Legal g (backMap x) := by
  have hpos : (0:ℝ) < 2 * ((d:ℝ)*d) := by positivity
  have bound (i : Fin n) : (∑ j, backMap x i j) ≤ 1 := by
    unfold backMap
    rw [← sum_div, sum_add_distrib, div_le_iff₀ hpos]
    linarith [core_row hx i, core_col hx i]
  have van (i j : Fin n) (e : ¬g i j) : core x i j = 0 := by
    apply sum_eq_zero
    exact fun a _ => hx.supp _ _ fun f => e f.2
  constructor
  · intro i j
    exact div_nonneg (add_nonneg (sum_nonneg fun _ _ => hx.pos _ _)
      (sum_nonneg fun _ _ => hx.pos _ _)) hpos.le
  · intro i j e
    simp [backMap, van i j e, van j i (mt (hg j i).mp e)]
  · exact bound
  · intro i
    convert bound i using 1
    exact sum_congr rfl fun j _ => back_symmetric x j i

theorem back_mass (hd : 0 < d) (x : Weights (Site n d)) :
    (d:ℝ) * d * mass (backMap x) = mass (core x) := by
  have eq : (∑ i, ∑ j, core x j i) = ∑ i, ∑ j, core x i j := sum_comm
  unfold mass backMap
  simp only [← sum_div, sum_add_distrib, eq]
  have hd' : (d : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem total_bound {c : ℝ} (hd : 0 < d) (hx : Beats (board d g) c x)
    (z : Weights (Fin n)) (hz : Legal g z) (hb : Binary z) :
    (d:ℝ) * d * (c * mass z - mass (backMap x)) ≤
      2 * Fintype.card (Other n d) := by
  have h := hx.2 _ (expand_legal hz) (expand_binary hb)
  rw [expand_mass] at h
  rw [mul_sub, back_mass hd]
  linarith [core_loss hx.1]

end Arrivals

#print axioms Arrivals.backMap
#print axioms Arrivals.back_symmetric
#print axioms Arrivals.back_legal
#print axioms Arrivals.back_mass
#print axioms Arrivals.total_bound
