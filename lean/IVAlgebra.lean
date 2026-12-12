import IVRatio
import IVLower

namespace Inverse

-- Passing to a finer dyadic grid preserves the two swing counts.
private theorem finer_grid {n k : ℕ} {x : ℝ} (g : Grid n x) (h : n ≤ k) :
    Grid k x := by
  obtain ⟨j,hj⟩ := g
  refine ⟨j*2^(k-n), ?_⟩
  push_cast
  rw [← hj, mul_assoc, ← pow_add, Nat.add_sub_of_le h]

theorem grid_finish {m n : ℕ} (hm : 2 ≤ m) (hn : n ≤ 2*(m-1))
    {x W E d : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ W) (he : 0 ≤ E)
    (gx : Grid n x) (gw : Grid n (2*W))
    (hb : tak n x ≤ 4*W)
    (hs : 0 < 1-2*E+W)
    (h1 : 3/4 - (1-x/2-E)/(1-2*E+W) ≤ d/2)
    (h2 : 1/4 - (x/2-E)/(1-2*E+W) ≤ d/2)
    (h3 : W/(1-2*E+W) ≤ d/2) : ratio m ≤ d := by
  by_cases h : 2/5 ≤ d
  · exact (ratio_upper hm).trans h
  have hd : 0 ≤ d := by linarith only [h3, div_nonneg hw hs.le]
  have hw' : W < 1/4 := by
    have t : W/(1-2*E+W) < 1/5 := by linarith only [h,h3]
    linarith only [he, (div_lt_iff₀ hs).mp t]
  have gap : W < 1-x := by
    have t : 1/2 < (1-x/2-E)/(1-2*E+W) := by linarith only [h,h1]
    linarith only [(lt_div_iff₀ hs).mp t]
  have hx1 : x ≤ 1 := by linarith only [gap,hw]
  -- Neither branch of the middle-interval estimate can fit the tail.
  have small : x < 3/16 := by
    by_contra! hmid
    rcases min_le_iff.mp ((tak_middle gx hmid hx1).trans hb) with z | z
    · linarith only [z,hw']
    · linarith only [z,gap]
  refine rounded_bound hm (finer_grid gx hn) (finer_grid gw hn) hx hw ?_ ?_ ?_
  · rcases min_le_iff.mp ((tak_lower gx hx hx1).trans hb) with z | z
    · exact (min_le_left _ _).trans z
    rcases min_le_iff.mp z with z | z
    · exact (min_le_right _ _).trans z
    · linarith only [hw',small,z]
  · linarith only [(div_le_iff₀ hs).mp h3, mul_nonneg hd he]
  · have t : 1/4-d/2 ≤ (x/2-E)/(1-2*E+W) := by linarith only [h2]
    linarith only [(le_div_iff₀ hs).mp t, he, mul_nonneg hd he]

end Inverse

#print axioms Inverse.grid_finish
