import MedialPowers
import MedialTriangle

namespace MedialTriangle

/-- Zeng, Fei and Yang, Conjecture 5. Interior is expressed by strictly
positive barycentric coordinates with respect to the three midpoints. -/
theorem weighted_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B C P : E} {r s t x y z : ℝ} {n : ℕ}
    (hBC : dist C A ≤ dist B C) (hCA : dist A B ≤ dist C A)
    (htri : dist B C < dist C A + dist A B)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (h : r + s + t = 1)
    (hP : P = r • midpoint ℝ B C + s • midpoint ℝ C A + t • midpoint ℝ A B)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hn : 0 < n) :
    x * dist P A ^ n + y * dist P B ^ n + z * dist P C ^ n <
      max x y * ((dist A B + dist C A) / 2) ^ n + max y z * dist B C ^ n := by
  obtain ⟨ha, hb, hc, hsum⟩ := geometry hCA hBC htri hr hs ht h hP
  apply MedialPowers.weighted _ _ _ _ _ _ _ _ n dist_nonneg dist_nonneg dist_nonneg
    (by linarith only [hBC, hCA]) ha hb hc _ hx hy hz hn
  rwa [add_comm (dist B C)] at hsum

end MedialTriangle
