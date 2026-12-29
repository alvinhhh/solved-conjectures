import HallCertificates

/-! Taking the whole complementary subgroup gives a shorter series even
with full periods at each stage. -/

namespace HallSeries

def subgroup : List ℕ := [0,9,18,27,36,45,54,63]

theorem subgroup_cover : CoversOnce ball subgroup := by decide +kernel

theorem subgroup_periods :
    Stabilizer subgroup 72 9 ∧ Stabilizer ball 9 1 := by decide +kernel

theorem shorter : Series ball 72 [9,1] ∧ ¬ Longest ball 72 [9,1] := by
  refine ⟨.last (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide),?_⟩
  intro h
  exact (by decide : ¬ [36,12,3,1].length ≤ ([9,1] : List ℕ).length)
    (h.2 _ first_series)

end HallSeries
