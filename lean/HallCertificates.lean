import HallSeventyTwo

/-! Two choices of complement in the cyclic example. Their full groups of
periods realize the two first subgroup indices used in the series. -/

namespace HallSeries

def centersA : List ℕ := [0,3,6,9,36,39,42,45]
def centersB : List ℕ := [0,3,18,21,36,39,54,57]

def sums (a b : List ℕ) : List ℕ :=
  a.flatMap fun x => b.map fun y => (x + y) % 72

def CoversOnce (a b : List ℕ) : Prop :=
  (sums a b).length = 72 ∧ (sums a b).Nodup

instance (a b : List ℕ) : Decidable (CoversOnce a b) := by
  unfold CoversOnce
  infer_instance

theorem coverA : CoversOnce ball centersA := by decide +kernel
theorem coverB : CoversOnce ball centersB := by decide +kernel

theorem centersA_periods :
    Stabilizer centersA 72 36 ∧ Stabilizer centersA 12 3 := by decide +kernel

theorem centersB_periods :
    Stabilizer centersB 72 18 ∧ Stabilizer centersB 6 3 := by decide +kernel

end HallSeries
