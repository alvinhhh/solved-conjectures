import HallSeries

/-! A connected symmetric nine-point example, in subgroup-index notation.
Even the full translation stabilizers give two distinct longest series. -/

namespace HallSeries

def ball : List ℕ := [0,1,12,23,25,47,49,60,71]

theorem directions :
    ball.length = 3 ^ 2 ∧ ball.Nodup ∧ 0 ∈ ball ∧ 1 ∈ ball ∧
    (∀ a ∈ ball, a < 72 ∧ (72 - a) % 72 ∈ ball) := by
  decide

theorem aperiodic : Stabilizer ball 72 72 := by decide +kernel

theorem full_periods :
    Stabilizer ball 36 12 ∧ Stabilizer ball 18 6 ∧ Stabilizer ball 3 1 := by
  decide +kernel

theorem first_series : Series ball 72 [36,12,3,1] :=
  .more (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (.last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem second_series : Series ball 72 [18,6,3,1] :=
  .more (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (.last (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

def Longest (a : List ℕ) (n : ℕ) (l : List ℕ) : Prop :=
  Series a n l ∧ ∀ k : List ℕ, Series a n k → k.length ≤ l.length

theorem nonunique :
    Stabilizer ball 72 72 ∧
    ∃ l k, l ≠ k ∧ Longest ball 72 l ∧ Longest ball 72 k := by
  refine ⟨aperiodic,[36,12,3,1],[18,6,3,1],by decide,⟨first_series,?_⟩,second_series,?_⟩
  all_goals
    intro k hk
    exact bound72 hk (by decide) (by decide)

end HallSeries
