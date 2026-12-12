import BettiScale
import BettiGraph

/-! Exact catenary degrees of 18 for every nonnegative parameter and for infinity. -/
noncomputable section
namespace BettiGap

/-- Omitting zero coordinates also gives support size when p = 0. -/
def contribution (p : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else (n : ℝ) ^ p

/-- Up to p = 1 the length is the sum of the powers. Above 1 it is the norm. -/
def length (p : ℝ) (z : Vec) : ℝ :=
  outer p (contribution p z.a + contribution p z.b + contribution p z.c + contribution p z.d)

def supLength (z : Vec) : ℝ := (max (max z.a z.b) (max z.c z.d) : ℕ)

private theorem values_real {p : ℝ} (hp : 0 ≤ p) :
    Values (length p) (single p 2) (single p 3) (pair p 2) (pair p 3) := by
  constructor <;> norm_num [length, contribution, A, B, C, D, single, pair,
    outer_zero hp, outer_one, add_comm]

private theorem values_sup : Values supLength 2 3 2 3 := by
  constructor <;> norm_num [supLength, A, B, C, D]

theorem degrees {p : ℝ} (hp : 0 ≤ p) :
    Degree gens 18 (weak (length p)) (min (single p 3) (pair p 2)) ∧
    Degree gens 18 (strong (length p)) (max (single p 3) (pair p 2)) ∧
    ((∃ d : ℝ, Degree gens 18 (weak (length p)) d ∧ Degree gens 18 (strong (length p)) d)
      ↔ p = 1) := by
  obtain ⟨ha, hb, hat, hbt, hta, htb, he⟩ := scalar hp
  have hw := weak_degree (values_real hp) ha hb hat hbt hta htb
  have hs := strong_degree (values_real hp) ha hb
  refine ⟨hw, hs, ?_⟩
  constructor
  · rintro ⟨d, hd, hd'⟩
    have e := (degree_unique hs hd').trans (degree_unique hd hw)
    apply he.mp
    exact le_antisymm ((le_max_left _ _).trans (e.le.trans (min_le_right _ _)))
      ((le_max_right _ _).trans (e.le.trans (min_le_left _ _)))
  · intro h
    rw [he.mpr h, min_self] at hw
    rw [he.mpr h, max_self] at hs
    exact ⟨_, hw, hs⟩

theorem degrees_infinity :
    Degree gens 18 (weak supLength) 2 ∧ Degree gens 18 (strong supLength) 3 := by
  have hw := weak_degree values_sup (by norm_num) le_rfl le_rfl
    (by norm_num) (by norm_num) (by norm_num)
  have hs := strong_degree values_sup (by norm_num) le_rfl
  norm_num at hw hs
  exact ⟨hw, hs⟩

/-- The two degrees agree at this Betti element precisely for p = 1. -/
theorem counterexample :
    Numerical gens ∧ Minimal gens ∧ Betti gens 18 ∧
    Degree gens 18 (weak (length 0)) 1 ∧ Degree gens 18 (strong (length 0)) 2 ∧
    Degree gens 18 (weak supLength) 2 ∧ Degree gens 18 (strong supLength) 3 ∧
    ∀ p : ℝ, 0 ≤ p →
      Degree gens 18 (weak (length p)) (min (single p 3) (pair p 2)) ∧
      Degree gens 18 (strong (length p)) (max (single p 3) (pair p 2)) ∧
      ((∃ d : ℝ, Degree gens 18 (weak (length p)) d ∧ Degree gens 18 (strong (length p)) d)
        ↔ p = 1) := by
  obtain ⟨hw, hs, _⟩ := degrees (p := 0) le_rfl
  norm_num [single, pair, outer] at hw hs
  exact ⟨numerical, minimal, betti, hw, hs, degrees_infinity.1, degrees_infinity.2,
    fun _ hp => degrees hp⟩

end BettiGap
