import ArrivalDegrees
import ArrivalCausal
import ArrivalAverage
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! A finite reduction with an arbitrarily small uniform additive error. -/
namespace Arrivals
open Finset

/-- The entire labeled degree list takes at most two values. -/
def TwoLevels (c : ℝ) : Prop :=
  ∀ (U : Type) [Fintype U] (s d : Bool × U → ℕ), Sorted s d →
    (∃ lo hi, ∀ v, d v = lo ∨ d v = hi) →
    ∃ A : Net U → Weights U,
      (∀ g, degree g = d → Beats g c (A g)) ∧
      ∀ g h, degree g = d → degree h = d → ∀ t, Visible s g h t →
        ∀ i j, s (false,i) ≤ t → s (true,j) ≤ t → A g i j = A h i j

private theorem size (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, n < d ∧ 2 * (Fintype.card (Other n d) : ℝ) ≤
      ((d:ℝ)*d) * ε := by
  obtain ⟨d,h⟩ := exists_nat_gt (max (n:ℝ) ((2 * (1 + (n:ℝ)*n)) / ε))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp h
  have hd : n < d := by exact_mod_cast h1
  refine ⟨d,hd,?_⟩
  have le : ((d-n:ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d n
  have big := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp h2).le
      (show (0:ℝ) ≤ d by positivity)
  simp only [Other, Back, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_add, Nat.cast_mul]
  linarith

theorem two_degrees {c : ℝ} (hc : TwoLevels c) (n : ℕ) (hn : 0 < n)
    (ε : ℝ) (hε : 0 < ε) : FiniteRule n c ε := by
  obtain ⟨d,hd,little⟩ := size n hε
  have dp : 0 < d := by omega
  have pos : (0:ℝ) < d * (d:ℝ) := by positivity
  obtain ⟨s,hs,phase_order⟩ := times hn hd
  have two : ∃ lo hi, ∀ v : Bool × Site n d, profile v = lo ∨ profile v = hi := by
    refine ⟨d, n * (d*d), ?_⟩
    intro v
    unfold profile
    split <;> simp
  obtain ⟨A,ha,online⟩ := hc _ s profile hs two
  refine ⟨fun g => backMap (A (board d g)), ?_, ?_⟩
  · intro g hg
    have h := ha _ (board_degree hd.le hg)
    refine ⟨back_legal dp hg h.1, back_symmetric _, ?_⟩
    intro z hz hb
    have small := (total_bound dp h z hz hb).trans little
    have := le_of_mul_le_mul_left small pos
    linarith
  · intro g h hg hh t e i j hi hj
    have cell (u v : Fin n) (hu : u.val ≤ t) (hv : v.val ≤ t) :
        core (A (board d g)) u v = core (A (board d h)) u v := by
      apply sum_congr rfl
      intro a _
      exact online _ _ (board_degree hd.le hg) (board_degree hd.le hh) _
        (same_lift phase_order e u v hu hv a) _ _ (le_max_left _ _) (le_max_right _ _)
    simp only [backMap, cell i j hi hj, cell j i hj hi]

end Arrivals

#print axioms Arrivals.TwoLevels
#print axioms Arrivals.two_degrees
