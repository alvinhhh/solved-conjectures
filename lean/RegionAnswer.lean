import RegionSimulation
import RegionReflection
import RegionLift
import SketchResults

noncomputable section
open SketchLimit Finset Classical
namespace SketchRegion

variable {n k i j : ℕ} {p q a b : ℝ}

def folded (p : ℝ) := min p (1-p)

/-- The inequality matters only with genuine compression and correlations of the same sign. -/
def Criterion (n k : ℕ) (p q : ℝ) : Prop :=
  n ≤ k ∨ rho p * rho q ≤ 0 ∨
  g k (min (folded p) (folded q)) ≤ g k (max (folded p) (folded q))

private theorem card_cube (k : ℕ) : Fintype.card (Cube k) = 2^k := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

private theorem same_law (h : k ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) : Best h p p := by
  apply best_of_sim h
  intro A
  have ht (y : Cube k) : ∑ x : Cube k, mass p x * out p A y = out p A y := by
    rw [← sum_mul, mass_total, one_mul]
  refine ⟨fun _ y => out p A y, ?_, ?_, ht, ht⟩
  · intro x y
    exact sum_nonneg fun z _ => by split <;> first | exact mass_nonneg hp z | exact le_rfl
  · intro x
    unfold out
    rw [sum_comm]
    refine (sum_congr rfl (g := fun z : Cube n => mass p z) ?_).trans (mass_total n p)
    intro z _
    rw [sum_eq_single (A z)]
    · simp
    · intro y _ hy
      exact ite_eq_right (Ne.symm hy)
    · simp

theorem oriented_iff (h : k < n) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1/2)
    (ho : Oriented p q a b) : Best h.le p q ↔ g k a ≤ g k b := by
  refine ⟨fun hbest => necessary h ha hab hb ho (hbest (extra h) (extra h)), ?_⟩
  intro hg
  apply best_of_sim h.le
  intro A
  by_cases hk : k = 0
  · exact sim_trivial A (by rw [card_cube, hk, pow_zero])
  have hs := simulate (Gate.positive (Nat.pos_of_ne_zero hk) ha hab hb hg) (card_cube k).le A
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hs
  · exact reflect_sim A hs

private theorem flip_best (h : k ≤ n) : Best h p q ↔ Best h q p :=
  ⟨fun hp C D => (hp C D).swap, fun hq C D => (hq C D).swap⟩

private theorem order_iff (h : k < n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (hlt : p < q) (hs : 0 < rho p * rho q) :
    Best h.le p q ↔ g k (min (folded p) (folded q)) ≤ g k (max (folded p) (folded q)) := by
  unfold rho at hs
  unfold folded
  rcases mul_pos_iff.mp hs with ⟨hp',hq'⟩ | ⟨hp',hq'⟩
  · rw [min_eq_left (by linarith : p ≤ 1-p), min_eq_left (by linarith : q ≤ 1-q),
        min_eq_left hlt.le, max_eq_right hlt.le]
    exact oriented_iff h hp.1 hlt (by linarith) (.inl ⟨rfl,rfl⟩)
  · have hrev := sub_lt_sub_left hlt 1
    rw [min_eq_right (by linarith : 1-p ≤ p), min_eq_right (by linarith : 1-q ≤ q),
        min_eq_right hrev.le, max_eq_left hrev.le, flip_best]
    exact oriented_iff h (sub_nonneg.mpr hq.2) hrev (by linarith) (.inr ⟨by ring,by ring⟩)

theorem exact_region (h : k ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    Best h p q ↔ Criterion n k p q := by
  unfold Criterion
  by_cases hall : n ≤ k
  · exact iff_of_true (best_of_sim h fun A => sim_small A hall) (.inl hall)
  rw [or_iff_right hall]
  by_cases he : p = q
  · subst q
    exact iff_of_true (same_law h hp) (.inr (by simp))
  by_cases hs : rho p * rho q ≤ 0
  · exact iff_of_true (optimal_opposite h hp hq he hs) (.inl hs)
  rw [or_iff_right hs]
  rcases lt_or_gt_of_ne he with hlt | hlt
  · exact order_iff (lt_of_not_ge hall) hp hq hlt (lt_of_not_ge hs)
  rw [min_comm, max_comm, flip_best]
  exact order_iff (lt_of_not_ge hall) hq hp hlt (by rw [mul_comm]; exact lt_of_not_ge hs)

/-- The two messages may have different lengths. -/
theorem distributed_region (hi : i ≤ n) (hj : j ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) :
    Budget.Best hi hj p q ↔ Criterion n (min i j) p q :=
  (Budget.best_iff_smaller_best hi hj p q).trans (exact_region _ hp hq)

theorem distributed_existence (hi : i ≤ n) (hj : j ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) :
    (∃ (A : Sketch n i) (B : Sketch n j), Budget.GreatestPair p q A B) ↔
      Criterion n (min i j) p q ∨ p = 0 ∨ p = 1 ∨ q = 0 ∨ q = 1 := by
  by_cases he : p = q
  · subst q
    have hb := (Budget.best_iff_smaller_best hi hj p p).mpr (same_law _ hp)
    exact iff_of_true ⟨truncation hi, truncation hj, hb⟩ (.inl ((distributed_region hi hj hp hp).mp hb))
  rw [Budget.finite_criterion hi hj hp hq he, distributed_region hi hj hp hq]

/-- Both parties send just the common prefix, against all exact-budget competitors. -/
theorem common_prefix_region (hi : i ≤ n) (hj : j ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) :
    Budget.BeatsPairs p q n i j (experiment (truncation ((min_le_left i j).trans hi))
      (truncation ((min_le_left i j).trans hi))) ↔ Criterion n (min i j) p q :=
  (Budget.common_prefix_iff_greatest_noise hi hj p q).trans
    ((Budget.best_iff_greatest_noise hi hj p q).symm.trans (distributed_region hi hj hp hq))

/-- A single extra coordinate already tests the complete compressed region. -/
theorem one_extra_iff (h : k < n) (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    Best h.le p q ↔ Best (Nat.le_succ k) p q := by
  rw [exact_region _ hp hq, exact_region _ hp hq]
  simp only [Criterion, not_le.mpr h, not_le.mpr (Nat.lt_succ_self k), false_or]

end SketchRegion
