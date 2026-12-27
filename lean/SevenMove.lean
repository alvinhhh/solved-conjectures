import SevenClock

/-! A polynomial supersolution for moving probability between two atoms. -/

namespace SevenCoupons
noncomputable section
open Finset

def Best (R : Value) : Prop :=
  ∀ (p : Law) (U : Value), Distribution p → U ∅ = 0 →
    (∀ s, indicator s ≤ loss p U s) → R univ ≤ U univ

def moved (p : Law) (x y : Triple) (a : ℝ) : Law :=
  fun z => p z + a * (mass x z - mass y z)

def swing (V : Value) (x y : Triple) : Value :=
  fun s => V (s ∩ x.val) - V (s ∩ y.val)

def upperTrial (R G : Value) (x y : Triple) (a : ℝ) : Value :=
  fun s => R s + a * swing G x y s + (24*a^2) * R s

theorem moved_valid (p : Law) (h : Distribution p) (x y : Triple) (a : ℝ)
    (ha : 0 ≤ a) (hy : a ≤ p y) : Distribution (moved p x y a) := by
  constructor
  · intro z
    by_cases e : y = z
    · subst z
      by_cases f : x = y
      · simpa [moved,f] using h.nonneg y
      · simp only [moved,mass,ite_eq_right f,ite_true]
        linarith
    · have hx : 0 ≤ mass x z := by unfold mass; split <;> norm_num
      have hz : mass y z = 0 := ite_eq_right e
      rw [moved,hz,sub_zero]
      exact add_nonneg (h.nonneg _) (mul_nonneg ha hx)
  · unfold moved
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib,h.total]
    simp [mass]

theorem loss_moved (p : Law) (V : Value) (x y : Triple) (a : ℝ) (s : Region) :
    loss (moved p x y a) V s = loss p V s - a * swing V x y s := by
  have he (z : Triple) : ∑ t : Triple, mass z t * V (s ∩ t.val) = V (s ∩ z.val) := by
    simp [mass,ite_mul]
  unfold loss transit avg moved swing
  simp only [add_mul,mul_assoc,sum_add_distrib, ← mul_sum,sub_mul,sum_sub_distrib]
  rw [he,he]
  ring

theorem loss_swing (p : Law) (R G : Value) (g : Second p R G) (x y : Triple) (s : Region) :
    loss p (swing G x y) s = swing R x y s := by
  change loss p (fun u => restrictV G x.val u - restrictV G y.val u) s = _
  rw [loss_sub,loss_restrict,loss_restrict,g.recurs,g.recurs]
  rfl

theorem trial_formula (p : Law) (R G : Value) (h : Clock p R) (g : Second p R G)
    (x y : Triple) (a : ℝ) (s : Region) :
    loss (moved p x y a) (upperTrial R G x y a) s =
      indicator s + a^2 * (24*indicator s - swing (swing G x y) x y s -
        24*a*swing R x y s) := by
  unfold upperTrial
  rw [loss_add,loss_add,loss_mul,loss_mul,loss_moved,loss_moved,h.recurs,loss_swing _ _ _ g]
  ring

theorem trial_feasible (p : Law) (R G : Value) (h : Clock p R) (g : Second p R G)
    (hr : R univ ≤ 297/100) (x y : Triple) (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1/12)
    (s : Region) : indicator s ≤ loss (moved p x y a) (upperTrial R G x y a) s := by
  rw [trial_formula _ _ _ h g]
  by_cases he : s = ∅
  · simp [he,swing,indicator_zero]
  rw [indicator_one s he]
  have hm : swing R x y s ≤ 3 :=
    sub_le_self _ (clock_nonneg p R h (s ∩ y.val)) |>.trans (clock_range p R h hr _).2
  have hg : ∀ t, -9 ≤ swing G x y t ∧ swing G x y t ≤ 9 := by
    intro t
    have ht := second_range p R G h g hr (t ∩ x.val)
    have hu := second_range p R G h g hr (t ∩ y.val)
    unfold swing
    constructor <;> linarith
  have hz : swing (swing G x y) x y s ≤ 18 := by
    rw [swing]
    linarith only [(hg (s ∩ x.val)).2,(hg (s ∩ y.val)).1]
  apply le_add_of_nonneg_right
  apply mul_nonneg (sq_nonneg _)
  linarith only [hz,hb,mul_le_mul_of_nonneg_left hm ha]

theorem first_order (p : Law) (R G : Value) (h : Clock p R) (g : Second p R G)
    (hr : R univ ≤ 297/100) (hbest : Best R)
    (x y : Triple) (hy : 0 < p y) : G y.val ≤ G x.val := by
  by_contra! he
  let a := min (p y) (min (1/12) ((G y.val - G x.val)/144))
  have ha : 0 < a := lt_min hy (lt_min (by norm_num) (div_pos (sub_pos.mpr he) (by norm_num)))
  have hb : a ≤ p y := min_le_left _ _
  have hc : a ≤ 1/12 := (min_le_right _ _).trans (min_le_left _ _)
  have hd : a ≤ (G y.val-G x.val)/144 := (min_le_right _ _).trans (min_le_right _ _)
  have hu := hbest _ (upperTrial R G x y a) (moved_valid p h.valid x y a ha.le hb)
    (by simp [upperTrial,swing,h.empty]) (trial_feasible p R G h g hr x y a ha.le hc)
  simp only [upperTrial,swing,univ_inter] at hu
  have hn : G x.val - G y.val + 24*a*R univ < 0 := by
    linarith only [he,hd,mul_le_mul_of_nonneg_left hr ha.le]
  linarith only [mul_neg_of_pos_of_neg ha hn, hu]

theorem active_bound (p : Law) (R G : Value) (h : Clock p R) (g : Second p R G)
    (hr : R univ ≤ 297/100) (hbest : Best R) (y : Triple) (hy : 0 < p y) :
    G y.val ≤ rate scaleFloor := by
  obtain ⟨x,_,hx⟩ := cheap_triple p R h hr
  refine (first_order p R G h g hr hbest x y hy).trans ((second_upper p R G h g x.val).trans ?_)
  have ht : rate scaleFloor = (197/100:ℝ)^2 := by norm_num [rate,scaleFloor]
  rw [ht]
  exact pow_le_pow_left₀ (clock_nonneg p R h _) hx 2

end
end SevenCoupons
