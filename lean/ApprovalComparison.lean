import ApprovalSimplex

namespace ApprovalBound
open Finset
noncomputable section

variable {I C : Type} [Fintype I] [Fintype C]

/-- An elementary scalar form of the convexity of reciprocal prices. -/
private theorem ratio_convex {u x y a b : ℝ} (hu : 0 ≤ u) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    u/(a*x+b*y) ≤ a*(u/x)+b*(u/y) := by
  have hp : 0 < a*x+b*y := by
    rcases ha.eq_or_lt with he | he
    · rw [← he, zero_add] at hab
      simpa [← he, hab] using hy
    exact add_pos_of_pos_of_nonneg (mul_pos he hx) (mul_nonneg hb hy.le)
  have h :
      (a*(u/x)+b*(u/y))*(a*x+b*y) =
        u*(a+b)^2 + u*a*b*(x-y)^2/(x*y) := by
    field_simp
    ring
  rw [div_le_iff₀ hp, h, hab, one_pow, mul_one]
  exact le_add_of_nonneg_right (by positivity)

variable (A : I → Finset C) (μ : Masses I)

/-- Compare the ratios for a common lower bound and for each voter separately. -/
def comparison (y x : Choice C) :=
  (1-delta)*x.2/y.2 + ∑ i, delta*μ.val i * utility A x.1 i / utility A y.1 i

omit [Fintype I] in
theorem approval_pos {d : ℝ} (hd : 0 < d) {x : Choice C} (hx : x ∈ domain A d)
    (i : I) : 0 < utility A x.1 i :=
  (hd.trans_le hx.2.1).trans_le (hx.2.2 i)

private theorem comparison_left {d : ℝ} (hd : 0 < d) (x : Choice C) :
    ContinuousOn (fun y => comparison A μ y x) (domain A d) := by
  refine ContinuousOn.add (continuousOn_const.div continuous_snd.continuousOn
    (fun _ h => (hd.trans_le h.2.1).ne')) ?_
  exact continuousOn_finsetSum _ fun i _ => continuousOn_const.div
    ((continuous_utility A i).comp continuous_fst).continuousOn
      (fun _ h => (approval_pos A hd h i).ne')

omit [Fintype C] in
private theorem comparison_right (y : Choice C) :
    Continuous fun x => comparison A μ y x := by
  exact Continuous.add ((continuous_const.mul continuous_snd).div_const _)
    (continuous_finsetSum _ fun i _ =>
      (continuous_const.mul ((continuous_utility A i).comp continuous_fst)).div_const _)

private theorem comparison_convex {d : ℝ} (hd : 0 < d) {x : Choice C}
    (hx : x ∈ domain A 0) :
    ConvexOn ℝ (domain A d) fun y => comparison A μ y x := by
  refine ⟨domain_convex A _, ?_⟩
  intro y hy z hz a b ha hb hab
  change comparison A μ (a • y + b • z) x ≤ a * comparison A μ y x + b * comparison A μ z x
  have h₀ := ratio_convex (mul_nonneg (show (0 : ℝ) ≤ 1-delta by norm_num [delta]) hx.2.1)
    (hd.trans_le hy.2.1) (hd.trans_le hz.2.1) ha hb hab
  have hi (i) := ratio_convex (mul_nonneg (mul_pos delta_pos (μ.pos i)).le
    (utility_nonneg A hx.1 i)) (approval_pos A hd hy i) (approval_pos A hd hz i) ha hb hab
  have hs := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  change (1-delta)*x.2/(a*y.2 + b*z.2) +
        (∑ i, delta*μ.val i * utility A x.1 i / utility A (a • y.1 + b • z.1) i) ≤
      a * comparison A μ y x + b * comparison A μ z x
  simp only [comparison, utility_mix]
  linarith only [h₀, hs]

private theorem comparison_concave (y : Choice C) :
    ConcaveOn ℝ (domain A 0) (comparison A μ y) := by
  refine ⟨domain_convex A _, ?_⟩
  intro x _ z _ a b _ _ _
  have hs :
      ∑ i, delta * μ.val i * utility A (a • x.1 + b • z.1) i / utility A y.1 i =
      a*(∑ i, delta * μ.val i * utility A x.1 i / utility A y.1 i) +
      b*(∑ i, delta * μ.val i * utility A z.1 i / utility A y.1 i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [utility_mix]; ring
  change a * comparison A μ y x + b * comparison A μ y z ≤
    (1-delta)*(a*x.2+b*z.2)/y.2 +
      ∑ i, delta * μ.val i * utility A (a • x.1 + b • z.1) i / utility A y.1 i
  rw [hs]
  unfold comparison
  exact le_of_eq (by ring)

private theorem comparison_self {d : ℝ} (hd : 0 < d) {x : Choice C}
    (hx : x ∈ domain A d) : comparison A μ x x = 1 := by
  have xp := hd.trans_le hx.2.1
  unfold comparison
  rw [mul_div_cancel_right₀ _ xp.ne']
  have hsum : ∑ i, delta * μ.val i * utility A x.1 i / utility A x.1 i = delta := by
    calc
      _ = ∑ i, delta * μ.val i :=
        sum_congr rfl fun i _ => mul_div_cancel_right₀ _ (approval_pos A hd hx i).ne'
      _ = _ := by rw [← mul_sum, μ.total, mul_one]
  rw [hsum, sub_add_cancel]

/-- Against a challenger outside the truncation, move halfway to the
uniform lottery. This leaves slack in the first comparison term. -/
private theorem comparison_reply {d : ℝ} (hd : 0 < d)
    {u : Choice C} (hu : u ∈ domain A (4*d)) {x : Choice C} (hx : x ∈ domain A 0) :
    ∃ y ∈ domain A d, comparison A μ y x ≤ 1 := by
  by_cases cut : d ≤ x.2
  · have good : x ∈ domain A d := ⟨hx.1, cut, hx.2.2⟩
    exact ⟨x, good, (comparison_self A μ hd good).le⟩
  let y := (1/2 : ℝ) • x + (1/2 : ℝ) • u
  have hu₀ : u ∈ domain A 0 :=
    ⟨hu.1, le_trans (by positivity) hu.2.1, hu.2.2⟩
  have hy₀ : y ∈ domain A 0 :=
    domain_convex A 0 hx hu₀ (show (0 : ℝ) ≤ 1/2 by norm_num)
      (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hlo : 2*d ≤ y.2 := by
    change 2*d ≤ 1/2 * x.2 + 1/2 * u.2
    linarith only [hx.2.1, hu.2.1]
  have hy : y ∈ domain A d := ⟨hy₀.1, by linarith only [hd,hlo], hy₀.2.2⟩
  refine ⟨y, hy, ?_⟩
  have head : (1-delta)*x.2/y.2 ≤ (1-delta)/2 := by
    rw [div_le_iff₀ (hd.trans_le hy.2.1)]
    unfold delta
    linarith only [hlo, cut]
  have bound (i : I) :
      delta*μ.val i * utility A x.1 i / utility A y.1 i ≤ 2*delta*μ.val i := by
    rw [div_le_iff₀ (approval_pos A hd hy i)]
    have pay : utility A x.1 i ≤ 2*utility A y.1 i := by
      change utility A x.1 i ≤ 2*utility A ((1/2 : ℝ) • x.1 + (1/2 : ℝ) • u.1) i
      rw [utility_mix]
      linarith only [utility_nonneg A hu.1 i]
    linarith only [mul_le_mul_of_nonneg_left pay (mul_pos delta_pos (μ.pos i)).le]
  have tail_bound := sum_le_sum (s := univ) fun i _ => bound i
  rw [← mul_sum, μ.total, mul_one] at tail_bound
  unfold comparison
  exact (add_le_add head tail_bound).trans (by norm_num [delta])

/-- A supporting lottery without taking derivatives or invoking smoothness
of the minimum utility. The challenger domain includes every lottery. -/
theorem exists_comparison [Nonempty I] (ha : ∀ i, (A i).Nonempty) :
    ∃ y ∈ domain A 0, 0 < y.2 ∧ ∀ x ∈ domain A 0, comparison A μ y x ≤ 1 := by
  obtain ⟨d, hd, u, hu⟩ := domain_positive A ha
  have ne : (domain A d).Nonempty := ⟨u, hu.1, by linarith only [hu.2.1,hd], hu.2.2⟩
  have ne' : (domain A 0).Nonempty :=
    ⟨u, hu.1, le_trans (by positivity) hu.2.1, hu.2.2⟩
  obtain ⟨y, hy, z, hz, hs⟩ := Sion.exists_isSaddlePointOn (f := comparison A μ)
    ne (domain_convex A d) (domain_compact A d)
    (fun x _ => (comparison_left A μ hd x).lowerSemicontinuousOn)
    (fun _ hx => (comparison_convex A μ hd hx).quasiconvexOn)
    (domain_convex A 0) ne' (domain_compact A 0)
    (fun z _ => (comparison_right A μ z).continuousOn.upperSemicontinuousOn)
    (fun z _ => (comparison_concave A μ z).quasiconcaveOn)
  obtain ⟨r, hr, hb⟩ := comparison_reply A μ hd hu hz
  have hp := hd.trans_le hy.2.1
  exact ⟨y, ⟨hy.1, hp.le, hy.2.2⟩, hp, fun x hx => (hs r hr x hx).trans hb⟩

end
end ApprovalBound
