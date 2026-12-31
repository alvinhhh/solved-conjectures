import ApprovalComparison
import ApprovalScores

namespace ApprovalBound
open Finset
noncomputable section

variable {I C : Type} [Fintype I] [Fintype C]
    (A : I → Finset C) (μ : Masses I) (y : Choice C)

/-- Distribute the budget of the common lower bound among the voters. -/
def mixPay (r : I → ℝ) (x : C → ℝ) :=
  (∑ i, r i * ((1-delta) * utility A x i / y.2)) +
  ∑ i, delta*μ.val i * utility A x i / utility A y.1 i

omit [Fintype C] in
private theorem mixPay_left (x : C → ℝ) :
    ConvexOn ℝ (lot I) fun r => mixPay A μ y r x := by
  refine ⟨convex_lot I, ?_⟩
  intro r _ t _ a b _ _ hab
  let g i := (1-delta)*utility A x i/y.2
  let z := ∑ i, delta*μ.val i * utility A x i / utility A y.1 i
  have hh : ∑ i, (a • r + b • t) i * g i =
      a*(∑ i, r i * g i) + b*(∑ i, t i * g i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  change (∑ i, (a • r + b • t) i * g i) + z ≤
    a*((∑ i, r i * g i)+z)+b*((∑ i, t i * g i)+z)
  rw [hh]
  have hz : a*z+b*z=z := by rw [← add_mul,hab,one_mul]
  linarith only [hz]

private theorem mixPay_right (r : I → ℝ) :
    ConcaveOn ℝ (lot C) (mixPay A μ y r) := by
  refine ⟨convex_lot C, ?_⟩
  intro x _ z _ a b _ _ _
  have he : ∀ v : C → ℝ, mixPay A μ y r v =
      ∑ i, (r i*((1-delta)*utility A v i/y.2) +
        delta*μ.val i * utility A v i/utility A y.1 i) := by
    intro v
    rw [mixPay, sum_add_distrib]
  simp only [smul_eq_mul, he]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by rw [utility_mix]; ring)

omit [Fintype C] in
private theorem mixPay_cont_right (r : I → ℝ) :
    Continuous (mixPay A μ y r) := by
  unfold mixPay
  exact (continuous_finsetSum _ fun i _ => continuous_const.mul
    ((continuous_const.mul (continuous_utility A i)).div_const _)).add
      (continuous_finsetSum _ fun i _ =>
        (continuous_const.mul (continuous_utility A i)).div_const _)

omit [Fintype C] in
private theorem mixPay_cont_left (x : C → ℝ) :
    Continuous fun r => mixPay A μ y r x := by
  unfold mixPay
  exact (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const).add
    continuous_const

theorem exists_mix [Nonempty I] (hy : y ∈ domain A 0)
    (h : ∀ x ∈ domain A 0, comparison A μ y x ≤ 1) :
    ∃ r ∈ lot I, ∀ x ∈ lot C, mixPay A μ y r x ≤ 1 := by
  classical
  obtain ⟨r, hr, x, hx, hs⟩ := Sion.exists_isSaddlePointOn (f := mixPay A μ y)
    (lot_nonempty I) (convex_lot I) (compact_lot I)
    (fun z _ => (mixPay_cont_left A μ y z).continuousOn.lowerSemicontinuousOn)
    (fun z _ => (mixPay_left A μ y z).quasiconvexOn)
    (convex_lot C) ⟨y.1,hy.1⟩ (compact_lot C)
    (fun t _ => (mixPay_cont_right A μ y t).continuousOn.upperSemicontinuousOn)
    (fun t _ => (mixPay_right A μ y t).quasiconcaveOn)
  obtain ⟨i, _, hi⟩ := exists_min_image univ (utility A x) univ_nonempty
  have hb := h (x,utility A x i) ⟨hx, utility_nonneg A hx i, fun j => hi j (mem_univ _)⟩
  refine ⟨r, hr, fun z hz => (hs _ (unitAt_mem i) z hz).trans ?_⟩
  simpa [mixPay, comparison, unitAt] using hb

def priceWeight (r : I → ℝ) (i : I) :=
  (1-delta)*r i / y.2 + delta*μ.val i / utility A y.1 i

theorem mix_as_score [DecidableEq C] (r : I → ℝ) (x : C → ℝ) :
    mixPay A μ y r x = ∑ c, x c * score A (priceWeight A μ y r) c := by
  rw [← swap_scores, mixPay, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold priceWeight; ring

theorem mix_lower (hy : y ∈ domain A 0) (hp : 0 < y.2)
    {r : I → ℝ} (hr : r ∈ lot I) : 1 ≤ mixPay A μ y r y.1 := by
  have hpos (i) : 0 < utility A y.1 i := hp.trans_le (hy.2.2 i)
  have reg : ∑ i, delta*μ.val i * utility A y.1 i / utility A y.1 i = delta := by
    calc
      _ = ∑ i, delta * μ.val i :=
        sum_congr rfl fun i _ => mul_div_cancel_right₀ _ (hpos i).ne'
      _ = _ := by rw [← mul_sum, μ.total, mul_one]
  have low : 1-delta ≤ ∑ i, r i * ((1-delta)*utility A y.1 i / y.2) := by
    calc
      _ = ∑ i, r i * (1-delta) := by rw [← sum_mul, hr.2, one_mul]
      _ ≤ _ := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hr.1 i)
        rw [le_div_iff₀ hp]
        exact mul_le_mul_of_nonneg_left (hy.2.2 i) (by norm_num [delta])
  rw [mixPay, reg]
  linarith only [low]

theorem valid_scores [DecidableEq C] (hy : y ∈ domain A 0) (hp : 0 < y.2)
    (r : I → ℝ) (hr : r ∈ lot I) (ok : ∀ x ∈ lot C, mixPay A μ y r x ≤ 1) :
    (∀ c, score A (priceWeight A μ y r) c ≤ 1) ∧
      ∀ c, 0 < y.1 c → score A (priceWeight A μ y r) c = 1 := by
  let σ := score A (priceWeight A μ y r)
  have bound (c : C) : σ c ≤ 1 := by
    have hu := ok _ (unitAt_mem c)
    rw [mix_as_score] at hu
    simpa [σ, unitAt] using hu
  refine ⟨bound, ?_⟩
  have hsum : ∑ c, y.1 c * σ c = 1 :=
    (mix_as_score A μ y r y.1).symm.trans
      (le_antisymm (ok _ hy.1) (mix_lower A μ y hy hp hr))
  have hz : ∑ c, y.1 c * (1-σ c) = 0 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hsum, hy.1.2, sub_self]
  have hnn (c) (_ : c ∈ (univ : Finset C)) :=
    mul_nonneg (hy.1.1 c) (sub_nonneg.mpr (bound c))
  intro c hc
  have hzero := (sum_eq_zero_iff_of_nonneg hnn).mp hz c (mem_univ c)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hc.ne')).symm

end
end ApprovalBound
