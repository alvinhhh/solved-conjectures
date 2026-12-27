import SevenAnswer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A rational chord for the derivative test with three omitted points. -/
namespace SevenCoupons
noncomputable section

def scaleFloor : ℝ := 100/197
def endpoint (u : ℝ) : ℝ := 4001/1000 - 2 * scaleFloor - 4*u
def rate (u : ℝ) : ℝ := 1 / u^2

theorem floor_pos : 0 < scaleFloor := by norm_num [scaleFloor]

theorem endpoint_bounds (u : ℝ) (hl : scaleFloor ≤ u) (hu : u ≤ 4/7) :
    u < endpoint u ∧ endpoint u < 1 ∧ u * endpoint u ≤ scaleFloor := by
  unfold endpoint scaleFloor at *
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith only [hl, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hl)]

theorem rate_tangent (x c : ℝ) (hx : 0 < x) (hc : 0 < c) :
    (3*c-2*x)/c^3 ≤ rate x := by
  unfold rate
  rw [div_le_div_iff₀ (pow_pos hc _) (pow_pos hx _)]
  nlinarith only [mul_nonneg (sq_nonneg (c-x)) (show 0 ≤ c+2*x by linarith)]

theorem endpoint_rate (u : ℝ) (hl : scaleFloor ≤ u) (hu : u ≤ 4/7) :
    rate scaleFloor - rate u + 1 ≤ rate (endpoint u) := by
  have hp := floor_pos.trans_le hl
  have hq := hp.trans (endpoint_bounds u hl hu).1
  have h₁ := rate_tangent u (107/200) hp (by norm_num)
  have h₂ := rate_tangent (endpoint u) (17/20) hq (by norm_num)
  change 1 / scaleFloor ^ 2 - rate u + 1 ≤ _
  unfold endpoint scaleFloor at *
  norm_num at h₁ h₂ ⊢
  linarith

theorem rate_mul (x : ℝ) (hx : 0 < x) : x^2 * rate x = 1 := by
  unfold rate
  field_simp

theorem rate_anti (x y : ℝ) (hx : 0 < x) (h : x ≤ y) : rate y ≤ rate x :=
  one_div_le_one_div_of_le (pow_pos hx _) (by nlinarith)

theorem rate_test (x z L : ℝ) (hz : 0 < z)
    (h : rate z ≤ L + rate x) : 1 ≤ L * z^2 + (z/x)^2 := by
  have h₁ := mul_le_mul_of_nonneg_left h (sq_nonneg z)
  rw [rate_mul z hz, mul_add, mul_comm (z^2) L] at h₁
  simpa only [rate, div_pow, ← mul_div_assoc, mul_one] using h₁

theorem chord_square (t x y : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (t*x + (1-t)*y)^2 ≤ t*x^2 + (1-t)*y^2 := by
  nlinarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg (x-y))]

theorem chord_ratio (t u a b : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hu₀ : 0 < u) (hu₁ : u ≤ 1) (h : u*b ≤ a) :
    (t*a+(1-t)*b) / (t*u+(1-t)) ≤ t*(a/u) + (1-t)*b := by
  have hden : 0 < t*u+(1-t) := by
    rcases eq_or_lt_of_le ht with h|h
    · rw [← h]; norm_num
    · exact add_pos_of_pos_of_nonneg (mul_pos h hu₀) (sub_nonneg.mpr hu)
  rw [div_le_iff₀ hden]
  have hx : (a/u) * u = a := div_mul_cancel₀ _ hu₀.ne'
  have hy : b ≤ a/u := (le_div_iff₀ hu₀).mpr (by rwa [mul_comm])
  have hh := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu))
    (mul_nonneg (sub_nonneg.mpr hu₁) (sub_nonneg.mpr hy))
  nlinarith only [hh, congrArg (fun z => t*z) hx]

theorem bound_mix (u t : ℝ) (hl : scaleFloor ≤ u) (hu : u ≤ 4/7)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let d := t * scaleFloor + (1-t) * endpoint u
    let x := t*u + (1-t)
    (rate scaleFloor - rate u) * d^2 + (d/x)^2 ≤ 1 := by
  intro d x
  have ha := floor_pos
  have hp := ha.trans_le hl
  have he := endpoint_bounds u hl hu
  have hv := hp.trans he.1
  have hu' : u ≤ 1 := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (chord_square t scaleFloor (endpoint u) ht ht')
    (sub_nonneg.mpr (rate_anti _ _ ha hl))
  have h₂ : (d/x)^2 ≤ t*(scaleFloor/u)^2 + (1-t)*(endpoint u)^2 := by
    have hratio : d/x ≤ t*(scaleFloor/u) + (1-t)*endpoint u :=
      chord_ratio t u _ _ ht ht' hp hu' he.2.2
    have hd : 0 ≤ d/x := by
      have he' : 0 ≤ 1-t := sub_nonneg.mpr ht'
      unfold d x
      positivity
    exact (pow_le_pow_left₀ hd hratio 2).trans (chord_square _ _ _ ht ht')
  have he₁ : (rate scaleFloor-rate u)*scaleFloor^2 + (scaleFloor/u)^2 = 1 := by
    rw [sub_mul, mul_comm (rate scaleFloor), rate_mul _ ha, div_pow]
    unfold rate
    ring
  have he₂ : (rate scaleFloor-rate u)*(endpoint u)^2 + (endpoint u)^2 ≤ 1 := by
    have he₀ := mul_le_mul_of_nonneg_right (endpoint_rate u hl hu) (sq_nonneg (endpoint u))
    rw [mul_comm (rate _), rate_mul _ hv] at he₀
    linarith
  change (rate scaleFloor-rate u)*d^2 ≤ _ at h₁
  linarith only [h₁,h₂, congrArg (fun z => t*z) he₁,
    mul_le_mul_of_nonneg_left he₂ (sub_nonneg.mpr ht')]

theorem slope_bound (m p q : ℝ) (hm : 3/7 ≤ m) (hm' : scaleFloor ≤ 1-m)
    (hq : 0 ≤ q) (hqm : q ≤ m) (hp : p < 1)
    (hg : rate (1-m)+rate (1-p)-rate (1-q) ≤ rate scaleFloor) :
    endpoint (1-m) - (endpoint (1-m) - scaleFloor)/m*q ≤ 1-p := by
  have hm₀ : 0 < m := by linarith
  have ht := div_nonneg hq hm₀.le
  have ht' := (div_le_one hm₀).mpr hqm
  have hb := bound_mix (1-m) (q/m) hm' (by linarith) ht ht'
  dsimp only at hb
  have he : q/m*(1-m)+(1-q/m) = 1-q := by field_simp; ring
  have he' : q/m*scaleFloor+(1-q/m)*endpoint (1-m) =
      endpoint (1-m) - (endpoint (1-m)-scaleFloor)/m*q := by ring
  rw [he,he'] at hb
  have hm₁ := floor_pos.trans_le hm'
  have ht₀ := rate_test (1-q) (1-p) (rate scaleFloor-rate (1-m))
    (by linarith) (by linarith)
  have hL := sub_nonneg.mpr (rate_anti _ _ floor_pos hm')
  let d := endpoint (1-m) - (endpoint (1-m)-scaleFloor)/m*q
  by_contra! h
  have hi : (rate scaleFloor-rate (1-m))*(1-p)^2 ≤
      (rate scaleFloor-rate (1-m))*d^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h.le 2) hL
  have hj : ((1-p)/(1-q))^2 < (d/(1-q))^2 := by
    have hq' : 0 < 1-q := by linarith
    exact pow_lt_pow_left₀ (div_lt_div_of_pos_right h hq')
      (div_nonneg (by linarith) hq'.le) (by decide)
  exact (not_lt_of_ge ht₀) ((add_lt_add_of_le_of_lt hi hj).trans_le hb)

open Finset

def partners (q : Point → ℝ) : Finset Point := univ.filter (fun j => 0 < q j)

theorem partner_limit (m : ℝ) (p q : Point → ℝ)
    (hm : 3/7 ≤ m) (hl : scaleFloor ≤ 1-m)
    (hp : ∀ j, p j ≤ m) (hq : ∀ j, 0 ≤ q j ∧ q j ≤ m)
    (hpt : ∑ j, p j = 3) (hqt : ∑ j, q j = 2*m)
    (hg : ∀ j, 0 < q j →
       rate (1-m)+rate (1-p j)-rate (1-q j) ≤ rate scaleFloor) :
    (partners q).card ≤ 2 := by
  let u := 1-m
  let v := endpoint u
  let a := (v-scaleFloor)/m
  have hv : u < v := (endpoint_bounds u hl (by dsimp [u]; linarith)).1
  have hm₀ : 0 < m := by linarith
  have hm₁ : m < 1 := by linarith [floor_pos]
  have hs : ∀ j, u + (if 0 < q j then v-u else 0) - a*q j ≤ 1-p j := by
    intro j
    by_cases h : 0 < q j
    · rw [ite_eq_left h, add_comm u, sub_add_cancel]
      exact slope_bound m _ _ hm hl h.le (hq j).2 ((hp j).trans_lt hm₁) (hg j h)
    · rw [ite_eq_right h, le_antisymm (le_of_not_gt h) (hq j).1, mul_zero, add_zero, sub_zero]
      exact sub_le_sub_left (hp j) _
  have hh := sum_le_sum (s := (univ : Finset Point)) (fun j _ => hs j)
  have ht : (∑ j, (1 - p j)) = 4 := by
    rw [sum_sub_distrib, sum_const, all_seven, hpt]
    norm_num
  rw [ht, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_filter,
    hqt, sum_const, sum_const, all_seven] at hh
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hh
  have ha : a*(2*m) = 2*(v-scaleFloor) := by
    dsimp only [a]
    field_simp
  rw [ha] at hh
  by_contra! h
  have hk : (3:ℝ) ≤ (partners q).card := by exact_mod_cast (show 3 ≤ _ from h)
  have hmul := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hv.le)
  unfold partners at hmul
  have he : v + 4*u + 2*scaleFloor = 4001/1000 := by
    dsimp [v, endpoint]
    ring
  linarith only [hh,hmul,he]

end
end SevenCoupons
