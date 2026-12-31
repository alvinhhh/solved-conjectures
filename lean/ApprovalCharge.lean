import ApprovalPotential

namespace ApprovalBound

noncomputable section

variable {a e h f M m r j : ℝ}

/-- A step removes mass h, scaled coverage m and reciprocal coverage f
from the unrepresented population. -/
structure Flow (a r M h m f : ℝ) : Prop where
  nonneg : 0 ≤ h
  available : r+h ≤ 1
  coverage : 0 ≤ m
  reciprocal : 0 ≤ f
  cauchy : h^2 ≤ f*m
  mean : a*M ≤ h
  mass : 1-r ≤ M

private theorem square_charge {p D R : ℝ}
    (hf : 0 ≤ f) (hm : 0 ≤ m)
    (hsq : h^2 ≤ f*m) (hD : 0 ≤ D)
    (hk : p^2 ≤ 4*D*(81/170)) :
    p*R*h ≤ D*f + (81/170)*m*R^2 := by
  have hmixed : (p*R*h)^2 ≤ 4*(D*f)*((81/170)*m*R^2) := by
    have h1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg (p*R))
    have h2 := mul_le_mul_of_nonneg_right hk (mul_nonneg (sq_nonneg R) (mul_nonneg hf hm))
    linarith only [h1,h2]
  by_contra! bad
  have hx := mul_pos (sub_pos.mpr bad)
    (show 0 < p*R*h+(D*f + (81/170)*m*R^2) from
      add_pos_of_pos_of_nonneg ((by positivity : 0 ≤ D*f + (81/170)*m*R^2).trans_lt bad)
        (by positivity))
  linarith only [hx,hmixed,sq_nonneg (D*f - (81/170)*m*R^2)]

namespace Flow

theorem cover_price (b : Flow a r M h m f) :
    (zeta M-3/8)*h ≤ (20/81+delta)*f + (81/170)*(reserve M - reserve (M-m)) := by
  have hrate : zeta M - 3/8 ≤ 1 * rate M := by rw [one_mul]; exact le_max_left _ _
  apply (mul_le_mul_of_nonneg_right hrate b.nonneg).trans
  have step := reserve_step (sub_le_self M b.coverage)
  rw [sub_sub_cancel] at step
  have hq := square_charge (R := rate M) (p := 1) (D := 20/81+delta) b.reciprocal
    b.coverage b.cauchy (by norm_num [delta]) (by norm_num [delta])
  linarith only [hq,step]

theorem score_price (b : Flow a r M h m f) :
    (4/5*zeta M-3/8)*h ≤ (20/81)*f + (81/170)*(reserve M - reserve (M-m)) := by
  have hrate : 4/5*zeta M - 3/8 ≤ 17/25 * rate M := by
    have hz : zeta M - 3/8 ≤ rate M := le_max_left _ _
    linarith only [hz, zeta_le M]
  apply (mul_le_mul_of_nonneg_right hrate b.nonneg).trans
  have step := reserve_step (sub_le_self M b.coverage)
  rw [sub_sub_cancel] at step
  have hq := square_charge (R := rate M) (p := 17/25) (D := 20/81) b.reciprocal
    b.coverage b.cauchy (by norm_num) (by norm_num)
  linarith only [hq,step]

theorem cover_time (b : Flow a r M h m f) (e0 : 0 ≤ e)
    (r0 : 0 ≤ r) (j0 : 0 ≤ j) (active : r < j*h)
    (past : j*a ≤ (1+e)*r) : a ≤ (zeta M + e)*h := by
  have hj : 0 < j := lt_of_le_of_ne j0 (by
    intro eq
    rw [← eq,zero_mul] at active
    exact (not_lt_of_ge r0) active)
  by_cases small : M ≤ 1
  · rw [zeta, max_eq_right small, one_div_one]
    apply le_of_mul_le_mul_left _ hj
    linarith only [past,mul_lt_mul_of_pos_left active (show 0 < 1+e by linarith only [e0])]
  · have hp : 0 < M := zero_lt_one.trans (lt_of_not_ge small)
    rw [zeta,max_eq_left (le_of_not_ge small),add_mul,one_div,inv_mul_eq_div]
    exact ((le_div_iff₀ hp).mpr b.mean).trans (le_add_of_nonneg_right
      (mul_nonneg e0 b.nonneg))

theorem score_time (b : Flow a r M h m f) (a0 : 0 ≤ a) (r0 : 0 ≤ r) :
    a*(1-r) ≤ zeta M*h := by
  by_cases small : M ≤ 1
  · rw [zeta,max_eq_right small,one_div_one,one_mul]
    exact (mul_le_mul_of_nonneg_left b.mass a0).trans b.mean
  · have hp : 0 < M := zero_lt_one.trans (lt_of_not_ge small)
    rw [zeta,max_eq_left (le_of_not_ge small),one_div,inv_mul_eq_div]
    exact (mul_le_of_le_one_right a0 (sub_le_self _ r0)).trans ((le_div_iff₀ hp).mpr b.mean)

end Flow

/-- The total credit for score steps is at most 1/50. -/
def allowance (e : ℝ) := (max (1/5-e) 0)^2/2

theorem allowance_nonneg (e : ℝ) : 0 ≤ allowance e := by
  unfold allowance
  positivity

theorem allowance_step (a0 : 0 ≤ a) (e : ℝ) :
    a*max (1/5-(e+a)) 0 ≤ allowance e - allowance (e+a) := by
  by_cases h : 1/5-(e+a) ≤ 0
  · have hx : allowance (e+a) = 0 := by simp only [allowance, max_eq_right h]; norm_num
    rw [max_eq_right h,mul_zero,hx,sub_zero]
    exact allowance_nonneg _
  · have ho : 0 ≤ 1/5-e := by linarith only [h,a0]
    unfold allowance
    rw [max_eq_left (le_of_not_ge h),max_eq_left ho]
    linarith only [sq_nonneg a]

theorem Flow.score_cost (b : Flow a r M h m f) (ha : 0 ≤ a) (he : 0 ≤ e)
    (hr : 0 ≤ r) :
    a*(1-r) ≤ (4/5*zeta M+e+a)*h + (allowance e - allowance (e+a)) := by
  have hu := b.score_time ha hr
  have hm := hu.trans (mul_le_of_le_one_left b.nonneg (zeta_le M))
  have hz := mul_le_mul_of_nonneg_left hm (add_nonneg he ha)
  have clip : (1/5-(e+a))*(a*(1-r)) ≤ a*max (1/5-(e+a)) 0 := by
    have h1 : 0 ≤ 1-r := by linarith only [b.nonneg,b.available]
    have h2 := mul_le_of_le_one_right ha (sub_le_self (1 : ℝ) hr)
    have h3 := mul_le_mul (le_max_left (1/5-(e+a)) 0) h2
      (mul_nonneg ha h1) (le_max_right _ _)
    rwa [mul_comm a (max _ _)]
  linarith only [hu,hz,clip,allowance_step ha e]

end
end ApprovalBound
