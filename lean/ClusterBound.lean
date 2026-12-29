import ClusterKernel

/-! An explicit lower bound on the proposed distributions. -/
namespace Cluster
noncomputable section

def target (k : ℕ) := (k+1 : ℝ) * H k + 1
def P (k : ℕ) (r : ℝ) := (k + r) * delay r 1 k
def L (k : ℕ) (r : ℝ) := (r-1) * H k + P k r - 1
def U (k : ℕ) (r : ℝ) := 2 * k * r^3 / ((3 * k + r)*(3 * k + 2*r))

variable {k : ℕ} {r : ℝ}

theorem P_zero (hr : 0 < r) : P 0 r = 1 := by
  simp [P, delay, hr.ne']

theorem P_succ (hr : 0 < r) (k : ℕ) :
    P (k+1) r = (k+1 : ℝ)*P k r/(k+r) := by
  rw [P, delay, Nat.cast_succ, P]
  field_simp
  ring

theorem P_high (hr : 1 ≤ r) (k : ℕ) : P k r ≤ 1 := by
  have hr' : 0 < r := by linarith
  induction k with
  | zero => exact (P_zero hr').le
  | succ k ih =>
    rw [P_succ hr', div_le_iff₀ (by positivity)]
    linarith only [hr, mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (k:ℝ)+1)]

theorem P_low (hr : 0 < r) (hu : r ≤ 1) (k : ℕ) : 1 ≤ P k r := by
  induction k with
  | zero => exact (P_zero hr).ge
  | succ k ih =>
    rw [P_succ hr, le_div_iff₀ (by positivity)]
    linarith only [hu, mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (k:ℝ)+1)]

theorem L_inc (hr : 0 < r) (k : ℕ) : L k r ≤ L (k+1) r := by
  have he : L (k+1) r - L k r = (r-1) * (1 - P (k+1) r) / ((k:ℝ)+1) := by
    unfold L
    rw [H, P_succ hr]
    field_simp
    ring
  rw [← sub_nonneg, he]
  apply div_nonneg _ (by positivity)
  rcases le_total 1 r with h|h
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (P_high h _))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (P_low hr h _))

theorem L_two (hr : 0 < r) :
    L 2 r = (r-1)^2*(3*r+4)/(2*r*(r+1)) := by
  unfold L
  norm_num [P_succ hr, P_zero hr, H]
  field_simp
  ring

theorem L_two_le (hk : 2 ≤ k) (hr : 0 < r) : L 2 r ≤ L k r := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (L_inc hr n)

theorem U_two (hr : 0 < r) : U 2 r = 2*r^3/((r+3)*(r+6)) := by
  unfold U
  norm_num
  field_simp
  ring

theorem U_le_two (hk : 2 ≤ k) (hr : 0 < r) (hu : r ≤ 4) : U k r ≤ U 2 r := by
  have hx : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hq : 0 ≤ 9*(k:ℝ)-r^2 := by nlinarith
  rw [U_two hr, U, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (by positivity : 0 ≤ 2*r^3) (mul_nonneg (sub_nonneg.mpr hx) hq)]

theorem loss_small (hr : 0 < r) (hu : r ≤ 1) : U 2 r < L 2 r + 1/10 := by
  have h : U 2 r ≤ 1/14 := by
    rw [U_two hr, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (by positivity : 0 ≤ 28*r^2+27*r+18)]
  have hh : 0 ≤ L 2 r := by rw [L_two hr]; positivity
  linarith

theorem quintic (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 3) :
    0 < 16-74*t+723*t^2+539*t^3+(81-5*t)*t^4 := by
  have h : 0 < 81-5*t := by linarith
  rw [show 16-74*t+723*t^2+539*t^3+(81-5*t)*t^4 =
    (37*t-2)^2/2 + 77*t^2/2 + 14 + 539*t^3 + (81-5*t)*t^4 by ring]
  positivity

theorem loss_middle (hr : 1 ≤ r) (hu : r ≤ 4) : U 2 r < L 2 r + 1/10 := by
  have hp : 0 < r := by linarith
  have he : 10*r*(r+1)*(r+3)*(r+6)*(L 2 r+1/10-U 2 r) =
      16-74*(r-1)+723*(r-1)^2+539*(r-1)^3+(81-5*(r-1))*(r-1)^4 := by
    rw [L_two hp, U_two hp]
    field_simp
    ring
  have h := quintic (r-1) (by linarith) (by linarith)
  rw [← he] at h
  exact sub_pos.mp (pos_of_mul_pos_right h (by positivity))

theorem loss_bound (hk : 2 ≤ k) (hr : 0 < r) (hu : r ≤ 4) :
    U k r < L k r + 1/10 := by
  have h : U 2 r < L 2 r + 1/10 := by
    rcases le_total r 1 with h|h
    · exact loss_small hr h
    · exact loss_middle h hu
  exact (U_le_two hk hr hu).trans_lt (h.trans_le (add_le_add_left (L_two_le hk hr) _))

theorem saving_eq (hk : 2 ≤ k) (hr : 0 < r) {b a : ℝ} (hb : 0 < b)
    (ht : b * (k + r) = 1) (hs : 3 * k * a = b * r) :
    k * delay b a 3 = U k r := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have he : a = b*r/(3*k) := (eq_div_iff (by positivity)).mpr (by linarith only [hs])
  rw [he]
  have hid : (k:ℝ)*delay b (b*r/(3*k)) 3 =
      2*k*r^3/((b*(k+r))*(3*k+r)*(3*k+2*r)) := by
    norm_num [delay]
    field_simp
  rw [hid, ht, one_mul, U]

theorem baseline_eq {b : ℝ} (hb : 0 < b) (hr : 0 < r) (ht : b * (k + r) = 1) :
    H k / b + delay (b*r) b k = target k + L k r := by
  rw [delay_scale hb hr, ← add_div, div_eq_iff hb.ne']
  unfold target L P
  linarith only [congrArg (fun z : ℝ => z * (H k + delay r 1 k)) ht]

theorem moderate_bound (hk : 2 ≤ k) {b a : ℝ} (hb : 0 < b) (hq : 0 < 3*k*a)
    (ht : k*b + 3*k*a = 1) (hu : 3*k*a ≤ 4*b) :
    target k - 1/10 < H k / b + delay (3*k*a) b k - k * delay b a 3 := by
  let r := 3*k*a/b
  have hr : 0 < r := div_pos hq hb
  have hl : r ≤ 4 := (div_le_iff₀ hb).mpr hu
  have hs : 3*k*a = b*r := by unfold r; field_simp
  have hp : b * (k + r) = 1 := by linarith only [hs,ht]
  rw [saving_eq hk hr hb hp hs, hs, baseline_eq hb hr hp]
  linarith only [loss_bound hk hr hl]

theorem large_bound (hk : 2 ≤ k) {b a : ℝ} (hc : 0 < b+a)
    (ht : k*b + 3*k*a = 1) (hu : 4*b < 3*k*a) :
    target k - 1/10 < H k / (b+a) := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hh : 0 < H k := by linarith [H_two_le hk]
  have he : (b+a) * (3*k*(k+4 : ℝ)) < 3*k+4 := by
    have h := congrArg (fun z : ℝ => (3*k+4)*z) ht
    linarith only [h, mul_pos hp (sub_pos.mpr hu)]
  calc
    _ ≤ H k * (3*k*(k+4 : ℝ)) / (3*k+4) := by
      rw [le_div_iff₀ (by positivity)]
      unfold target
      linarith only [hk', mul_nonneg (show 0 ≤ 5*(k:ℝ)-4 by linarith)
        (sub_nonneg.mpr (H_two_le hk))]
    _ < _ := by
      rw [div_lt_div_iff₀ (by positivity) hc]
      linarith only [mul_lt_mul_of_pos_left he hh]

end
end Cluster
