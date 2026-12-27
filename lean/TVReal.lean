import TVSlack
import Mathlib.Tactic.FieldSimp

/-!
# The real optimum and the reduced denominators

The quota of one is in translated coordinates. To undo the translation add
the score of (p-1, b-1, ell). The weights need no change of coordinates.
-/

namespace ThreeVote.Family

noncomputable def frac (d m : ℤ) : ℝ := (m : ℝ) / d

variable {d : ℤ}

theorem fits_real (hd : 2 ≤ d) :
    fits d (frac d (b d * a d)) (frac d (p d * a d)) (frac d (p d * b d)) 1 := by
  intro x y z h
  have hpos : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have eq : frac d (b d * a d) * x + frac d (p d * a d) * y +
      frac d (p d * b d) * z = (score d x y z : ℝ) / d := by
    unfold frac score
    push_cast
    ring
  rw [eq]
  constructor
  · intro hi
    rw [le_div_iff₀ hpos, one_mul]
    exact_mod_cast hi
  · intro lo
    rw [div_le_iff₀ hpos, sub_self, zero_mul]
    exact_mod_cast (score_gap hd h).resolve_right (not_le.mpr lo)

theorem least_real (hd : 2 ≤ d) {u v w q : ℝ} (hf : fits d u v w q) :
    frac d (b d * a d) ≤ u ∧ frac d (p d * a d) ≤ v ∧ frac d (p d * b d) ≤ w ∧
    1 ≤ q ∧ (frac d (b d * a d) = u → frac d (p d * a d) = v →
      frac d (p d * b d) = w → q = 1) := by
  obtain ⟨q₀,h₁,h₂,h₃⟩ := tests hd hf
  let r := (1-(p d : ℝ))*u + v + f d*w - 1
  let s := u + (1-(b d : ℝ))*v + f d*w - 1
  let t := u + v - ell d*w - 1
  have hr : 0 ≤ r := by unfold r; linarith only [q₀,h₁]
  have hs : 0 ≤ s := by unfold s; linarith only [q₀,h₂]
  have ht : 0 ≤ t := by unfold t; linarith only [q₀,h₃]
  obtain ⟨e₁,e₂,e₃⟩ := slack_expansion d u v w r s t rfl rfl rfl
  obtain ⟨hl,hm,_,hj,_,_⟩ := column_bounds hd
  obtain ⟨hp,hb,ha,_,hf'⟩ := parameters hd
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ap : (0:ℝ) < a d := by exact_mod_cast (show 0 < a d by omega)
  have bp : (0:ℝ) < b d := by exact_mod_cast (show 0 < b d by omega)
  have pp : (0:ℝ) < p d := by exact_mod_cast (show 0 < p d by omega)
  have fp : (0:ℝ) < f d := by exact_mod_cast (show 0 < f d by omega)
  have lp : (0:ℝ) < left d := by exact_mod_cast (show 0 < left d by omega)
  have mp : (0:ℝ) < middle d := by exact_mod_cast hm
  have jp : (0:ℝ) < right d := by exact_mod_cast (show 0 < right d by omega)
  refine ⟨?_,?_,?_,q₀,?_⟩
  · rw [frac, div_le_iff₀ dp, mul_comm u, e₁, Int.cast_mul]
    exact le_trans (le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right (by positivity))
  · rw [frac, div_le_iff₀ dp, mul_comm v, e₂, Int.cast_mul]
    exact le_trans (le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right (by positivity))
  · rw [frac, div_le_iff₀ dp, mul_comm w, e₃, Int.cast_mul]
    exact le_trans (le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right (by positivity))
  · rintro rfl rfl rfl
    apply le_antisymm _ q₀
    apply h₃.trans
    have eq := (score_tight d).2.2.1
    have eq' : (b d : ℝ)*a d + (p d : ℝ)*a d - (p d : ℝ)*b d*ell d = d := by
      unfold score at eq
      rw [mul_one, mul_one, mul_neg, ← sub_eq_add_neg] at eq
      exact_mod_cast eq
    unfold frac
    push_cast
    field_simp
    linarith only [eq']

private theorem cancels (hd : 2 ≤ d) (c m r : ℤ) (hm : d ∣ m-r) :
    (∃ k : ℤ, (c : ℝ) * frac d m = (k : ℝ)) ↔ d ∣ c*r := by
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have diff : d ∣ c*m - c*r := by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right hm c
  unfold frac
  simp_rw [← mul_div_assoc, div_eq_iff dp.ne']
  constructor
  · rintro ⟨k,hk⟩
    have prod : c*m = k*d := by exact_mod_cast hk
    have dv : d ∣ c*m := ⟨k, by rw [prod, mul_comm]⟩
    simpa only [sub_sub_cancel] using dvd_sub dv diff
  · intro h
    have dv := dvd_add diff h
    rw [sub_add_cancel] at dv
    obtain ⟨k,hk⟩ := dv
    refine ⟨k,?_⟩
    rw [mul_comm (k : ℝ)]
    exact_mod_cast hk

/-- A common integral rescaling of any single optimum weight must be
divisible by d. For the original quota precisely d ∣ 2c is required. -/
theorem reduced (hd : 2 ≤ d) (c : ℤ) :
    ((∃ k : ℤ, (c : ℝ) * frac d (b d * a d) = (k : ℝ)) ↔ d ∣ c) ∧
    ((∃ k : ℤ, (c : ℝ) * frac d (p d * a d) = (k : ℝ)) ↔ d ∣ c) ∧
    ((∃ k : ℤ, (c : ℝ) * frac d (p d * b d) = (k : ℝ)) ↔ d ∣ c) ∧
    ((∃ k : ℤ, (c : ℝ) * frac d (2 * p d * b d * a d) = (k : ℝ)) ↔ d ∣ 2*c) := by
  have m₁ : d ∣ b d * a d - 1 := by
    refine ⟨p d * a d - ell d,?_⟩
    unfold ell a b p
    ring
  have m₂ : d ∣ p d * a d - (-1) := by
    refine ⟨p d * ell d - 1,?_⟩
    unfold ell a b p
    ring
  have m₃ : d ∣ p d * b d - (-1) := by
    refine ⟨p d ^ 2 - 1,?_⟩
    unfold b p
    ring
  have mq : d ∣ 2 * p d * b d * a d - 2 := by
    refine ⟨2 * (p d * (p d * a d - ell d) + 1),?_⟩
    unfold ell a b p
    ring
  exact ⟨by simpa using cancels hd c _ _ m₁, by simpa using cancels hd c _ _ m₂,
    by simpa using cancels hd c _ _ m₃, by simpa [mul_comm c] using cancels hd c _ _ mq⟩

theorem original_quota (hd : 2 ≤ d) :
    1 + frac d (score d (p d - 1) (b d - 1) (ell d)) =
      frac d (2 * p d * b d * a d) := by
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [← (score_tight d).2.2.2]
  unfold frac
  rw [Int.cast_add, add_div, div_self dp.ne', add_comm]

end ThreeVote.Family

#print axioms ThreeVote.Family.fits_real
#print axioms ThreeVote.Family.least_real
#print axioms ThreeVote.Family.reduced
#print axioms ThreeVote.Family.original_quota
