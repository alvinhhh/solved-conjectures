import IVDifferential
import IVCross
import IVMoment

namespace Inverse

theorem Event.range01 {q : ℝ → ℝ} (h : Event q) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    q t ∈ Set.Icc (0:ℝ) 1 := by
  induction h with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | one => exact ⟨zero_le_one, le_rfl⟩
  | split _ _ _ ha hb =>
    have hleft := sub_nonneg.mpr ht.2
    refine ⟨add_nonneg (mul_nonneg hleft ha.1) (mul_nonneg ht.1 hb.1), ?_⟩
    linarith only [mul_le_mul_of_nonneg_left ha.2 hleft,
      mul_le_mul_of_nonneg_left hb.2 ht.1]

/-- Complementing the output and all bits reverses the order of the two branches. -/
theorem Event.dual {q : ℝ → ℝ} (h : Event q) : Event (fun t => 1 - q (1-t)) := by
  induction h with
  | zero => simpa only [sub_zero] using Event.one
  | one => simpa only [sub_self] using Event.zero
  | @split a b _ _ hab ia ib =>
    have hrev : ∀ t ∈ Set.Icc (0:ℝ) 1, 1 - b (1-t) ≤ 1 - a (1-t) := by
      intro t ht
      exact sub_le_sub_left (hab (1-t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩) _
    convert Event.split ib ia hrev using 1
    funext t
    ring

private theorem reflect_unit (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..1, f (1-t)) = ∫ t in (0:ℝ)..1, f t := by
  simpa only [sub_self, sub_zero] using
    (intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) f 1)

private theorem unit_mean : (∫ t in (0:ℝ)..1, t) = 1/2 := by
  have he := reflect_unit (fun t => t)
  have hc : Continuous (fun _ : ℝ => (1:ℝ)) := continuous_const
  have hi : Continuous (fun t : ℝ => t) := continuous_id
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 1)
    (hi.intervalIntegrable 0 1), intervalIntegral.integral_const, smul_eq_mul] at he
  linarith only [he]

theorem Event.dual_moments {q : ℝ → ℝ} (h : Event q) :
    first (fun t => 1 - q (1-t)) = 1/2 - second q ∧
    second (fun t => 1 - q (1-t)) = 1/2 - first q := by
  have hc : Continuous q := h.differentiable.continuous
  have hiq : Continuous (fun t : ℝ => t * q (1-t)) := by fun_prop
  have hjq : Continuous (fun t : ℝ => (1-t) * q (1-t)) := by fun_prop
  have hi : Continuous (fun t : ℝ => t) := continuous_id
  have hj : Continuous (fun t : ℝ => 1-t) := by fun_prop
  have hx := reflect_unit (fun t => (1-t) * q t)
  simp only [sub_sub_cancel] at hx
  have hy := reflect_unit (fun t => t * q t)
  have hz := reflect_unit (fun t => t)
  unfold first second
  simp only [mul_sub, mul_one]
  constructor
  · rw [intervalIntegral.integral_sub (hi.intervalIntegrable 0 1)
      (hiq.intervalIntegrable 0 1), unit_mean, hx]
  · rw [intervalIntegral.integral_sub (hj.intervalIntegrable 0 1)
      (hjq.intervalIntegrable 0 1), hz, unit_mean, hy]

private theorem lower_half {q : ℝ → ℝ} (h : Event q) (hm : q (1/2) ≤ 1/2) :
    min (2 * second q) (1/6) ≤ first q - second q :=
  small_moment h.differentiable.continuous (fun _ ht => h.range01 ht)
    (fun hz hc => cross_barrier h.differentiable (fun _ ht => h.slope ht) hz hc) hm

/-- Apply the crossing bounds on the side of the midpoint with smaller probability. -/
theorem Event.moments {q : ℝ → ℝ} (h : Event q) :
    min (2 * second q) (min (1/6) (1-2*first q)) ≤ first q - second q := by
  rcases le_total (q (1/2)) (1/2) with hle | hge
  · rw [← min_assoc]
    exact (min_le_left _ _).trans (lower_half h hle)
  · have hm : 1 - q (1 - 1/2) ≤ 1/2 := by
      rw [show (1:ℝ) - 1/2 = 1/2 by norm_num]
      linarith only [hge]
    have hd := lower_half h.dual hm
    rw [h.dual_moments.1, h.dual_moments.2,
      show 2 * (1/2 - first q) = 1 - 2*first q by ring, min_comm] at hd
    exact (min_le_right _ _).trans (by linarith only [hd])

end Inverse

#print axioms Inverse.Event.range01
#print axioms Inverse.Event.dual
#print axioms Inverse.Event.dual_moments
#print axioms Inverse.Event.moments
