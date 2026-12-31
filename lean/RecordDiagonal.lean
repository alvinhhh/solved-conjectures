import RecordPeak
import RecordSystem

/-! Identify the three neighbors with three evaluations of one sequence.
No side conditions are placed on the right-hand coefficient system. -/
noncomputable section
open Finset
namespace ForestPeak

theorem accum_conv (f b : Seq) :
    accum (conv f b) = conv f (accum b) := by
  funext j
  induction j with
  | zero => simp [accum]
  | succ j ih =>
    have e := conv_diff f (accum b) j
    rw [diff_accum] at e
    rw [accum_step, ih, e]
    ring

theorem accum_step_eq (p : ℝ) (b : Seq) (j : ℕ) :
    accum (step p b) j = accum b j - p * v b j := by
  have e : accum (step p b) j = accum b j - p * accum (conv d b) j := by
    simp only [accum, step, sum_sub_distrib, mul_sum]
  rw [e, accum_conv, v]

theorem v_shift (p : ℝ) (b : Seq) (j : ℕ) :
    v (step p b) j = v b j - p * w b j := by
  have e : accum (step p b) = step p (accum b) := funext (accum_step_eq p b)
  unfold w v
  rw [e, conv_step]

def normal (p : ℝ) (k : ℕ) : ℝ :=
  midVal k (coeff p (1-((k : ℝ)+1)*p))

theorem normal_left (p : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    normal p (k-1) = prevVal p k (coeff p (1-((k : ℝ)+1)*p)) := by
  unfold normal midVal prevVal
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, Nat.sub_sub,
    show 1-((k : ℝ)-1+1)*p = 1-((k : ℝ)+1)*p+p by ring,
    coeff_step, accum_step_eq, v_shift]
  ring

theorem state_right (p : ℝ) (k : ℕ) :
    coeff p (1-((k : ℝ)+1)*p) =
      step p (coeff p (1-(((k : ℝ)+1)+1)*p)) := by
  rw [← coeff_step]
  congr 1
  ring

theorem normal_right (p : ℝ) (k : ℕ) :
    normal p (k+1) =
      nextVal (1-((k : ℝ)+1)*p) k (coeff p (1-((k : ℝ)+1)*p))
        (v (coeff p (1-(((k : ℝ)+1)+1)*p))) := by
  unfold normal midVal nextVal
  rw [Nat.cast_succ, Nat.add_sub_cancel, state_right p k, accum_step_eq]
  ring

def StrictAt (p : ℝ) (k : ℕ) : Prop :=
  (1-(k : ℝ)*p) * (normal p (k-1) * normal p (k+1)) <
    (1-((k : ℝ)-1)*p)*(normal p k)^2

theorem strict_large {p : ℝ} {k : ℕ} (hk : 9 ≤ k)
    (hp : 0 < p) (h : ((k : ℝ)+1)*p ≤ 1) : StrictAt p k := by
  have H := coeff_kernel (k := k) hp.le (sub_nonneg.mpr h) (by ring)
  let c := coeff p (1-(((k : ℝ)+1)+1)*p)
  have hu : ∀ i, v c i = v (coeff p (1-((k : ℝ)+1)*p)) i + p*conv d (v c) i := by
    intro i
    rw [state_right p k, v_shift]
    exact (sub_add_cancel (v c i) (p * w c i)).symm
  unfold StrictAt
  rw [normal_left p (by omega : 2 ≤ k), normal_right]
  exact H.interior hk hp hu

end ForestPeak
