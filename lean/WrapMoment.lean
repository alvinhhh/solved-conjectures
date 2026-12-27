import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The probability estimates for a strip of rank reversals. All the random
variables used for these estimates have finite range. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
namespace WrapMoment

variable {ι : Type*} [Fintype ι]

structure Law (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

def Law.avg (P : Law ι) (X : ι → ℝ) := ∑ i, P.weight i * X i

def ind (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

def Law.prob (P : Law ι) (p : ι → Prop) := P.avg (fun i => ind (p i))

variable (P : Law ι)

private theorem mono {X Y : ι → ℝ} (h : ∀ i, X i ≤ Y i) : P.avg X ≤ P.avg Y :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nonneg i)

private theorem plus (X Y : ι → ℝ) :
    P.avg (fun i => X i + Y i) = P.avg X + P.avg Y := by
  simp only [Law.avg, mul_add, Finset.sum_add_distrib]

private theorem factor (a : ℝ) (X : ι → ℝ) :
    P.avg (fun i => a * X i) = a * P.avg X := by
  unfold Law.avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem const (a : ℝ) : P.avg (fun _ => a) = a := by
  rw [Law.avg, ← Finset.sum_mul, P.total, one_mul]

/-- The square inequality used twice, with two different thresholds. -/
theorem tail_bound (X : ι → ℝ) (b L : ℝ) (hb : 0 ≤ b) (hL : 0 ≤ L) :
    2 * L * (P.avg X - b) - P.avg (fun i => X i ^ 2) ≤
      L^2 * P.prob (fun i => b < X i) := by
  have h (i : ι) : 2 * L * X i ≤
      (2 * L * b + (X i)^2) + L^2 * ind (b < X i) := by
    by_cases hi : b < X i
    · simp only [ind, ite_eq_left hi, mul_one]
      nlinarith only [sq_nonneg (X i - L), mul_nonneg hL hb]
    · simp only [ind, ite_eq_right hi, mul_zero, add_zero]
      nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_gt hi) hL, sq_nonneg (X i)]
  have hm := mono P h
  rw [factor, plus, plus, const, factor] at hm
  unfold Law.prob
  linarith only [hm]

theorem positive_side (A : ι → ℝ) (m : ℝ) (hm : 0 < m)
    (hsym : P.prob (fun i => A i < -m/4) = P.prob (fun i => m/4 < A i))
    (hl : m^2/4 ≤ P.avg (fun i => A i ^ 2))
    (h4 : P.avg (fun i => A i ^ 4) ≤ 4 * P.avg (fun i => A i ^ 2) ^ 2) :
    9/128 ≤ P.prob (fun i => m/4 < A i) := by
  let v := P.avg (fun i => A i ^ 2)
  have hv : 0 < v := lt_of_lt_of_le (div_pos (sq_pos_of_pos hm) (by norm_num)) hl
  have ht := tail_bound P (fun i => A i ^ 2) (m^2/16) (16*v/3)
    (by linarith [sq_nonneg m]) (by linarith)
  simp only [← pow_mul, show (2:ℕ)*2 = 4 by decide] at ht
  have hpt (i : ι) : ind (m^2/16 < A i ^ 2) ≤
      ind (A i < -m/4) + ind (m/4 < A i) := by
    by_cases ha : A i < -m/4
    · simp only [ind, ite_eq_left ha]
      split_ifs <;> norm_num
    by_cases hb : m/4 < A i
    · simp only [ind, ite_eq_left hb]
      split_ifs <;> norm_num
    have hc : ¬ m^2/16 < A i ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_gt ha))
        (sub_nonneg.mpr (le_of_not_gt hb))]
    simp only [ind, ite_eq_right ha, ite_eq_right hb, ite_eq_right hc, add_zero, le_refl]
  have hpr := mono P hpt
  rw [plus] at hpr
  unfold Law.prob at hsym ht ⊢
  rw [hsym] at hpr
  change m^2/4 ≤ v at hl
  change P.avg (fun i => A i ^ 4) ≤ 4 * v ^ 2 at h4
  have hmul := mul_le_mul_of_nonneg_left hpr (sq_nonneg (16*v/3))
  by_contra! h
  have hh := mul_lt_mul_of_pos_left h (sq_pos_of_pos hv)
  dsimp only [v] at *
  linarith only [ht, hmul, hh, h4, mul_le_mul_of_nonneg_left hl hv.le]

/-- A and D may be arbitrarily dependent. -/
theorem reversal (A D : ι → ℝ) (m : ℝ) (hm : 0 < m)
    (hsym : P.prob (fun i => A i < -m/4) = P.prob (fun i => m/4 < A i))
    (hl : m^2/4 ≤ P.avg (fun i => A i ^ 2))
    (hu : P.avg (fun i => A i ^ 2) ≤ m^2/2)
    (h4 : P.avg (fun i => A i ^ 4) ≤ 4 * P.avg (fun i => A i ^ 2) ^ 2)
    (hd : ∀ i, 0 ≤ D i) (he : P.avg D ≤ m/128) :
    1/32 ≤ P.prob (fun i => 0 < A i - D i ∧ A i - D i ≤ 8*m) := by
  have hpos := positive_side P A m hm hsym hl h4
  have hpt (i : ι) : m^2 * ind (m/4 < A i) ≤
      m^2 * ind (0 < A i - D i ∧ A i - D i ≤ 8*m) +
      (1/64 * A i^2 + (4*m) * D i) := by
    have hnd := mul_nonneg hm.le (hd i)
    have hnn := sq_nonneg (A i)
    by_cases ha : m/4 < A i
    · simp only [ind, ite_eq_left ha, mul_one]
      split
      · linarith only [hnn,hnd]
      · by_cases hd' : m/4 ≤ D i
        · linarith only [hnn, mul_le_mul_of_nonneg_left hd' hm.le]
        · have hb : 8*m < A i := by
            by_contra! h
            rename_i hn
            exact hn ⟨by linarith, by linarith [hd i]⟩
          nlinarith only [hnd, mul_nonneg (sub_nonneg.mpr hb.le)
            (show 0 ≤ A i + 8*m by linarith)]
    · simp only [ind, ite_eq_right ha, mul_zero]
      split <;> linarith only [hnn,hnd,sq_nonneg m]
  have hsum := mono P hpt
  rw [factor, plus, factor, plus, factor, factor] at hsum
  unfold Law.prob at hpos ⊢
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
  linarith only [hsum,hu,mul_le_mul_of_nonneg_left he hm.le,
    mul_le_mul_of_nonneg_left hpos (sq_nonneg m)]

/-- The last second-moment step, including the deterministic centering cost. -/
theorem excursion (N B : ι → ℝ) (m : ℝ) (hm : 2^21 ≤ m)
    (hN : m/8192 ≤ P.avg N) (hs : P.avg (fun i => N i ^ 2) ≤ m^2/8192)
    (hb : ∀ i, N i - 64 ≤ m * B i) :
    1/32768 ≤ P.prob (fun i => 1/32768 ≤ B i) := by
  have hmp : 0 < m := by linarith
  have ht := tail_bound P N (m/16384) (2*m) (by linarith) (by linarith)
  have hpt (i : ι) : ind (m/16384 < N i) ≤ ind (1/32768 ≤ B i) := by
    by_cases hi : m/16384 < N i
    · have he : 1/32768 ≤ B i := by
        apply le_of_mul_le_mul_left _ hmp
        linarith only [hi,hb i,hm]
      simp only [ind, ite_eq_left hi, ite_eq_left he, le_refl]
    · simp only [ind, ite_eq_right hi]
      split <;> norm_num
  refine le_trans ?_ (mono P hpt)
  unfold Law.prob at ht
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hmp)
  linarith only [ht,hs,mul_le_mul_of_nonneg_left hN hmp.le]

#print axioms tail_bound
#print axioms positive_side
#print axioms reversal
#print axioms excursion
end WrapMoment

#print axioms WrapMoment.Law
#print axioms WrapMoment.Law.avg
#print axioms WrapMoment.ind
#print axioms WrapMoment.Law.prob
