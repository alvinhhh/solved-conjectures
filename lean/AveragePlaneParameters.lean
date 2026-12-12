import AverageModel
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
namespace Transport.Average

/-- Number of initial classes before the residual class. -/
def planeClasses (q : ℕ) (d : ℝ) : ℕ := ⌈(q:ℝ)/d⌉₊ - 1

theorem planeClasses_spec {q : ℕ} {d : ℝ} (hd : 1 ≤ d) (hqd : d < q) :
    planeClasses q d + 1 ≤ q ∧
    (planeClasses q d : ℝ)*d < q ∧
    (q:ℝ) ≤ ((planeClasses q d : ℝ)+1)*d := by
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hq0 : (0:ℝ) < q := hd0.trans hqd
  have hc : 1 ≤ ⌈(q:ℝ)/d⌉₊ := Nat.one_le_ceil_iff.mpr (div_pos hq0 hd0)
  have he : planeClasses q d+1 = ⌈(q:ℝ)/d⌉₊ := Nat.sub_add_cancel hc
  have her : (planeClasses q d : ℝ)+1 = (⌈(q:ℝ)/d⌉₊ : ℝ) := by
    exact_mod_cast he
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hd0).mpr
    nlinarith
  · have h := Nat.ceil_lt_add_one (div_nonneg hq0.le hd0.le)
    rw [← her] at h
    exact (lt_div_iff₀ hd0).mp (by linarith)
  · rw [her]
    exact (div_le_iff₀ hd0).mp (Nat.le_ceil ((q:ℝ)/d))

theorem planeClasses_lower {q : ℕ} {d : ℝ} (hd : 1 ≤ d) (hqd : d < q) :
    (q:ℝ)^3/d-q^2 ≤ (planeClasses q d : ℝ)*q^2 := by
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have h := (planeClasses_spec hd hqd).2.2
  rw [sub_le_iff_le_add, div_le_iff₀ hd0]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (q:ℝ))]

theorem plane_reserve {m n q : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hbudget : (q:ℝ)^2+2*q*((n:ℝ)/m) ≤ n)
    (hqd : (n:ℝ)/m < q) :
    (planeClasses q ((n:ℝ)/m)+1)*q ≤ m ∧
    (q:ℝ) ≤ ((m:ℝ)-((planeClasses q ((n:ℝ)/m)+1)*q:ℕ))*((n:ℝ)/m) := by
  let d : ℝ := (n:ℝ)/m
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hd : 1 ≤ d := (le_div_iff₀ hm0).mpr (by simpa using (show (m:ℝ) ≤ n by exact_mod_cast hmn))
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hq0 : (0:ℝ) < q := hd0.trans hqd
  have hmd : (m:ℝ)*d = n := mul_div_cancel₀ _ hm0.ne'
  have hk := (planeClasses_spec hd hqd).2.1
  have hkq := mul_le_mul_of_nonneg_right hk.le hq0.le
  have hqd1 : (q:ℝ) ≤ q*d := by nlinarith
  have hreserve : (q:ℝ) ≤ ((m:ℝ)-((planeClasses q d:ℝ)+1)*q)*d := by
    dsimp [d] at hkq hmd hqd1 ⊢
    nlinarith
  have ha : ((planeClasses q d:ℝ)+1)*q ≤ m := by
    by_contra h
    have hn : ((m:ℝ)-((planeClasses q d:ℝ)+1)*q)*d < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hd0
    linarith
  constructor
  · exact_mod_cast ha
  · simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hreserve

end Transport.Average
