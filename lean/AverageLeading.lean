import AverageCombine
import Mathlib.Analysis.Real.Sqrt

/-! The leading constant in equations (2) and (3) when n = o(m²). -/
noncomputable section
namespace Transport.Average
variable {m n : ℕ}

theorem U_le_original (hm : 1 ≤ m) (hn : 0 < n) : U m n ≤ (m:ℝ)*Real.sqrt n := by
  have sq : U m n ^ 2 ≤ ((m:ℝ)*Real.sqrt n)^2 := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    apply (U_sq hm hn).trans
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) n)]
  exact le_of_sq_le_sq sq (by positivity)

theorem original_le_U_add (hm : 1 ≤ m) (hn : 0 < n) :
    (m:ℝ)*Real.sqrt n ≤ U m n + Real.sqrt n + n/2 := by
  let h := cut m n
  have hh : 0 < (h:ℝ) := by
    have := (cut_spec m hn).1
    exact_mod_cast (show 0 < h from this)
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have sq := sq_nonneg ((h:ℝ)*Real.sqrt n - ((m:ℝ)-1))
  rw [sub_sq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at sq
  change _ ≤ line m n h + _ + _
  unfold line
  field_simp
  linarith

theorem leading_of_uniform (hu : UniformEstimate) (ε : ℝ) (hε : 0 < ε) :
    ∃ (δ : ℝ) (M : ℕ), 0 < δ ∧ ∀ m n : ℕ, M ≤ m → m ≤ n →
      (n:ℝ) ≤ δ*m^2 → |(D m n:ℝ)/((m:ℝ)*Real.sqrt n) - 1| < ε := by
  obtain ⟨N,hN⟩ := hu (ε/4) (by linarith)
  refine ⟨(ε/4)^2,max 2 N,by positivity,?_⟩
  intro m n hm hmn hs
  have hm' : 1 ≤ m := by omega
  have hn : 0 < n := by omega
  have p : (0:ℝ) < m := by exact_mod_cast hm'
  have q : (1:ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have q' : (0:ℝ) < Real.sqrt n := by linarith
  have L : Real.sqrt n ≤ ε/4*m := by
    rw [Real.sqrt_le_iff,mul_pow]
    exact ⟨by positivity,hs⟩
  have a := mul_le_mul_of_nonneg_right L q'.le
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at a
  have b := mul_le_mul_of_nonneg_right (q.trans L) q'.le
  have c := original_le_U_add hm' hn
  have d := U_le_original hm' hn
  have e := hN m n (by omega) hmn
  have f := mul_le_mul_of_nonneg_left d hε.le
  have g := mul_pos hε (mul_pos p q')
  have lo : 1 - ε < (D m n:ℝ)/((m:ℝ)*Real.sqrt n) :=
    (lt_div_iff₀ (mul_pos p q')).mpr (by linarith only [a,b,c,e,f,g])
  have hi : (D m n:ℝ)/((m:ℝ)*Real.sqrt n) ≤ 1 := by
    rw [div_le_iff₀ (mul_pos p q'),one_mul]
    exact (D_le_U hm' hmn).trans d
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end Transport.Average
