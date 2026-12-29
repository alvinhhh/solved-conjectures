import WalkWitness

/-! Explicit powers of the lazy transition matrix on a seven-regular graph. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {F : Graph α} {x y : α}

def lazy7 (F : Graph α) : ℕ → α → α → ℝ
  | 0, x, z => if x = z then 1 else 0
  | k+1, x, z => F.lazy7 k x z / 2 + (∑ w ∈ F.N z, F.lazy7 k x w) / 14

def expect7 (F : Graph α) (k : ℕ) (x : α) (f : α → ℝ) : ℝ :=
  ∑ z ∈ F.V, F.lazy7 k x z * f z

def visits7 (F : Graph α) (k : ℕ) (x y : α) : ℝ :=
  ∑ j ∈ range k, F.lazy7 j x y

def step7 (F : Graph α) (f : α → ℝ) (z : α) : ℝ :=
  f z / 2 + (∑ w ∈ F.N z, f w) / 14

lemma lazy7_nonneg (F : Graph α) (k : ℕ) (x z : α) : 0 ≤ F.lazy7 k x z := by
  induction k generalizing z with
  | zero => rw [lazy7]; split <;> norm_num
  | succ k ih =>
    rw [lazy7]
    exact add_nonneg (div_nonneg (ih z) (by norm_num))
      (div_nonneg (sum_nonneg fun w _ => ih w) (by norm_num))

lemma visits7_nonneg (F : Graph α) (k : ℕ) (x y : α) : 0 ≤ F.visits7 k x y :=
  sum_nonneg fun j _ => F.lazy7_nonneg j x y

lemma expect7_zero (hx : x ∈ F.V) (f : α → ℝ) : F.expect7 0 x f = f x := by
  simp [expect7,lazy7,ite_mul,hx]

lemma expect7_succ (F : Graph α) (k : ℕ) (x : α) (f : α → ℝ) :
    F.expect7 (k+1) x f = F.expect7 k x (F.step7 f) := by
  have h := F.exchange F.V (fun z w => F.lazy7 k x w * f z / 14)
  have h' (z : α) : F.N z ∩ F.V = F.N z := inter_eq_left.mpr (F.sub z)
  simp only [h'] at h
  unfold expect7
  calc
    _ = (∑ z ∈ F.V, F.lazy7 k x z * f z / 2) +
        ∑ z ∈ F.V, ∑ w ∈ F.N z, F.lazy7 k x w * f z / 14 := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro z _
      rw [lazy7]
      simp only [div_eq_mul_inv,← sum_mul]
      ring
    _ = _ := by
      rw [h,← sum_add_distrib]
      apply sum_congr rfl
      intro z _
      rw [step7]
      simp only [div_eq_mul_inv,← sum_mul,← mul_sum]
      ring

lemma Seven.lazy7_mass (h : F.Seven) (hx : x ∈ F.V) (k : ℕ) :
    ∑ z ∈ F.V, F.lazy7 k x z = 1 := by
  suffices F.expect7 k x (fun _ => 1) = 1 by simpa [expect7] using this
  induction k with
  | zero => exact expect7_zero hx _
  | succ k ih =>
    rw [expect7_succ]
    refine Eq.trans ?_ ih
    unfold expect7
    apply sum_congr rfl
    intro z hz
    have hd : (F.N z).card = 7 := h z hz
    rw [step7,sum_const,hd,nsmul_eq_mul]
    norm_num

end WalkExtrema.Graph
