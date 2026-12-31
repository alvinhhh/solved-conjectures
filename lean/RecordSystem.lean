import RecordAlgebra

/-! Triangular recursions construct the coefficients at every real
parameter. They also cover the exponent minus one at the right edge. -/
noncomputable section
open Finset
namespace ForestPeak

def triangle (f c r : Seq) (j : ℕ) : ℝ :=
  Nat.strongRecOn (motive := fun _ => ℝ) j fun n recFn =>
    c n + r n * conv f (fun i => if h : i < n then recFn i h else 0) n

theorem triangle_law (f c r : Seq) (j : ℕ) :
    triangle f c r j = c j + r j * conv f (triangle f c r) j := by
  unfold triangle
  rw [Nat.strongRecOn_eq]
  apply congrArg (fun t : ℝ => c j + r j * t)
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  simp only [dite_eq_left (show j-1-i < j by omega)]

def geom (p : ℝ) : Seq := triangle d phi (fun _ => p)

def coeff (p t : ℝ) : Seq :=
  triangle (q t (geom p)) (fun j => if j = 0 then 1 else 0) (fun j => (j : ℝ)⁻¹)

theorem geom_law (p : ℝ) (j : ℕ) : geom p j = phi j + p*conv d (geom p) j :=
  triangle_law _ _ _ _

theorem coeff_head (p t : ℝ) : coeff p t 0 = 1 := by
  rw [coeff, triangle_law]
  simp

theorem coeff_succ (p t : ℝ) (j : ℕ) :
    coeff p t (j+1) = ((j : ℝ)+1)⁻¹ * conv (q t (geom p)) (coeff p t) (j+1) := by
  unfold coeff
  rw [triangle_law]
  simp only [Nat.succ_ne_zero, ite_false, Nat.cast_succ, zero_add]

theorem coeff_law (p t : ℝ) (j : ℕ) :
    (j : ℝ)*coeff p t j = conv (q t (geom p)) (coeff p t) j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [coeff_succ, Nat.cast_succ, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem coeff_unique (p t : ℝ) {b : Seq} (hb : b 0 = 1)
    (he : ∀ j : ℕ, (j : ℝ)*b j = conv (q t (geom p)) b j) : coeff p t = b := by
  funext j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hz : j = 0
    · rw [hz, coeff_head, hb]
    have hp : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    apply mul_left_cancel₀ hp.ne'
    rw [coeff_law, he]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [ih (j-1-i) (by omega)]

theorem coeff_step (p t : ℝ) : coeff p (t+p) = step p (coeff p t) :=
  coeff_unique p (t+p) (by simp [step, coeff_head]) (law_step (geom_law p) (coeff_law p t))

theorem coeff_kernel {p t : ℝ} {k : ℕ} (hp : 0 ≤ p) (ht : 0 ≤ t)
    (he : t + ((k : ℝ)+1)*p = 1) : Kernel p t k (geom p) (coeff p t) :=
  ⟨hp, ht, he, geom_law p, coeff_head p t, coeff_law p t⟩

end ForestPeak
