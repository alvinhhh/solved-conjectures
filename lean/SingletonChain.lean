import SingletonIncidence

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SingletonRatio
open Finset

variable {α : Type} [Fintype α] {k : ℕ}
  {C : α → Option (Fin (k+1)) → ℝ} {q : ℝ}

omit [Fintype α] in
def sweep (C : α → Option (Fin (k+1)) → ℝ) (x : Fin (k+1) → ℝ) (i : α) :=
  -(∑ j, C i (some j) * x j)

def total (C : α → Option (Fin (k+1)) → ℝ) (y : α → ℝ) (v : Option (Fin (k+1))) :=
  ∑ i, C i v * y i

theorem feedback (h : Design C q) (x : Fin (k+1) → ℝ) (j : Fin (k+1)) :
    total C (sweep C x) (some j) - total C (sweep C x) none = -q * x j := by
  have H (v : Option (Fin (k+1))) : total C (sweep C x) v =
      -(∑ l, (q + if v = some l then q else 0) * x l) := by
    unfold total sweep
    simp only [mul_neg, sum_neg_distrib, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul, h.2]
  rw [H, H]
  simp [add_mul, ite_mul, sum_add_distrib]

/-- All rows have binary coefficients. Only the starting value uses the right hand side. -/
def System (C : α → Option (Fin (k+1)) → ℝ) (t : ℝ) (y : α → ℝ)
    (x : Fin (k+1) → ℝ) (a : ℝ) : Prop :=
  y = sweep C x ∧ t + total C y none = 0 ∧ x 0 = a ∧
    ∀ j : Fin k, x j.succ + (t + total C y (some j.castSucc)) = 0

theorem system_one (h : Design C q) :
    ∃ (t : ℝ) (y : α → ℝ) (x : Fin (k+1) → ℝ),
      System C t y x 1 ∧ x (Fin.last k) = q ^ k := by
  let x : Fin (k+1) → ℝ := fun j => q ^ j.val
  refine ⟨-total C (sweep C x) none, sweep C x, x,
    ⟨rfl, neg_add_cancel _, by simp [x], ?_⟩, rfl⟩
  intro j
  have hx : x j.succ = q * x j.castSucc := by simp [x, pow_succ, mul_comm]
  rw [hx]
  linarith only [feedback h x j.castSucc]

theorem system_zero (h : Design C q) {t : ℝ} {y : α → ℝ} {x : Fin (k+1) → ℝ}
    (hz : System C t y x 0) : t = 0 ∧ (∀ i, y i = 0) ∧ ∀ j, x j = 0 := by
  obtain ⟨rfl, ht, h0, hs⟩ := hz
  have hx : ∀ j, x j = 0 := by
    refine Fin.induction h0 (fun j ih => ?_)
    have he := feedback h x j.castSucc
    rw [ih, mul_zero] at he
    linarith only [he, hs j, ht]
  have hy (i) : sweep C x i = 0 := by simp [sweep, hx]
  exact ⟨by simpa [total, hy] using ht, hy, hx⟩

#print axioms sweep
#print axioms total
#print axioms feedback
#print axioms System
#print axioms system_one
#print axioms system_zero
end SingletonRatio
