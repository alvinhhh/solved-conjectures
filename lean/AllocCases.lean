import AllocCharacter

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SeriesAllocation
open Set Filter Topology CriticalDirection

theorem equal_start {a c d : ℕ} (ha : 0 < a) (hac : a ≤ c) (hcd : c ≤ d) :
    Ordered a a c d :=
  holds ha le_rfl hac hcd (Nat.add_le_add hac (hac.trans hcd)) (Or.inl hac)

theorem unrestricted_example :
    ForAllLarger 2 5 3 :=
  (criterion (by decide) (by decide) (by decide)).mpr (by unfold Test; decide)

theorem pdf_formula (a b : ℕ) (x : ℝ) :
    pdf a b x = a*x^(a-1)*(1-x^b) + b*x^(b-1)*(1-x^a) := by
  have h := (((hasDerivAt_pow a x).const_sub 1).mul
    ((hasDerivAt_pow b x).const_sub 1)).const_sub 1
  simp only [Pi.mul_apply] at h
  unfold pdf failure
  rw [h.deriv]
  ring

theorem literal_failure :
    ¬ Ordered (12+1) (20+1) (13+1) (40+1) := by
  intro h
  have hh := h (show (3:ℝ)/4 ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num)
    (show (4:ℝ)/5 ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num) (by norm_num)
  norm_num [pdf_formula] at hh

theorem exponent_failure : ¬ Ordered 12 20 13 40 := by
  intro h
  have hh := h (show (3:ℝ)/4 ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num)
    (show (4:ℝ)/5 ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num) (by norm_num)
  norm_num [pdf_formula] at hh

theorem unequal_start :
    ¬ ∀ i j k l : ℕ, 0 < i → i < j → i < k → k ≤ l → i+j ≤ k+l →
      Ordered (i+1) (j+1) (k+1) (l+1) := by
  intro h
  exact literal_failure (h 12 20 13 40 (by decide) (by decide) (by decide) (by decide) (by decide))

#print axioms equal_start
#print axioms unrestricted_example
#print axioms pdf_formula
#print axioms literal_failure
#print axioms exponent_failure
#print axioms unequal_start
end SeriesAllocation
