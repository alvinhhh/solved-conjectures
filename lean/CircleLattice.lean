import CircleBinomial

noncomputable section
namespace CircularCost
open Finset

/-- Expected cost on the integer lattice, expressed without optimization. -/
def lattice (n : ℕ) : ℝ := ∑ k ∈ range n, weight n k * mass n k k

/-- The first-moment identity needed from walk order statistics. -/
def walkIdentity {Ω : Type*} (n : ℕ) (A : Finset Ω)
    (p : Ω → ℝ) (z : Ω → ℕ → ℝ) : Prop :=
  ∀ k, 0 < k → k < n →
    (∑ x ∈ A, p x * (z x k - z x (k-1))) =
      excess n k / k + excess n k / ((n:ℝ)-k)

/-- A finite weighted average of minima, given the mean walk gaps.
Neither the minimizers nor their costs need to be specified in advance. -/
theorem lattice_formula {Ω : Type*} {n : ℕ} {A : Finset Ω}
    {p : Ω → ℝ} {z : Ω → ℕ → ℝ}
    (sorted : ∀ x ∈ A, ∀ i j : ℕ, i ≤ j → j < n → z x i ≤ z x j)
    (h : walkIdentity n A p z) :
    (∀ x ∈ A, ∀ c : ℝ, loss n (z x) (z x (n/2)) ≤ loss n (z x) c) ∧
    (∑ x ∈ A, p x * loss n (z x) (z x (n/2))) = lattice n := by
  constructor
  · intro x hx c
    rw [median _ (sorted x hx)]
    exact lower _ _ _
  have eq : (∑ x ∈ A, p x * loss n (z x) (z x (n/2))) =
      ∑ x ∈ A, ∑ i ∈ range n, weight n i * (p x * (z x i - z x (i-1))) := by
    apply sum_congr rfl
    intro x hx
    rw [median _ (sorted x hx),gaps,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [eq,sum_comm,lattice]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum]
  by_cases zi : i = 0
  · simp [zi,weight]
  have ip : 0 < i := by omega
  rw [h i ip (mem_range.mp hi),mean_gap ip (mem_range.mp hi)]

/-- Summing the absolute perturbations of selected assignment costs. -/
theorem perturb {Ω : Type*} (A : Finset Ω) (f g r : Ω → ℝ)
    (h : ∀ i ∈ A, |f i - g i| ≤ r i) :
    |∑ i ∈ A, f i - ∑ i ∈ A, g i| ≤ ∑ i ∈ A, r i := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

/-- Stability under a request-wise bound uniform over destinations. -/
theorem assignment_stability {n : ℕ} (f g : Fin n → Fin n → ℝ) (r : Fin n → ℝ)
    (h : ∀ i j, |f i j - g i j| ≤ r i)
    (σ τ : Equiv.Perm (Fin n))
    (hf : ∀ π : Equiv.Perm (Fin n), ∑ i, f i (σ i) ≤ ∑ i, f i (π i))
    (hg : ∀ π : Equiv.Perm (Fin n), ∑ i, g i (τ i) ≤ ∑ i, g i (π i)) :
    |∑ i, f i (σ i) - ∑ i, g i (τ i)| ≤ ∑ i, r i := by
  have bound (π : Equiv.Perm (Fin n)) :=
    abs_le.mp (perturb univ (fun i => f i (π i)) (fun i => g i (π i)) r
      (fun i _ => h i (π i)))
  exact abs_le.mpr ⟨(bound σ).1.trans (sub_le_sub le_rfl (hg σ)),
    (sub_le_sub (hf τ) le_rfl).trans (bound τ).2⟩

end CircularCost

#print axioms CircularCost.lattice
#print axioms CircularCost.walkIdentity
#print axioms CircularCost.lattice_formula
#print axioms CircularCost.perturb
#print axioms CircularCost.assignment_stability
