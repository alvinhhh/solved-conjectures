import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace PositiveGap.Sharp

def IsLaw (μ : Finset Bool → ℝ) : Prop :=
  (∀ s, 0 ≤ μ s) ∧ (∑ s, μ s) = 1

def expectation (μ f : Finset Bool → ℝ) : ℝ :=
  ∑ s, μ s * f s

def marginal (μ : Finset Bool → ℝ) (i : Bool) : ℝ :=
  expectation μ (fun s => if i ∈ s then 1 else 0)

def pairProb (μ : Finset Bool → ℝ) : ℝ :=
  μ {false, true}

def indicator (s : Finset Bool) : ℝ :=
  if s = ∅ then 0 else 1

theorem indicator_nonneg (s : Finset Bool) : 0 ≤ indicator s := by
  unfold indicator
  split <;> norm_num

private theorem indicator_le_one (s : Finset Bool) : indicator s ≤ 1 := by
  unfold indicator
  split <;> norm_num

theorem indicator_increasing : Monotone indicator := by
  intro s t h
  by_cases ht : t = ∅
  · subst t
    have hs : s = ∅ := le_antisymm h (Finset.empty_subset s)
    exact le_of_eq (congrArg indicator hs)
  have ht' : indicator t = 1 := ite_eq_right ht
  rw [ht']
  exact indicator_le_one s

theorem indicator_submodular (s t : Finset Bool) :
    indicator (s ∪ t) + indicator (s ∩ t) ≤ indicator s + indicator t := by
  by_cases hs : s = ∅
  · subst s
    simp [indicator]
  by_cases ht : t = ∅
  · subst t
    simp [indicator]
  have hs' : indicator s = 1 := ite_eq_right hs
  have ht' : indicator t = 1 := ite_eq_right ht
  rw [hs', ht']
  exact add_le_add (indicator_le_one _) (indicator_le_one _)

private theorem sum_four (f : Finset Bool → ℝ) :
    (∑ s, f s) = f ∅ + (f {false} + (f {true} + f {false, true})) := by
  have hu : (Finset.univ : Finset (Finset Bool)) =
      {∅, {false}, {true}, {false, true}} := by decide
  rw [hu, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] <;>
    decide

private theorem marginal_eq (μ : Finset Bool → ℝ) (i : Bool) :
    marginal μ i = μ {i} + pairProb μ := by
  rw [marginal, expectation, sum_four, pairProb]
  cases i <;> simp

theorem expectation_eq (μ : Finset Bool → ℝ) :
    expectation μ indicator = marginal μ false + marginal μ true - pairProb μ := by
  have he : indicator ∅ = 0 := by simp [indicator]
  have hs (i : Bool) : indicator {i} = 1 := by simp [indicator]
  have hp : indicator {false, true} = 1 := by simp [indicator]
  rw [expectation, sum_four, he, hs, hs, hp, marginal_eq, marginal_eq, pairProb]
  linarith

/-- Inclusion-exclusion gives the bound even without assumptions on the other weights. -/
theorem expectation_le (μ : Finset Bool → ℝ) (hm : ∀ i, marginal μ i = 1 / 2)
    (hp : 1 / 4 ≤ pairProb μ) : expectation μ indicator ≤ 3 / 4 := by
  rw [expectation_eq, hm false, hm true]
  linarith

def singletonLaw (s : Finset Bool) : ℝ :=
  if s.card = 1 then 1 / 2 else 0

private theorem singleton_weight (i : Bool) : singletonLaw {i} = 1 / 2 := by
  simp [singletonLaw]

private theorem singleton_pair : pairProb singletonLaw = 0 := by
  unfold pairProb singletonLaw
  exact ite_eq_right (by decide)

theorem singleton_isLaw : IsLaw singletonLaw := by
  constructor
  · intro s
    unfold singletonLaw
    split <;> norm_num
  · have hp := singleton_pair
    unfold pairProb at hp
    rw [sum_four, singleton_weight, singleton_weight, hp]
    norm_num [singletonLaw]

theorem singleton_marginal (i : Bool) : marginal singletonLaw i = 1 / 2 := by
  rw [marginal_eq, singleton_weight, singleton_pair, add_zero]

theorem singleton_expectation : expectation singletonLaw indicator = 1 := by
  rw [expectation_eq, singleton_marginal, singleton_marginal, singleton_pair]
  norm_num

def independentLaw (_s : Finset Bool) : ℝ := 1 / 4

theorem independent_isLaw : IsLaw independentLaw := by
  constructor
  · intro s
    norm_num [independentLaw]
  · rw [sum_four]
    norm_num [independentLaw]

theorem independent_pair : pairProb independentLaw = 1 / 4 := rfl

theorem independent_marginal (i : Bool) : marginal independentLaw i = 1 / 2 := by
  rw [marginal_eq, independent_pair]
  norm_num [independentLaw]

/-- Every atom has the product of its two Bernoulli probabilities. -/
theorem independent_product (s : Finset Bool) :
    independentLaw s =
      (if false ∈ s then marginal independentLaw false else 1 - marginal independentLaw false) *
      (if true ∈ s then marginal independentLaw true else 1 - marginal independentLaw true) := by
  rw [independent_marginal false, independent_marginal true]
  by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;> norm_num [hf, ht, independentLaw]

theorem independent_expectation : expectation independentLaw indicator = 3 / 4 := by
  rw [expectation_eq, independent_marginal, independent_marginal, independent_pair]
  norm_num

#print axioms indicator_nonneg
#print axioms indicator_increasing
#print axioms indicator_submodular
#print axioms expectation_eq
#print axioms expectation_le
#print axioms singleton_isLaw
#print axioms singleton_marginal
#print axioms singleton_expectation
#print axioms independent_isLaw
#print axioms independent_pair
#print axioms independent_marginal
#print axioms independent_product
#print axioms independent_expectation

end PositiveGap.Sharp
