import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Petal differences, cyclic rounding and the final envy comparison. -/
noncomputable section
namespace PetalBalance
open Finset
variable {G R B : Type*} {δ : ℝ}

theorem cancel_core [DecidableEq G] (v : G → ℝ) {A C D : Finset G}
    (ha : C ⊆ A) (hd : C ⊆ D)
    (h : (∑ g ∈ A, v g) ≤ (∑ g ∈ D, v g) + δ) :
    (∑ g ∈ A \ C, v g) ≤ (∑ g ∈ D \ C, v g) + δ := by
  have e : (∑ g ∈ A \ C, v g) + (∑ g ∈ C, v g) = ∑ g ∈ A, v g := Finset.sum_sdiff ha
  have f : (∑ g ∈ D \ C, v g) + (∑ g ∈ C, v g) = ∑ g ∈ D, v g := Finset.sum_sdiff hd
  linarith

theorem orient_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u : a ≤ δ) (v : b ≤ δ) :
    -δ ≤ a-b ∧ a-b ≤ δ := by constructor <;> linarith

theorem mean_error (s : Finset R) (p v : R → ℝ) (r : R)
    (hp : ∀ j ∈ s, 0 ≤ p j) (hs : ∑ j ∈ s, p j = 1)
    (range : ∀ j ∈ s, -δ ≤ v r - v j ∧ v r - v j ≤ δ) :
    -δ ≤ v r - (∑ j ∈ s, p j * v j) ∧ v r - (∑ j ∈ s, p j * v j) ≤ δ := by
  have lo := Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (range j hj).1 (hp j hj)
  have hi := Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (range j hj).2 (hp j hj)
  simp only [mul_sub, sum_sub_distrib, ← Finset.sum_mul, hs, one_mul] at lo hi
  exact ⟨lo,hi⟩

/-- In two positions the expectations agree. Only the exceptional
batches contribute to the change in their value difference. -/
theorem rounding (s e : Finset B) (he : e ⊆ s) (a b u v : B → ℝ)
    (balance : (∑ i ∈ s, u i) = ∑ i ∈ s, v i)
    (fixed : ∀ i ∈ s, i ∉ e → a i = u i ∧ b i = v i)
    (err : ∀ i ∈ e, a i - u i ≤ δ ∧ -δ ≤ b i - v i) :
    (∑ i ∈ s, a i) - (∑ i ∈ s, b i) ≤ 2 * e.card * δ := by
  let f := fun i => (a i - u i) - (b i - v i)
  have eq : (∑ i ∈ s, f i) = ∑ i ∈ e, f i := by
    symm
    refine Finset.sum_subset he ?_
    intro i hi hn
    obtain ⟨h,k⟩ := fixed i hi hn
    simp [f,h,k]
  have bound : (∑ i ∈ e, f i) ≤ ∑ _i ∈ e, 2*δ := by
    apply Finset.sum_le_sum
    intro i hi
    unfold f
    linarith [(err i hi).1,(err i hi).2]
  rw [← eq, Finset.sum_const, nsmul_eq_mul] at bound
  simp only [f,sum_sub_distrib] at bound
  linarith

theorem dispersion (n α d : ℝ) (hn : 0 < n) (ha : 0 ≤ α) (hd : d ≤ n^2) :
    2 * d * (α / (2*n^3)) ≤ α/n := by
  have hp : 0 < 2*n^3 := mul_pos (by norm_num) (pow_pos hn _)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hp hn).mpr
  linarith [mul_le_mul_of_nonneg_right hd (mul_nonneg ha hn.le)]

theorem subsidy_bound {α n d : ℝ} (hn : 0 < n) (ha : 0 ≤ α) (hd : d ≤ n) :
    d * (α/n) ≤ α := by
  rw [← mul_div_assoc]
  exact (div_le_iff₀ hn).mpr (by linarith [mul_le_mul_of_nonneg_right hd ha])

theorem reserve_share {α q s : ℝ} (ha : 0 < α) (hq : 1 ≤ q)
    (hs : 0 ≤ s) (h : s ≤ α) :
    0 ≤ s/(α*q) ∧ s/(α*q) ≤ 1 ∧ α*q*(s/(α*q)) = s := by
  have hp : 0 < α*q := mul_pos ha (by linarith)
  exact ⟨div_nonneg hs hp.le, (div_le_iff₀ hp).mpr
    (by nlinarith), mul_div_cancel₀ _ hp.ne'⟩

theorem envy_free {x y s t r : ℝ} (dual : y - x + t ≤ s)
    (other : ℝ) (h : other ≤ t) : y + other + r ≤ x + s + r := by
  linarith

/-- From a vertex support bound to the number of exceptional batches. -/
theorem exceptions (s : Finset B) (support : B → ℕ) (d : ℕ)
    (pos : ∀ i ∈ s, 1 ≤ support i)
    (bound : (∑ i ∈ s, support i) ≤ s.card + d) :
    (s.filter fun i => 1 < support i).card ≤ d := by
  classical
  let e := s.filter fun i => 1 < support i
  have he : e ⊆ s := filter_subset _ _
  have h : (∑ _i ∈ e, 1) ≤ ∑ i ∈ e, (support i - 1) := by
    apply Finset.sum_le_sum
    intro i hi
    have hm := (mem_filter.mp hi).2
    omega
  have lo : e.card ≤ ∑ i ∈ s, (support i - 1) := by
    have h1 : (∑ i ∈ e, (support i - 1)) ≤ ∑ i ∈ s, (support i - 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => Nat.zero_le _)
    simpa using h.trans h1
  have eq : (∑ i ∈ s, (support i - 1)) + (∑ _i ∈ s, 1) = ∑ i ∈ s, support i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (pos i hi)
  have hh : e.card ≤ d := by
    simp at eq
    omega
  exact hh

#print axioms cancel_core
#print axioms orient_pair
#print axioms mean_error
#print axioms rounding
#print axioms dispersion
#print axioms subsidy_bound
#print axioms reserve_share
#print axioms envy_free
#print axioms exceptions

end PetalBalance
