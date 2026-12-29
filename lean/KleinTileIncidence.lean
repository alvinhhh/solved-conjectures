import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Int

/-! The incidence obstruction. A regular family of thirty blocks
covering each point six times cannot have positive equal block
mass with every positive point covered twice by eight blocks. -/

namespace KleinTile

variable {V I Y : Type} [DecidableEq V] [Fintype I] [Fintype Y]

def deg (B : I → Finset V) (z : V) : ℤ :=
  ∑ i, if z ∈ B i then 1 else 0

theorem interchange (B : I → Finset V) (Z : Finset V) (f : V → ℤ) :
    (∑ i, ∑ z ∈ Z, if z ∈ B i then f z else 0) =
    ∑ z ∈ Z, deg B z * f z := by
  rw [Finset.sum_comm]
  simp only [deg, Finset.sum_mul, ite_mul, one_mul, zero_mul]

theorem rigidity (B : I → Finset V) (Z : Finset V) (f : V → ℤ)
    (layers : Y → I) (d : ℤ)
    (all : Fintype.card I = 30) (few : Fintype.card Y = 8)
    (regular : ∀ z ∈ Z, deg B z = 6)
    (nn : ∀ z, 0 ≤ f z)
    (equal : ∀ i, (∑ z ∈ Z, if z ∈ B i then f z else 0) = d)
    (many : ∀ z ∈ Z, 0 < f z → 2 ≤ deg (B ∘ layers) z) : d = 0 := by
  have h := interchange B Z f
  have g : (∑ z ∈ Z, deg B z * f z) = 6 * ∑ z ∈ Z, f z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun z hz => by rw [regular z hz])
  rw [g] at h
  simp only [equal, Finset.sum_const, Finset.card_univ, all, nsmul_eq_mul,
    Nat.cast_ofNat] at h
  have h' := interchange (B ∘ layers) Z f
  simp only [Function.comp_apply, equal, Finset.sum_const, Finset.card_univ, few,
    nsmul_eq_mul, Nat.cast_ofNat] at h'
  have k : 2 * ∑ z ∈ Z, f z ≤ ∑ z ∈ Z, deg (B ∘ layers) z * f z := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun z hz => ?_)
    rcases (nn z).eq_or_lt with e|e
    · rw [← e,mul_zero,mul_zero]
    · exact mul_le_mul_of_nonneg_right (many z hz e) (nn z)
  have nonneg : 0 ≤ ∑ z ∈ Z, f z := Finset.sum_nonneg (fun z _ => nn z)
  omega


end KleinTile
