import ClockDensity
import ClockElevate
import ClockTransfer

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace BernoulliClock
open Finset Polynomial

def Represents (n m : ℕ) (p : ℕ → ℝ) : Prop :=
  ∀ x ∈ Set.Ioo (0:ℝ) 1, (∑ k ∈ Finset.range (m+1), p k * basisDensity m k x) =
    1 - 2^n * normalized n x

private def canonical (n m k : ℕ) : ℝ :=
  (1 - (2^n / (n.factorial : ℝ)) * (elevated n m k : ℝ)) / (m+1:ℝ)

private theorem canonical_represents {m n : ℕ} (hnm : n ≤ m) :
    Represents n m (canonical n m) := by
  intro x _
  have hB := congrArg (eval₂RingHom (algebraMap ℚ ℝ) x) (bernsteinPolynomial.sum ℚ m)
  have hE := congrArg (eval₂RingHom (algebraMap ℚ ℝ) x) (elevation hnm)
  have hC (q : ℚ) : eval₂RingHom (algebraMap ℚ ℝ) x (C q) = (q : ℝ) := by
    rw [coe_eval₂RingHom, eval₂_C]
    rfl
  have hX : eval₂RingHom (algebraMap ℚ ℝ) x X = x := by rw [coe_eval₂RingHom, eval₂_X]
  simp only [map_sum, bernsteinPolynomial, map_mul, map_sub, map_one, map_pow,
    map_natCast, hC, hX] at hB hE
  have hm : (m+1:ℝ) ≠ 0 := by positivity
  calc
    _ = ∑ k ∈ range (m+1), ((m.choose k : ℝ) * x^k * (1-x)^(m-k) -
        (2^n / (n.factorial : ℝ)) *
          ((elevated n m k : ℝ) * ((m.choose k : ℝ) * x^k * (1-x)^(m-k)))) := by
      refine sum_congr rfl fun k _ => ?_
      rw [basisDensity, canonical, ← mul_assoc, div_mul_cancel₀ _ hm, sub_mul, one_mul,
        mul_assoc (2^n / (n.factorial : ℝ))]
    _ = _ := by
      rw [sum_sub_distrib, ← Finset.mul_sum, hB, hE, coe_eval₂RingHom, normalized]
      ring

theorem exists_representation {m n : ℕ} (hnm : n ≤ m) : ∃ p, Represents n m p :=
  ⟨canonical n m, canonical_represents hnm⟩

theorem deviation {m n k : ℕ} {p : ℕ → ℝ} (hnm : n ≤ m) (h : Represents n m p)
    (hk : k ≤ m) :
    (m+1:ℝ) * (1/(m+1:ℝ) - p k) = 2^n * ((elevated n m k : ℝ) / n.factorial) := by
  have heq : p k * (m+1:ℝ) = canonical n m k * (m+1:ℝ) := by
    refine transfer_real (u := fun i => p i * (m+1:ℝ))
      (v := fun i => canonical n m i * (m+1:ℝ)) ?_ hk
    intro x hx
    simpa only [basisDensity, mul_assoc] using
      (h x hx).trans (canonical_represents hnm x hx).symm
  have hm : (m+1:ℝ) ≠ 0 := by positivity
  rw [mul_comm, sub_mul, div_mul_cancel₀ _ hm, heq, canonical, div_mul_cancel₀ _ hm]
  ring

#print axioms Represents
#print axioms exists_representation
#print axioms deviation
end BernoulliClock
