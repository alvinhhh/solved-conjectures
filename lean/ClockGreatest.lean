import ClockWinners
import ClockDensity
import ClockTransfer

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BernoulliClock
open Finset Polynomial

/-- Ordinary Bernstein coefficients in degree n for the polynomial 1 - c Bₙ/n!. -/
def row (n : ℕ) (c : ℝ) (k : ℕ) : ℝ := 1 - c * (raw n k : ℝ) / n.factorial

/-- Evaluation at every point of S. Coefficients outside 0,...,n are unused. -/
def BernsteinExpansion (S : Set ℝ) (n : ℕ) (c : ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ x ∈ S, (∑ k ∈ range (n+1), v k * ((n.choose k:ℝ)*x^k*(1-x)^(n-k))) =
    1 - c * normalized n x

def Admissible (S : Set ℝ) (n : ℕ) (c : ℝ) : Prop :=
  ∃ v : ℕ → ℝ, (∀ k ≤ n, 0 ≤ v k) ∧ BernsteinExpansion S n c v

/-- The reciprocal of the largest coefficient of the normalized Bernoulli polynomial. -/
def threshold (n : ℕ) : ℝ := n.factorial / (raw n (topIndex n) : ℝ)

theorem row_represents (S : Set ℝ) (n : ℕ) (c : ℝ) : BernsteinExpansion S n c (row n c) := by
  intro x _
  have h := congrArg (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) x) (expansion n)
  have hs := congrArg (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) x)
    (bernsteinPolynomial.sum ℚ n)
  have hC (q : ℚ) : eval₂RingHom (algebraMap ℚ ℝ) x (C q) = (q : ℝ) := by
    rw [coe_eval₂RingHom, eval₂_C]
    rfl
  have hX : eval₂RingHom (algebraMap ℚ ℝ) x X = x := by rw [coe_eval₂RingHom, eval₂_X]
  rw [map_sum] at h hs
  simp only [bernsteinPolynomial, map_mul, map_sub, map_one, map_pow, map_natCast, hC, hX] at h hs
  rw [coe_eval₂RingHom] at h
  simp only [row, sub_mul, one_mul, sum_sub_distrib, hs, div_mul_eq_mul_div,
    mul_assoc c, ← Finset.sum_div, ← Finset.mul_sum, h, normalized]
  ring

theorem row_unique {S : Set ℝ} (hS : Set.Ioo (0:ℝ) 1 ⊆ S)
    {n : ℕ} {c : ℝ} {v : ℕ → ℝ} (hv : BernsteinExpansion S n c v)
    {k : ℕ} (hk : k ≤ n) : v k = row n c k :=
  transfer_real (fun x hx => (hv x (hS hx)).trans
    (row_represents S n c x (hS hx)).symm) hk

private theorem row_threshold {n k : ℕ} (hn : 1 ≤ n) :
    row n (threshold n) k = 1 - (raw n k : ℝ) / (raw n (topIndex n) : ℝ) := by
  have hp : 0 < (raw n (topIndex n) : ℝ) := by exact_mod_cast (raw_table hn).2.1
  have hf : 0 < (n.factorial : ℝ) := by positivity
  unfold row threshold
  field_simp

theorem threshold_row {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    0 ≤ row n (threshold n) k ∧ (row n (threshold n) k = 0 ↔ PeakAt n k) := by
  have hp : 0 < (raw n (topIndex n) : ℝ) := by exact_mod_cast (raw_table hn).2.1
  obtain ⟨le, eq⟩ := (raw_table hn).2.2 k hk
  rw [row_threshold hn, sub_nonneg, div_le_iff₀ hp, one_mul,
      sub_eq_zero, eq_div_iff hp.ne', one_mul, eq_comm]
  exact ⟨by exact_mod_cast le, by exact_mod_cast eq⟩

/-- El Maazouz and Pitman, Question 3.8. The same sharp value and zero set hold
on the real line and on any evaluation domain containing the open unit interval. -/
theorem question_3_8 {n : ℕ} (hn : 1 ≤ n) {S : Set ℝ} (hS : Set.Ioo (0:ℝ) 1 ⊆ S) :
    0 < threshold n ∧
    IsGreatest {c : ℝ | Admissible S n c} (threshold n) ∧
    ∀ v : ℕ → ℝ, BernsteinExpansion S n (threshold n) v → ∀ k ≤ n, (v k = 0 ↔ PeakAt n k) := by
  obtain ⟨ht,hp,_⟩ := raw_table hn
  have hpos : 0 < (raw n (topIndex n) : ℝ) := by exact_mod_cast hp
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  refine ⟨div_pos hfac hpos,
    ⟨⟨row n (threshold n), fun _ hk => (threshold_row hn hk).1, row_represents _ _ _⟩, ?_⟩, ?_⟩
  · rintro c ⟨v, hv, heq⟩
    have hx := hv _ ht
    rw [row_unique hS heq ht, row, sub_nonneg, div_le_iff₀ hfac, one_mul] at hx
    exact (le_div_iff₀ hpos).mpr hx
  · intro v heq k hk
    rw [row_unique hS heq hk]
    exact (threshold_row hn hk).2

#print axioms row
#print axioms BernsteinExpansion
#print axioms Admissible
#print axioms threshold
#print axioms row_represents
#print axioms row_unique
#print axioms threshold_row
#print axioms question_3_8
end BernoulliClock
