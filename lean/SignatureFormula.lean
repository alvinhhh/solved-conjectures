import SignatureScore
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

noncomputable section
namespace LifeSignature

def multiplier (p : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc (1 : ℕ) 6, (i : ℝ) * Nat.choose 6 i * p i * (1 - u)^(i - 1) * u^(7 - i)

theorem multiplier_eq (w : System) (p : ℕ → ℝ)
    (h : ∀ i, 1 ≤ i → i ≤ 6 → p i = (mass w i : ℝ) / 720) :
    multiplier p = phi w := by
  have indices : Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have coeffs : Nat.choose 6 1 = 6 ∧ Nat.choose 6 2 = 15 ∧ Nat.choose 6 3 = 20 ∧
      Nat.choose 6 4 = 15 ∧ Nat.choose 6 5 = 6 ∧ Nat.choose 6 6 = 1 := by decide
  obtain ⟨a, b, c, d, e, f⟩ := coeffs
  funext u
  unfold multiplier phi
  rw [indices]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, h, a, b, c, d, e, f]
  norm_num
  ring

def hazardScore (p : ℕ → ℝ) (u : ℝ) : ℝ :=
  u * deriv (multiplier p) u / multiplier p u

theorem fails_middle (p : ℕ → ℝ)
    (h : ∀ i, 1 ≤ i → i ≤ 6 → p i = (mass middleSys i : ℝ) / 720) :
    ∀ v : ℝ, 0 < v → ¬ AntitoneOn (hazardScore p) (Set.Ioo 0 v) := by
  have hs : hazardScore p = score middleSys := by
    funext u
    unfold hazardScore score
    rw [multiplier_eq middleSys p h]
  rw [hs]
  exact middle_no_interval

end LifeSignature
