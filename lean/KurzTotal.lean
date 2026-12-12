import KurzRaw
import ScalePower

namespace Kurz
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

/-- The two central coalition sizes have the same number of orders per swing. -/
private theorem central_orders (m k : ℕ) (hm : 0 < m) (hk : k = m - 1 ∨ k = m) :
    k.factorial * (2 * m - 1 - k).factorial * (m * Nat.choose (2 * m) m) =
      (2 * m).factorial := by
  have hpair : k.factorial * (2 * m - 1 - k).factorial =
      (m - 1).factorial * m.factorial := by
    rcases hk with rfl | rfl
    · rw [show 2 * m - 1 - (m - 1) = m by omega]
    · rw [show 2 * k - 1 - k = k - 1 by omega, Nat.mul_comm]
  rw [hpair]
  calc
    _ = Nat.choose (2 * m) m * (m * (m - 1).factorial) * m.factorial := by ac_rfl
    _ = _ := by
      rw [Nat.mul_factorial_pred hm.ne']
      simpa only [show 2 * m - m = m by omega] using
        Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)

/-- On the two central layers, a common factor converts pivot power to raw swings. -/
theorem index_raw (m : ℕ) (hm : 0 < m) (hn : Fintype.card α = 2 * m)
    (w : α → ℕ) (T : ℕ)
    (hl : ∀ (i : α) (S : Finset α), i ∉ S → T ≤ (∑ a ∈ S, w a) + w i →
      (∑ a ∈ S, w a) < T → S.card = m - 1 ∨ S.card = m) (i : α) :
    VoteScale.index w T i * ((m : ℚ) * (Nat.choose (2 * m) m : ℚ)) = raw w T i := by
  rw [VoteScale.index, GLT.order_mean, hn, sum_mul, raw]
  refine sum_congr rfl ?_
  intro S hS
  by_cases h : T ≤ (∑ a ∈ S, w a) + w i ∧ (∑ a ∈ S, w a) < T
  · have hi : i ∉ S := fun hmem => notMem_erase _ _ (mem_powerset.mp hS hmem)
    rw [ite_eq_left h, one_mul, div_mul_eq_mul_div, ← Nat.cast_mul, ← Nat.cast_mul,
      ← Nat.cast_mul, central_orders m S.card hm (hl i S hi h.1 h.2)]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · simp only [ite_eq_right h, zero_mul, zero_div]

/-- Total swing count when every pivot occurs on one of the two central layers. -/
theorem raw_total (m : ℕ) (hm : 0 < m) (hn : Fintype.card α = 2 * m)
    (w : α → ℕ) (T : ℕ) (ht : 0 < T) (hu : T ≤ ∑ i, w i)
    (hl : ∀ (i : α) (S : Finset α), i ∉ S → T ≤ (∑ a ∈ S, w a) + w i →
      (∑ a ∈ S, w a) < T → S.card = m - 1 ∨ S.card = m) :
    ∑ i, raw w T i = (m : ℚ) * (Nat.choose (2 * m) m : ℚ) := by
  simp_rw [← index_raw m hm hn w T hl]
  rw [← sum_mul, VoteScale.efficient w T ht hu, one_mul]

end Kurz

#print axioms Kurz.index_raw
#print axioms Kurz.raw_total
