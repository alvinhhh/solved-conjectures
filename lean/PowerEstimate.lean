import PowerFib
import PowerSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact total of the samples from the nested Fibonacci squares. -/
namespace RationalPower

private theorem length_lower {m : ℕ} (hm : 2 ≤ m) (r : ℕ) : 2 ≤ p m (r+1) := by
  induction r with
  | zero => rwa [p_one hm]
  | succ r ih => exact ih.trans (increasing hm (r+1)).le

private theorem inner_gain {x y : ℕ} (hy : 2 ≤ y) (hxy : x < y) :
    2 * J x (y-2) + x^2 + x = 2*x*y := by
  have h := count_indices x (y-2)
  dsimp only at h
  rw [min_eq_left (show x ≤ y-2+1 by omega)] at h
  linarith only [h, congrArg (fun v => x*v) (Nat.sub_add_cancel hy)]

private theorem middle_gain {x y : ℕ} (hx : 2 ≤ x) (hxy : x < y) :
    2 * J y (x-2) + x = x^2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [Nat.add_sub_cancel_left]
  have h := count_indices y k
  dsimp only at h
  rw [min_eq_right (show k+1 ≤ y by omega)] at h
  linarith only [h]

private theorem last_gain {L n : ℕ} (hf : 3*L ≤ n) :
    2 * J L (n-2*L) + 5*L^2 = 2*n*L + 3*L := by
  have h := count_indices L (n-2*L)
  dsimp only at h
  rw [min_eq_left (show L ≤ n-2*L+1 by omega)] at h
  have hsub := Nat.sub_add_cancel (show 2*L ≤ n by omega)
  linarith only [h, congrArg (fun v => L*v) hsub]

private theorem initial_gain {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    2 * (∑ i ∈ Finset.range r, J (p m (i+1)) (p m (i+2)-2)) +
      m^2 + p m (r+2) + 2*p m (r+2)*p m (r+1) =
    p m (r+2)^2 + 2*p m (r+1)^2 + m := by
  induction r with
  | zero =>
    rw [Finset.sum_range_zero, p_step m 0, p_one hm, p_zero]
    ring
  | succ r ih =>
    have h := inner_gain (length_lower hm (r+1)) (increasing hm (r+1))
    rw [Finset.sum_range_succ, p_step m (r+1)]
    linarith only [h, ih]

theorem total_gain {n m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) (hf : 3*p m (r+2) ≤ n) :
    let L := p m (r+2)
    let P := p m (r+1)
    2 * ((∑ i ∈ Finset.range r, J (p m (i+1)) (p m (i+2)-2)) +
      J P (p m r-2) + J L (n-2*L)) + 3*L^2 + 4*L*P + m^2 =
    2*n*L + 3*P^2 + L + P + m := by
  dsimp only
  have hlen : 2 ≤ p m r := by
    cases r with
    | zero => omega
    | succ k => exact length_lower hm k
  have h₁ := initial_gain hm r
  have h₂ := middle_gain hlen (increasing hm r)
  have h₃ := last_gain hf
  rw [p_step m r] at h₁ h₃ ⊢
  linarith only [h₁, h₂, h₃]

end RationalPower
