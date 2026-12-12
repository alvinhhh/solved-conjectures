import RunCosts
import Mathlib.Algebra.BigOperators.Intervals

/-! Bound the overflow by summing separately at each multiplicity. -/
namespace RunLength
open Finset

private def layer (q z k : ℕ) : ℕ := if k ≤ q then z else 0

private theorem split_layers (q z : ℕ) (hq : q < 7 ∨ z = 0) :
    (q - 1) * z = layer q z 2 + layer q z 3 + layer q z 4 +
      layer q z 5 + layer q z 6 := by
  rcases hq with hq | rfl
  · have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [layer] <;> omega
  · simp [layer]

private def tri (z : ℕ) := z * (z + 1)

/-- The sum at multiplicity k stops increasing once p + 1 reaches N/k. -/
private theorem sum_layer (N h k b : ℕ) (hh : 2 ≤ h) (hk : 0 < k) (hb : 1 ≤ b) :
    (∑ p ∈ Icc 2 b, layer (N / (p + 1)) (2 * (p + 1 - h)) k) =
      tri (min (b + 1 - h) (N / k - h)) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases he : b = 0
    · subst b
      simp [Nat.sub_eq_zero_of_le hh, tri]
    rw [sum_Icc_succ_top (by omega), ih (by omega)]
    have cutoff : k ≤ N / (b + 1 + 1) ↔ b + 1 + 1 ≤ N / k := by
      rw [Nat.le_div_iff_mul_le (Nat.succ_pos (b + 1)), Nat.le_div_iff_mul_le hk, Nat.mul_comm]
    simp only [layer, cutoff]
    split
    · rw [min_eq_left (by omega : b + 1 - h ≤ N / k - h),
          min_eq_left (by omega : b + 1 + 1 - h ≤ N / k - h)]
      by_cases high : h ≤ b + 1
      · rw [show b + 1 + 1 - h = b + 1 - h + 1 by omega]
        unfold tri
        ring
      · simp [show b + 1 + 1 - h = 0 by omega, show b + 1 - h = 0 by omega]
    · rw [min_eq_right (by omega : N / k - h ≤ b + 1 - h),
          min_eq_right (by omega : N / k - h ≤ b + 1 + 1 - h), Nat.add_zero]

private theorem weighted_layer (x r k w b : ℕ) (hk : 0 < k) (hk' : k ≤ 7)
    (hw : w * k * k = 3600) (hb : 1 ≤ b) :
    3600 * (∑ p ∈ Icc 2 b, layer ((7 * (5 + x) + r) / (p + 1))
      (2 * (p + 1 - (5 + x))) k) ≤ w * piece k x r := by
  rw [sum_layer _ _ _ _ (by omega) hk hb]
  let h := 5 + x
  let N := 7 * h + r
  let d := min (b + 1 - h) (N / k - h)
  let t := (7 - k) * h + r
  have hd : d * k ≤ t := by
    calc
      d * k ≤ (N / k - h) * k := Nat.mul_le_mul_right _ (min_le_right _ _)
      _ = N / k * k - h * k := Nat.sub_mul _ _ _
      _ ≤ N - h * k := Nat.sub_le_sub_right (Nat.div_mul_le_self N k) _
      _ ≤ t := by
        apply Nat.sub_le_iff_le_add.mpr
        change 7 * h + r ≤ (7 - k) * h + r + h * k
        rw [Nat.mul_comm h k, Nat.add_right_comm, ← Nat.add_mul, Nat.sub_add_cancel hk']
  change 3600 * (d * (d + 1)) ≤ w * (t * (t + k))
  calc
    _ = w * ((d * k) * (d * k + k)) := by rw [← hw]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hd (Nat.add_le_add_right hd k))

theorem overflow_estimate (x r : ℕ) (hr : r ≤ 6) :
    3600 * overflowCost (33 + 7*x + r) ≤ excessCap x r := by
  let n := 33 + 7*x + r
  let h := 5 + x
  let N := 7 * h + r
  have hn : n + 2 = N := by unfold n N h; omega
  have ht : threshold n = 2 * h - 3 := by unfold threshold n h; omega
  have hz (p : ℕ) : excess n p = 2 * (p + 1 - h) := by
    unfold excess
    rw [ht]
    unfold h
    omega
  have split_cost (p : ℕ) :
      (N / (p + 1) - 1) * (2 * (p + 1 - h)) =
        layer (N / (p + 1)) (2 * (p + 1 - h)) 2 +
        layer (N / (p + 1)) (2 * (p + 1 - h)) 3 +
        layer (N / (p + 1)) (2 * (p + 1 - h)) 4 +
        layer (N / (p + 1)) (2 * (p + 1 - h)) 5 +
        layer (N / (p + 1)) (2 * (p + 1 - h)) 6 := by
    apply split_layers
    by_cases hp : p + 1 ≤ h
    · right; omega
    left
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos p)).mpr
    unfold N
    omega
  have hb : 1 ≤ n / 2 := by unfold n; omega
  change 3600 * overflowCost n ≤ excessCap x r
  simp only [overflowCost, hn, hz, split_cost, sum_add_distrib, Nat.mul_add]
  unfold excessCap
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (weighted_layer x r 2 900 _ (by decide) (by decide) (by decide) hb)
    (weighted_layer x r 3 400 _ (by decide) (by decide) (by decide) hb))
    (weighted_layer x r 4 225 _ (by decide) (by decide) (by decide) hb))
    (weighted_layer x r 5 144 _ (by decide) (by decide) (by decide) hb))
    (weighted_layer x r 6 100 _ (by decide) (by decide) (by decide) hb)

end RunLength
