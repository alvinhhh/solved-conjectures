import TriplingBase
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Tripling
open Finset

/-- Each term at a multiple of three is at most the mean of its block of three. -/
private theorem triple_sum (V : ℕ → ℝ) (hv : AntitoneOn V (Set.Ici 1)) (n : ℕ) :
    3 * ∑ i ∈ Ico 1 (n+1), V (3*i) ≤ ∑ i ∈ Ico 1 (3*n+1), V i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : V (3*(n+1)) ≤ V (3*n+1) :=
      hv (Set.mem_Ici.2 (by omega)) (Set.mem_Ici.2 (by omega)) (by omega)
    have h2 : V (3*(n+1)) ≤ V (3*n+2) :=
      hv (Set.mem_Ici.2 (by omega)) (Set.mem_Ici.2 (by omega)) (by omega)
    have hl : ∑ i ∈ Ico 1 (n+1+1), V (3*i)
        = ∑ i ∈ Ico 1 (n+1), V (3*i) + V (3*(n+1)) :=
      sum_Ico_succ_top (by omega) _
    have hr : ∑ i ∈ Ico 1 (3*(n+1)+1), V i
        = ∑ i ∈ Ico 1 (3*n+1), V i + V (3*n+1) + V (3*n+2) + V (3*(n+1)) := by
      rw [sum_Ico_succ_top (by omega : 1 ≤ 3*(n+1)) V,
        show 3*(n+1) = 3*n+2+1 by omega,
        sum_Ico_succ_top (by omega : 1 ≤ 3*n+2) V,
        sum_Ico_succ_top (by omega : 1 ≤ 3*n+1) V]
    rw [hl, hr]
    linarith

/-- The tripled sum, padded by zeros beyond the horizon. -/
private theorem triple_le (K : ℕ) (hK : 2 ≤ K) (V : ℕ → ℝ)
    (hv : AntitoneOn V (Set.Ici 1)) (hz : ∀ i, K ≤ i → V i = 0) :
    3 * ∑ i ∈ Ico 1 K, V (3*i) ≤ ∑ i ∈ Ico 1 K, V i := by
  have h := triple_sum V hv (K-1)
  have e : K-1+1 = K := by omega
  rw [e] at h
  have hs : ∑ i ∈ Ico 1 K, V i = ∑ i ∈ Ico 1 (3*(K-1)+1), V i := by
    apply sum_subset
    · intro i hi
      rw [mem_Ico] at hi ⊢
      omega
    · intro i hi hn
      apply hz
      rw [mem_Ico] at hi hn
      omega
  rw [hs]
  exact h

private theorem weighted_large (K : ℕ) (hK : 9 ≤ K) (U V : ℕ → ℝ)
    (hv : AntitoneOn V (Set.Ici 1)) (hz : ∀ i, K ≤ i → V i = 0)
    (hrec : ∀ i ∈ Ico 1 K, V i ≤ width K i * U i + V (3*i)) :
    (∑ i ∈ Ico 1 K, V i) ≤ ∑ i ∈ Ico 1 K, weight K i * U i := by
  have h3 := triple_le K (by omega) V hv hz
  have hs := sum_le_sum hrec
  rw [sum_add_distrib] at hs
  have hw : ∑ i ∈ Ico 1 K, weight K i * U i
      = 3/2 * ∑ i ∈ Ico 1 K, width K i * U i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [weight, ite_eq_right (by omega : ¬ K ≤ 8)]
    ring
  rw [hw]
  linarith

/-- One expansion of the values at multiples of three; values at multiples of nine vanish. -/
private theorem weighted_small (K : ℕ) (hK : 2 ≤ K) (hK8 : K ≤ 8) (U V : ℕ → ℝ)
    (hz : ∀ i, K ≤ i → V i = 0)
    (hrec : ∀ i ∈ Ico 1 K, V i ≤ width K i * U i + V (3*i)) :
    (∑ i ∈ Ico 1 K, V i) ≤ ∑ i ∈ Ico 1 K, weight K i * U i := by
  have hs := sum_le_sum hrec
  rw [sum_add_distrib] at hs
  have hd : ∑ i ∈ Ico 1 K, weight K i * U i = ∑ i ∈ Ico 1 K, width K i * U i
      + ∑ i ∈ Ico 1 K, (if 3 ∣ i then width K i * U i else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [weight, ite_eq_left hK8]
    split_ifs <;> ring
  have ht : ∑ i ∈ Ico 1 K, V (3*i)
      ≤ ∑ i ∈ Ico 1 K, (if 3 ∣ i then width K i * U i else 0) := by
    have hf : ∑ i ∈ Ico 1 K, (if 3 ∣ i then V i else 0)
        ≤ ∑ i ∈ Ico 1 K, (if 3 ∣ i then width K i * U i else 0) := by
      refine sum_le_sum fun i hi => ?_
      split_ifs with hdiv
      · have h := hrec i hi
        have h0 := hz (3*i) (by rw [mem_Ico] at hi; omega)
        linarith
      · exact le_refl _
    refine le_trans (le_of_eq ?_) hf
    have z3 := hz 3
    have z6 := hz 6
    have z9 := hz 9 (by omega)
    have z12 := hz 12 (by omega)
    have z15 := hz 15 (by omega)
    have z18 := hz 18 (by omega)
    have z21 := hz 21 (by omega)
    clear hs hd hf hrec hz
    interval_cases K <;> simp_all [sum_Ico_succ_top]
  rw [hd]
  linarith

/-- Finite Abel summation in a form suited to induction. -/
private theorem abel_aux (d U : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hm : ∀ i, 1 ≤ i → i < n → U (i+1) ≤ U i)
    (hp : ∀ h, h < n → 0 ≤ ∑ i ∈ Ico 1 (h+1), d i) :
    U n * ∑ i ∈ Ico 1 (n+1), d i ≤ ∑ i ∈ Ico 1 (n+1), d i * U i := by
  induction n, hn using Nat.le_induction with
  | base => simp [mul_comm]
  | succ n hn ih =>
    have h := ih (fun i h1 h2 => hm i h1 (by omega)) (fun h hh => hp h (by omega))
    have hs := mul_le_mul_of_nonneg_right (hm n hn (by omega)) (hp n (by omega))
    rw [sum_Ico_succ_top (by omega : 1 ≤ n+1),
      sum_Ico_succ_top (by omega : 1 ≤ n+1) (fun i => d i * U i), mul_add]
    linarith [mul_comm (U (n+1)) (d (n+1))]

/-- The sum of a decreasing sequence `V` obeying the tripling recurrence is at most `7/3`
of the capacity-weighted sum of `U`. -/
theorem suffix_sum (K : ℕ) (hK : 2 ≤ K) (U V : ℕ → ℝ)
    (hv : AntitoneOn V (Set.Ici 1)) (hz : ∀ i, K ≤ i → V i = 0)
    (hu : ∀ i ∈ Ico 1 K, 0 ≤ U i) (hm : AntitoneOn U (Set.Ico 1 K))
    (hrec : ∀ i ∈ Ico 1 K, V i ≤ width K i * U i + V (3*i))
    (hp : ∀ h, h < K → (∑ i ∈ Icc 1 h, weight K i) ≤
      (7/3 : ℝ) * ∑ i ∈ Icc 1 h, capacity K i) :
    (∑ i ∈ Ico 1 K, V i) ≤ (7/3 : ℝ) * ∑ i ∈ Ico 1 K, capacity K i * U i := by
  have hw : (∑ i ∈ Ico 1 K, V i) ≤ ∑ i ∈ Ico 1 K, weight K i * U i := by
    by_cases h8 : K ≤ 8
    · exact weighted_small K hK h8 U V hz hrec
    · exact weighted_large K (by omega) U V hv hz hrec
  have hd : ∀ h, h < K → 0 ≤ ∑ i ∈ Ico 1 (h+1), (7/3 * capacity K i - weight K i) := by
    intro h hh
    have e : Ico 1 (h+1) = Icc 1 h := by
      ext i
      rw [mem_Ico, mem_Icc]
      omega
    rw [e, sum_sub_distrib, ← mul_sum]
    linarith [hp h hh]
  obtain ⟨n, rfl⟩ : ∃ n, K = n+1 := ⟨K-1, by omega⟩
  have ha := abel_aux (fun i => 7/3 * capacity (n+1) i - weight (n+1) i) U n (by omega)
    (fun i h1 h2 => hm (Set.mem_Ico.2 ⟨h1, by omega⟩) (Set.mem_Ico.2 ⟨by omega, by omega⟩)
      (by omega))
    (fun h hh => hd h (by omega))
  have h0 := mul_nonneg (hu n (mem_Ico.2 ⟨by omega, by omega⟩)) (hd n (by omega))
  have hx : ∑ i ∈ Ico 1 (n+1), (7/3 * capacity (n+1) i - weight (n+1) i) * U i
      = 7/3 * ∑ i ∈ Ico 1 (n+1), capacity (n+1) i * U i
        - ∑ i ∈ Ico 1 (n+1), weight (n+1) i * U i := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hle := le_trans h0 ha
  rw [hx] at hle
  linarith

end Tripling

#print axioms Tripling.suffix_sum
