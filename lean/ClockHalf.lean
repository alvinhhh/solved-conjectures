import ClockReflect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BernoulliClock
open Finset

/-- Prefix ending just before j. -/
def pref (f : ℕ → ℚ) (j : ℕ) : ℚ := ∑ i ∈ range j, f i

@[simp] theorem pref_zero (f : ℕ → ℚ) : pref f 0 = 0 := by simp [pref]

theorem pref_step (f : ℕ → ℚ) (i : ℕ) : pref f (i+1) = pref f i + f i :=
  sum_range_succ f i

theorem pref_span (f : ℕ → ℚ) {l r : ℕ} (h : l ≤ r) :
    pref f r - pref f l = ∑ i ∈ range (r-l), f (l+i) := by
  have e := sum_range_add f l (r-l)
  rw [Nat.add_sub_of_le h] at e
  exact sub_eq_iff_eq_add.mpr (e.trans (add_comm _ _))

theorem pair_span (f : ℕ → ℚ) {l r : ℕ} (h : l ≤ r) :
    2 * (pref f r - pref f l) = ∑ i ∈ range (r-l), (f (l+i) + f (r-1-i)) := by
  rw [sum_add_distrib, two_mul, pref_span f h]
  congr 1
  rw [← sum_range_reflect (fun i => f (l+i)) (r-l)]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [show l+(r-l-1-i)=r-1-i by omega]

theorem seq_mono {f : ℕ → ℚ} {m : ℕ} (step : ∀ i < m, f i ≤ f (i+1))
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ m) : f i ≤ f j := by
  induction j, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (step j hj)

theorem seq_anti {f : ℕ → ℚ} {m : ℕ} (step : ∀ i < m, f (i+1) ≤ f i)
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ m) : f j ≤ f i := by
  induction j, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (step j hj).trans (ih (by omega))

/-- A prefix sum of decreasing terms cannot dip below both endpoint values. -/
theorem pref_min {f : ℕ → ℚ} {m : ℕ} (step : ∀ i < m, f (i+1) ≤ f i)
    {a b j : ℕ} (ha : a ≤ j) (hb : j ≤ b) (hm : b ≤ m) :
    pref f a ≤ pref f j ∨ pref f b ≤ pref f j := by
  rcases le_total 0 (f j) with hp|hp
  · left
    rw [← sub_nonneg, pref_span f ha]
    apply sum_nonneg
    intro i hi
    rw [mem_range] at hi
    exact hp.trans (seq_anti step (by omega) (by omega))
  · right
    rw [← sub_nonpos, pref_span f hb]
    apply sum_nonpos
    intro i hi
    rw [mem_range] at hi
    exact (seq_anti step (by omega) (by omega)).trans hp

/-- Give the first term of every even row the same sign. -/
def side (h i : ℕ) : ℚ := (-1:ℚ)^(h+1) * raw (2*h) i

theorem side_flip (h i : ℕ) (hi : i ≤ 2*h) : side h (2*h-i) = side h i := by
  simp only [side, even_reflection h hi]

theorem side_mean {h : ℕ} (hh : 1 ≤ h) :
    2 * pref (side h) h + side h h = 0 := by
  have sm : pref (side h) (2*h+1) = 0 := by
    simp only [pref, side, ← Finset.mul_sum, raw_sum (by omega : 1 ≤ 2*h), mul_zero]
  have gap := pref_span (side h) (l:=h+1) (r:=2*h+1) (by omega)
  rw [show 2*h+1-(h+1)=h by omega, sm, pref_step] at gap
  have e : ∑ i ∈ range h, side h (h+1+i) = pref (side h) h := by
    rw [pref, ← sum_range_reflect (side h) h]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [show h-1-i=2*h-(h+1+i) by omega, side_flip _ _ (by omega)]
  rw [e] at gap
  linarith

theorem odd_pref {h : ℕ} (hh : 1 ≤ h) (i : ℕ) :
    (-1:ℚ)^(h+1) * raw (2*h+1) i = pref (side h) i := by
  have he : bernoulli (2*h+1) = 0 := (raw_zero _).symm.trans (odd_left hh)
  simp only [raw, he, zero_add, pref, side, ← Finset.mul_sum]

theorem side_drop {h : ℕ} (hh : 1 ≤ h) (i : ℕ) :
    side (h+1) i - side (h+1) (i+1) = pref (side h) i := by
  rw [← odd_pref hh i, side, side, show 2*(h+1)=2*h+1+1 by omega,
    pow_succ (-1:ℚ) (h+1), ← mul_sub, ← neg_sub, raw_step]
  ring

structure Shape (h : ℕ) : Prop where
  down : ∀ i < h, side h (i+1) ≤ side h i
  middle : side h h < 0
  positive : ∀ i, 1 ≤ i → i ≤ h → 0 < pref (side h) i

private theorem shape_of_down {h : ℕ} (hh : 1 ≤ h)
    (d : ∀ i < h, side h (i+1) ≤ side h i)
    (lt : side h h < side h 0) : Shape h := by
  have s := side_mean hh
  have hn : side h h < 0 := by
    by_contra! h'
    have hp : 0 < pref (side h) h := by
      apply sum_pos'
      · intro i hi
        exact h'.trans (seq_anti d (mem_range.mp hi).le le_rfl)
      · exact ⟨0, mem_range.mpr hh, h'.trans_lt lt⟩
    linarith
  have ht : 0 < pref (side h) h := by linarith
  have hz : 0 < side h 0 := by
    by_contra! h'
    have hnp : pref (side h) h ≤ 0 := by
      apply sum_nonpos
      intro i hi
      exact (seq_anti d (Nat.zero_le i) (mem_range.mp hi).le).trans h'
    linarith
  refine ⟨d, hn, fun i hi hi' => ?_⟩
  rcases pref_min d hi hi' le_rfl with v|v
  · have o : pref (side h) 1 = side h 0 := by simp [pref]
    exact hz.trans_le (o ▸ v)
  · exact ht.trans_le v

theorem side_shape {h : ℕ} (hh : 1 ≤ h) : Shape h := by
  induction h, hh using Nat.le_induction with
  | base =>
    have e : side 1 1 < side 1 0 := by
      have t := raw_step 1 0
      rw [raw_zero 1, bernoulli_one] at t
      norm_num [side]
      norm_num at t
      linarith
    apply shape_of_down le_rfl _ e
    intro i hi
    rw [show i=0 by omega]
    exact e.le
  | succ h hh ih =>
    have d : ∀ i < h+1, side (h+1) (i+1) ≤ side (h+1) i := by
      intro i hi
      rw [← sub_nonneg, side_drop hh]
      by_cases h0 : i=0
      · simp [h0]
      · exact (ih.positive i (by omega) (by omega)).le
    refine shape_of_down (by omega) d ?_
    have e := side_drop hh 1
    exact lt_of_le_of_lt (seq_anti d (show 2 ≤ h+1 by omega) le_rfl)
      ((sub_pos.mp (e.symm ▸ ih.positive 1 le_rfl hh)).trans_le (d 0 (by omega)))

#print axioms pref
#print axioms pref_zero
#print axioms pref_step
#print axioms pref_span
#print axioms pair_span
#print axioms seq_mono
#print axioms seq_anti
#print axioms pref_min
#print axioms side
#print axioms side_flip
#print axioms side_mean
#print axioms odd_pref
#print axioms side_drop
#print axioms Shape
#print axioms side_shape
end BernoulliClock
