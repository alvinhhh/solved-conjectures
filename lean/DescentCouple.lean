import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

namespace DescentCouple

variable {n : ℕ} {p q f g : ℕ → ℝ}

/-- Split each source weight into mass staying at its index and mass moving one step. -/
theorem coupling
    (hp : ∑ i ∈ range (n + 1), p i = 1)
    (hq : ∑ i ∈ range (n + 1), q i = 1)
    (hprefix : ∀ i ≤ n, (∑ l ∈ range i, p l) ≤ (∑ l ∈ range (i + 1), q l) ∧
      (∑ l ∈ range (i + 1), q l) ≤ ∑ l ∈ range (i + 1), p l) :
    ∃ a b : ℕ → ℝ, (∀ i ≤ n, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i = p i) ∧
      b n = 0 ∧ ∀ u : ℕ → ℝ, (∑ i ∈ range (n + 1), q i * u i) =
        ∑ i ∈ range (n + 1), (a i * u i + b i * u (i + 1)) := by
  let P := fun i => ∑ l ∈ range i, p l
  let Q := fun i => ∑ l ∈ range i, q l
  let h := fun i => P i - Q i
  let a := fun i => Q (i + 1) - P i
  have hzero : h 0 = 0 := by simp [h, P, Q]
  have hend : h (n + 1) = 0 := by simp only [h, P, Q, hp, hq, sub_self]
  refine ⟨a, fun i => h (i + 1), ?_, hend, ?_⟩
  · intro i hi
    refine ⟨sub_nonneg.mpr (hprefix i hi).1, sub_nonneg.mpr (hprefix i hi).2, ?_⟩
    change Q (i + 1) - P i + (P (i + 1) - Q (i + 1)) = p i
    rw [add_comm, sub_add_sub_cancel]
    dsimp only [P]
    rw [sum_range_succ, add_sub_cancel_left]
  · intro u
    have hqstep (i : ℕ) : q i = a i + h i := by
      change q i = Q (i + 1) - P i + (P i - Q i)
      rw [sub_add_sub_cancel]
      dsimp only [Q]
      rw [sum_range_succ, add_sub_cancel_left]
    have shift := (sum_range_succ (fun i => h i * u i) (n + 1)).symm.trans
      (sum_range_succ' (fun i => h i * u i) (n + 1))
    simp only [hzero, hend, zero_mul, add_zero] at shift
    calc
      _ = ∑ i ∈ range (n + 1), (a i * u i + h i * u i) := by
        apply sum_congr rfl
        intro i _
        rw [hqstep i, add_mul]
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, shift]

theorem edgeBounds {a b w : ℝ} {i : ℕ} (hi : i ≤ n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : a + b = w) (hlast : i = n → b = 0)
    (hf : f i ≤ g i) (hs : i < n → f i ≤ g (i + 1)) :
    w * f i ≤ a * g i + b * g (i + 1) ∧
    (0 < w → f i < g i → (i < n → f i < g (i + 1)) →
      w * f i < a * g i + b * g (i + 1)) := by
  have hright : b * f i ≤ b * g (i + 1) := by
    rcases lt_or_eq_of_le hi with hlt | heq
    · exact mul_le_mul_of_nonneg_left (hs hlt) hb
    · simp [hlast heq]
  rw [← hw, add_mul]
  refine ⟨add_le_add (mul_le_mul_of_nonneg_left hf ha) hright, ?_⟩
  intro hpos hstrict hnext
  rcases lt_or_eq_of_le ha with hapos | hazero
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hstrict hapos) hright
  · rw [← hazero, zero_add] at hpos
    have hlt : i < n := lt_of_le_of_ne hi (fun e => hpos.ne' (hlast e))
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hf ha)
      (mul_lt_mul_of_pos_left (hnext hlt) hpos)

theorem expectation_le
    (hp : ∑ i ∈ range (n + 1), p i = 1)
    (hq : ∑ i ∈ range (n + 1), q i = 1)
    (hprefix : ∀ i ≤ n, (∑ l ∈ range i, p l) ≤ (∑ l ∈ range (i + 1), q l) ∧
      (∑ l ∈ range (i + 1), q l) ≤ ∑ l ∈ range (i + 1), p l)
    (hf : ∀ i ≤ n, f i ≤ g i) (hs : ∀ i < n, f i ≤ g (i + 1)) :
    (∑ i ∈ range (n + 1), p i * f i) ≤ ∑ i ∈ range (n + 1), q i * g i := by
  obtain ⟨a, b, hab, hb, he⟩ := coupling hp hq hprefix
  rw [he g]
  apply sum_le_sum
  intro i hi
  have hin := Nat.le_of_lt_succ (mem_range.mp hi)
  obtain ⟨ha, hb', hw⟩ := hab i hin
  exact (edgeBounds (f := f) (g := g) hin ha hb' hw (fun e => e.symm ▸ hb) (hf i hin) (hs i)).1

theorem expectation_lt
    (hp : ∑ i ∈ range (n + 1), p i = 1)
    (hq : ∑ i ∈ range (n + 1), q i = 1)
    (hprefix : ∀ i ≤ n, (∑ l ∈ range i, p l) ≤ (∑ l ∈ range (i + 1), q l) ∧
      (∑ l ∈ range (i + 1), q l) ≤ ∑ l ∈ range (i + 1), p l)
    (hf : ∀ i ≤ n, f i ≤ g i) (hs : ∀ i < n, f i ≤ g (i + 1))
    (hstrict : ∃ i ≤ n, 0 < p i ∧ f i < g i ∧ (i < n → f i < g (i + 1))) :
    (∑ i ∈ range (n + 1), p i * f i) < ∑ i ∈ range (n + 1), q i * g i := by
  obtain ⟨a, b, hab, hb, he⟩ := coupling hp hq hprefix
  rw [he g]
  apply sum_lt_sum
  · intro i hi
    have hin := Nat.le_of_lt_succ (mem_range.mp hi)
    obtain ⟨ha, hb', hw⟩ := hab i hin
    exact (edgeBounds (f := f) (g := g) hin ha hb' hw (fun e => e.symm ▸ hb) (hf i hin) (hs i)).1
  · obtain ⟨i, hi, hpos, hlt, hnext⟩ := hstrict
    obtain ⟨ha, hb', hw⟩ := hab i hi
    exact ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi),
      (edgeBounds (f := f) (g := g) hi ha hb' hw (fun e => e.symm ▸ hb) (hf i hi) (hs i)).2 hpos hlt hnext⟩

end DescentCouple
