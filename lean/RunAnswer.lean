import RunCapacity
import RunSlots
import RunSmall
import RunBaseCost
import RunOverflow
import RunFour

/-! The sharp normalized total run length, over arbitrary alphabets. -/
namespace RunLength
open Finset
variable {α : Type*}

theorem overflow_total (w : ℕ → α) (n : ℕ) :
    (∑ r ∈ runs w n, excess n r.p) ≤ overflowCost n := by
  calc
    _ = ∑ r ∈ runs w n, ∑ p ∈ Icc 2 (n/2), if r.p = p then excess n p else 0 := by
      apply sum_congr rfl
      intro r hr
      obtain ⟨_, hb, hp, hroom⟩ := (mem_runs.mp hr).bounds
      rw [sum_ite_eq]
      split
      · rfl
      · rename_i h
        rw [mem_Icc] at h
        unfold excess threshold
        omega
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro p hp
      rw [← sum_filter, sum_const_nat (m := excess n p) (fun _ _ => rfl)]
      exact Nat.mul_le_mul_right _ (capacity (w := w) (n := n) (p := p)
        (by have := mem_Icc.mp hp; omega))

theorem cost_bound (w : ℕ → α) (n : ℕ) :
    total w n ≤ markCost n + overflowCost n + windowsBound n := by
  exact (marked_total w n).trans (Nat.add_le_add
    (Nat.add_le_add_left (overflow_total w n) _) (square_total w n))

theorem strict_bound (w : ℕ → α) {n : ℕ} (hn : 0 < n) (h₂ : n ≠ 2) :
    2 * total w n < n^2 := by
  by_cases h₄ : n = 4
  · subst n
    have := four w
    omega
  have hb := cost_bound w n
  by_cases h : n < 33
  · have := short_cost hn h h₂ h₄
    omega
  let x := (n-33)/7
  let r := (n-33)%7
  have hr : r ≤ 6 := by unfold r; omega
  have he : n = 33+7*x+r := by unfold x r; omega
  have ht := tail_finish x r hr (overflow_estimate x r hr)
  rw [← he] at ht
  have := window_estimate n
  omega

theorem two [DecidableEq α] (w : ℕ → α) : total w 2 = if w 0 = w 1 then 2 else 0 := by
  classical
  let t : Segment := ⟨0, 2, 1⟩
  have he (r : Segment) (hr : r ∈ runs w 2) : r = t ∧ w 0 = w 1 := by
    obtain ⟨_, hb, hp, hroom⟩ := (mem_runs.mp hr).bounds
    have h : r = t := by
      cases r
      simp only [t, Segment.mk.injEq] at *
      omega
    subst r
    exact ⟨rfl, (mem_runs.mp hr).per 0 le_rfl (by decide)⟩
  unfold total
  split
  · rename_i h
    have ht : t ∈ runs w 2 := by
      apply mem_runs.mpr
      refine ⟨by decide, by decide, le_rfl, ?_, fun j hj _ => hj, ?_, ?_⟩
      · intro i hi hi'
        change i + 1 < 2 at hi'
        have : i = 0 := by omega
        subst i
        exact h
      · exact fun h' => (Nat.lt_irrefl _ h').elim
      · exact fun h' => (Nat.lt_irrefl _ h').elim
    have hs : runs w 2 = {t} :=
      eq_singleton_iff_unique_mem.mpr ⟨ht, fun r hr => (he r hr).1⟩
    rw [hs, sum_singleton]
    rfl
  · rename_i h
    have hs : runs w 2 = ∅ := eq_empty_iff_forall_notMem.mpr fun r hr => h (he r hr).2
    rw [hs, sum_empty]

/-- The maximum over all nonempty words of all lengths is 1/2. Its maximizers
are exactly the words of length two with equal letters. -/
theorem sharp_bound (w : ℕ → α) {n : ℕ} (hn : 0 < n) :
    2 * total w n ≤ n^2 ∧ (2 * total w n = n^2 ↔ n = 2 ∧ w 0 = w 1) := by
  classical
  by_cases h : n = 2
  · subst n
    rw [two]
    split <;> simp_all
  have hs := strict_bound w hn h
  exact ⟨hs.le, iff_of_false hs.ne (fun he => h he.1)⟩

theorem attained (a : α) : total (fun _ => a) 2 = 2 := by
  classical
  simp [two]

end RunLength
