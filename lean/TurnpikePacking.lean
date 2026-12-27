import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
set_option warningAsError true

namespace ServiceTurnpike
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Jobs that still require service. -/
def active (d : ι → ℕ) : Finset ι := univ.filter (fun i => 0 < d i)

/-- The demands left by running a set of distinct jobs for one slot. -/
def debit (d : ι → ℕ) (S : Finset ι) (i : ι) : ℕ :=
  d i - if i ∈ S then 1 else 0

/-- A deterministic schedule of length at most `t` that runs as many
distinct jobs as possible in every slot. -/
def packed (m : ℕ) (d : ι → ℕ) : ℕ → Prop
  | 0 => ∀ i, d i = 0
  | t+1 => ∃ S : Finset ι, S ⊆ active d ∧ S.card = min m (active d).card ∧
      packed m (debit d S) t

variable {d : ι → ℕ} {S : Finset ι} {m t a : ℕ}

omit [DecidableEq ι] in
theorem active_iff {i : ι} : i ∈ active d ↔ 0 < d i := by
  simp [active]

theorem debit_sum (h : S ⊆ active d) :
    (∑ i, debit d S i) + S.card = ∑ i, d i := by
  have he : S.card = ∑ i, if i ∈ S then (1 : ℕ) else 0 := by
    rw [← sum_filter]
    simp
  rw [he, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  exact Nat.sub_add_cancel (by
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      exact active_iff.mp (h hi)
    · rw [ite_eq_right hi]
      exact Nat.zero_le _)

omit [DecidableEq ι] in
private theorem at_most (hd : ∀ i, d i ≤ t) : (∑ i, d i) ≤ (active d).card * t := by
  have e : (active d).card * t = ∑ i, if 0 < d i then t else 0 := by
    rw [← sum_filter]
    simp [active]
  rw [e]
  refine sum_le_sum ?_
  intro i _
  specialize hd i
  split <;> omega

omit [DecidableEq ι] in
private theorem deadlines (h : (∑ i, d i) ≤ m * (t+1)) :
    (univ.filter (fun i => d i = t+1)).card ≤ m := by
  have e : (univ.filter (fun i => d i = t+1)).card * (t+1) =
      ∑ i, if d i = t+1 then t+1 else 0 := by
    rw [← sum_filter]
    simp
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos t)
  rw [e]
  refine le_trans (sum_le_sum ?_) h
  intro i _
  split <;> omega

/-- The maximum demand and total work inequalities suffice, even when
avoidable idle machines are forbidden. -/
theorem can_pack (hd : ∀ i, d i ≤ t) (hw : (∑ i, d i) ≤ m*t) : packed m d t := by
  induction t generalizing d with
  | zero =>
    rw [packed]
    intro i
    exact Nat.eq_zero_of_le_zero (hd i)
  | succ t ih =>
    let D := univ.filter (fun i => d i = t+1)
    have hsub : D ⊆ active d := by
      intro i hi
      have e := (mem_filter.mp hi).2
      exact active_iff.mpr (by omega)
    obtain ⟨S,hDS,hSA,hc⟩ := exists_subsuperset_card_eq hsub
      (le_min (deadlines hw) (card_le_card hsub)) (min_le_right _ _)
    rw [packed]
    refine ⟨S, hSA, hc, ih ?_ ?_⟩
    · intro i
      specialize hd i
      unfold debit
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi]
        omega
      · have hn : d i ≠ t+1 := fun he => hi (hDS (mem_filter.mpr ⟨mem_univ i, he⟩))
        rw [ite_eq_right hi]
        omega
    · have he := debit_sum hSA
      by_cases hm : m ≤ (active d).card
      · rw [min_eq_left hm] at hc
        rw [Nat.mul_succ] at hw
        omega
      · rw [min_eq_right (by omega)] at hc
        have h1 := at_most hd
        have h2 := Nat.mul_le_mul_right t (show (active d).card ≤ m by omega)
        rw [Nat.mul_succ] at h1
        omega

/-- A prescribed full first slot works if the original demands individually
fit in the remaining slots and the total demand exactly fills all slots. -/
theorem prescribed_first (hs : S ⊆ active d) (hc : S.card = m)
    (hd : ∀ i, d i ≤ t) (hw : (∑ i, d i) = m*(t+1)) :
    packed m (debit d S) t := by
  refine can_pack (fun i => le_trans (Nat.sub_le _ _) (hd i)) ?_
  have e := debit_sum hs
  rw [Nat.mul_succ] at hw
  omega

/-- With `d i` the deficit from freshness, a minimizing profile stays
minimizing after any full preparation step is undone. Such a profile
can always be selected with strictly fewer than `m` positive deficits. -/
theorem small_reserve (hm : 0 < m) (good : (ι → ℕ) → Prop)
    (closed : ∀ d, good d → ∀ S : Finset ι, S ⊆ active d → S.card = m →
      good (debit d S)) (hd : good d) :
    ∃ e, good e ∧ (active e).card < m := by
  suffices h : ∀ N : ℕ, ∀ f, good f → (∑ i, f i) ≤ N →
      ∃ e, good e ∧ (active e).card < m from h _ d hd le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro f hf hn
    by_cases hc : (active f).card < m
    · exact ⟨f, hf, hc⟩
    obtain ⟨S, hS, he⟩ := exists_subset_card_eq (le_of_not_gt hc)
    have hs := debit_sum hS
    exact ih (∑ i, debit f S i) (by omega) (debit f S) (closed f hf S hS he) le_rfl

#print axioms active
#print axioms debit
#print axioms packed
#print axioms active_iff
#print axioms debit_sum
#print axioms can_pack
#print axioms prescribed_first
#print axioms small_reserve

end ServiceTurnpike
