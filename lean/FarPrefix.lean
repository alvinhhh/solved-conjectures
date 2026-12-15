import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card

/-! Branches in the order of nonincreasing integer edit weight. -/
namespace FarBasis
open Finset

def batch (n q j : ℕ) : Finset (Finset ℕ) :=
  powersetCard j (range (min n (q*j)))

theorem batch_count (n q j : ℕ) :
    (batch n q j).card ≤ (q*j).choose j := by
  rw [batch,card_powersetCard,card_range]
  exact Nat.choose_le_choose j (min_le_right _ _)

def above (w : ℕ → ℕ) (l : ℕ) (s : Finset ℕ) := s.filter fun i => l < w i

theorem weight_layers (w : ℕ → ℕ) (m : ℕ) (s : Finset ℕ)
    (bound : ∀ i ∈ s, w i ≤ m) :
    ∑ i ∈ s, w i = ∑ l ∈ range m, (above w l s).card := by
  have at_i (i : ℕ) (h : i ∈ s) : w i = ∑ l ∈ range m, if l < w i then 1 else 0 := by
    have filt : (range m).filter (fun l => l < w i) = range (w i) := by
      ext l
      have := bound i h
      simp only [mem_filter,mem_range]
      omega
    rw [← sum_filter,filt]
    simp
  rw [sum_congr rfl at_i, sum_comm]
  exact sum_congr rfl fun l _ => by rw [← sum_filter]; simp [above]

/-- Every heavy edit set contains one of the enumerated batches.
The batch size is charged to the number of *new* edits. -/
theorem survives {n q m : ℕ} (w : ℕ → ℕ) (s : Finset ℕ)
    (sub : s ⊆ range n) (sorted : ∀ i j, i ≤ j → j < n → w j ≤ w i)
    (bound : ∀ i ∈ range n, w i ≤ m)
    (heavy : (∑ i ∈ range n, w i) < q * ∑ i ∈ s, w i) :
    ∃ j, 0 < j ∧ j ≤ s.card ∧ ∃ t ∈ batch n q j, t ⊆ s := by
  rw [weight_layers w m _ bound,weight_layers w m s (fun i h => bound i (sub h)),mul_sum] at heavy
  obtain ⟨l,_,hl⟩ : ∃ l ∈ range m, (above w l (range n)).card < q*(above w l s).card := by
    by_contra! h
    exact (sum_le_sum h).not_gt heavy
  let t := above w l s
  have ts : t ⊆ s := filter_subset _ _
  have nonempty : 0 < t.card := Nat.pos_of_ne_zero (by
    intro he
    change _ < q*t.card at hl
    rw [he,mul_zero] at hl
    omega)
  refine ⟨t.card,nonempty,card_le_card ts,t,mem_powersetCard.mpr ⟨?_,rfl⟩,ts⟩
  intro i hi
  have hin := mem_range.mp (sub (ts hi))
  have sm : range (i+1) ⊆ above w l (range n) := by
    intro j hj
    have le : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
    exact mem_filter.mpr ⟨mem_range.mpr (le.trans_lt hin),
      (mem_filter.mp hi).2.trans_le (sorted j i le hin)⟩
  have le := card_le_card sm
  rw [card_range] at le
  exact mem_range.mpr (lt_min hin (lt_of_le_of_lt (Nat.le_succ i) (le.trans_lt hl)))

end FarBasis

#print axioms FarBasis.batch
#print axioms FarBasis.batch_count
#print axioms FarBasis.above
#print axioms FarBasis.weight_layers
#print axioms FarBasis.survives
