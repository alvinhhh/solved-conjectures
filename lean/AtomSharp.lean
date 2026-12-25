import AtomBounds

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace LatticeAtom
open Finset

/-- An anti-diagonal X-ray of a doubly stochastic k by k matrix. -/
def Realizable (k : ℕ) (x : ℕ → ℝ) : Prop :=
  ∃ P : ℕ → ℕ → ℝ,
    (∀ i < k, ∀ j < k, 0 ≤ P i j) ∧
    (∀ i < k, ∑ j ∈ range k, P i j = 1) ∧
    (∀ j < k, ∑ i ∈ range k, P i j = 1) ∧
    ∀ t, x t = ∑ i ∈ range k, ∑ j ∈ range k, if i+j = t then P i j else 0

def price (i : ℕ) : ℕ := (if i = 1 then 1 else 0) + (i-2)

def test (t : ℕ) : ℕ := (if t = 1 ∨ t = 3 then 1 else 0) + (t-4)

private theorem pointwise (i j : ℕ) : (test (i+j) : ℝ) ≤ (price i : ℝ) + price j := by
  norm_cast
  unfold test price
  split_ifs <;> omega

variable {k : ℕ} {x : ℕ → ℝ}

theorem price_bound (h : Realizable k x) :
    total k x (fun t => test t) ≤ 2 * (∑ i ∈ range k, (price i : ℝ)) := by
  obtain ⟨P,hp,hr,hc,ht⟩ := h
  have hexp : total k x (fun t => test t) =
      ∑ i ∈ range k, ∑ j ∈ range k, P i j * test (i+j) := by
    unfold total
    simp_rw [ht, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have hij : i+j ∈ range (2*k-1) := by
      rw [mem_range] at hi hj ⊢
      omega
    simp only [ite_mul, zero_mul, sum_ite_eq, ite_eq_left hij]
  rw [hexp]
  calc
    _ ≤ ∑ i ∈ range k, ∑ j ∈ range k,
        (P i j * (price i : ℝ) + P i j * (price j : ℝ)) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (pointwise i j) (hp i (mem_range.mp hi) j (mem_range.mp hj))
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => P i j * (price j : ℝ)), two_mul]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        rw [← sum_mul, hr i (mem_range.mp hi), one_mul]
      · refine sum_congr rfl fun j hj => ?_
        rw [← sum_mul, hc j (mem_range.mp hj), one_mul]

/-- The gap is independent of the grid size in count units. -/
theorem excess (hk : 3 ≤ k) (e : ℝ) :
    total k (witness k e) (fun t => test t) =
      2 * (∑ i ∈ range k, (price i : ℝ)) + 2*e := by
  have htail : (∑ i ∈ Ico 3 k, (test (2*i) : ℝ)) =
      2 * (∑ i ∈ Ico 3 k, (price i : ℝ)) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hh := mem_Ico.mp hi
    norm_cast
    unfold test price
    split_ifs <;> omega
  rw [total_witness hk, htail, ← sum_range_add_sum_Ico (fun i => (price i : ℝ)) hk]
  norm_num [sum_range_succ, test, price]
  ring

theorem impossible (hk : 3 ≤ k) {e : ℝ} (he : 0 < e) :
    ¬Realizable k (witness k e) := by
  intro h
  have hh := price_bound h
  rw [excess hk] at hh
  linarith

/-- The ordinary criterion fails for any cap larger than one, on each grid k ≥ 3.
For k ≥ 4 the same example passes the folded criterion as well. -/
theorem sharp (hk : 3 ≤ k) {c : ℝ} (hc : 1 < c) :
    ∃ x : ℕ → ℝ, Counts k c x ∧ Ordinary k x ∧ (4 ≤ k → Folded k x) ∧ ¬Realizable k x := by
  let e := min (1/4 : ℝ) ((c-1)/2)
  have he : 0 < e := lt_min (by norm_num) (by linarith)
  have hs : e < 1/2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hb : 1+e < c := by
    have : e ≤ (c-1)/2 := min_le_right _ _
    linarith
  exact ⟨witness k e, counts hk he.le hs.le hb.le, ordinary hk he.le hs.le, fun h => folded h he.le,
    impossible hk he⟩

end LatticeAtom

#print axioms LatticeAtom.Realizable
#print axioms LatticeAtom.price
#print axioms LatticeAtom.test
#print axioms LatticeAtom.price_bound
#print axioms LatticeAtom.excess
#print axioms LatticeAtom.impossible
#print axioms LatticeAtom.sharp
