import SplcMap

/-! Candidate multipliers in fractional knapsack. Free segments contribute
zero to both spending tests, even when their slopes are positive. -/
noncomputable section
namespace SplcMarket

structure Sack (A : Type) where
  len : A → ℝ
  price : A → ℝ
  rate : A → ℝ
  budget : ℝ
  len_nonneg : ∀ i, 0 ≤ len i
  price_nonneg : ∀ i, 0 ≤ price i
  rate_nonneg : ∀ i, 0 ≤ rate i
  budget_nonneg : 0 ≤ budget

namespace Sack
variable {A : Type} [Fintype A] (S : Sack A)

def multipliers : Finset ℝ :=
  insert 0 (Finset.univ.image fun i => S.rate i / S.price i)

def strict (r : ℝ) (i : A) :=
  if r * S.price i < S.rate i then S.len i else 0

def weak (r : ℝ) (i : A) :=
  if r * S.price i ≤ S.rate i then S.len i else 0

def spending (a : A → ℝ) := ∑ i, S.price i * a i

theorem zero_mem : 0 ∈ S.multipliers := Finset.mem_insert_self _ _

theorem rate_mem (i : A) : S.rate i / S.price i ∈ S.multipliers :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem multiplier_nonneg {r : ℝ} (h : r ∈ S.multipliers) : 0 ≤ r := by
  rcases Finset.mem_insert.mp h with rfl | h
  · exact le_rfl
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact div_nonneg (S.rate_nonneg i) (S.price_nonneg i)

theorem count_multipliers : S.multipliers.card ≤ Fintype.card A + 1 := by
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans_eq Finset.card_univ) _)

private theorem max_spending (r : ℝ) (hr : ∀ y ∈ S.multipliers, y ≤ r) :
    S.spending (S.strict r) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rcases (S.price_nonneg i).eq_or_lt with h | h
  · exact mul_eq_zero_of_left h.symm _
  have hl := (div_le_iff₀ h).mp (hr _ (S.rate_mem i))
  simp [strict, not_lt.mpr hl]

private theorem consecutive {r t : ℝ}
    (h : ∀ z ∈ S.multipliers, z < r → z ≤ t) :
    S.spending (S.strict t) ≤ S.spending (S.weak r) := by
  apply Finset.sum_le_sum
  intro i _
  rcases (S.price_nonneg i).eq_or_lt with hi | hi
  · rw [← hi,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ hi.le
  unfold strict weak
  split_ifs with ht hr
  · exact le_rfl
  · have hz := h _ (S.rate_mem i) ((div_lt_iff₀ hi).mpr (lt_of_not_ge hr))
    exact (not_lt.mpr ((div_le_iff₀ hi).mp hz) ht).elim
  · exact S.len_nonneg i
  · exact le_rfl

/-- Strictly profitable items fit, and weakly profitable items exhaust the
budget unless the minimizing multiplier is zero. -/
theorem threshold :
    ∃ r ∈ S.multipliers, S.spending (S.strict r) ≤ S.budget ∧
      (r = 0 ∨ S.budget ≤ S.spending (S.weak r)) := by
  let m := S.multipliers
  let good := m.filter fun r => S.spending (S.strict r) ≤ S.budget
  have hm : m.Nonempty := ⟨0,S.zero_mem⟩
  have hn : good.Nonempty := by
    refine ⟨m.max' hm,Finset.mem_filter.mpr ⟨Finset.max'_mem _ _,?_⟩⟩
    rw [S.max_spending _ (fun z hz => Finset.le_max' m z hz)]
    exact S.budget_nonneg
  let r := good.min' hn
  obtain ⟨hr,hs⟩ := Finset.mem_filter.mp (good.min'_mem hn)
  refine ⟨r,hr,hs,?_⟩
  rcases (S.multiplier_nonneg hr).eq_or_lt with h | h
  · exact Or.inl h.symm
  right
  let prev := m.filter (· < r)
  have hne : prev.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨S.zero_mem,h⟩⟩
  let t := prev.max' hne
  obtain ⟨ht,hl⟩ := Finset.mem_filter.mp (prev.max'_mem hne)
  have hlarge : S.budget < S.spending (S.strict t) := by
    by_contra! hv
    exact (not_lt_of_ge (Finset.min'_le good t (Finset.mem_filter.mpr ⟨ht,hv⟩))) hl
  exact hlarge.le.trans (S.consecutive (fun z hz hp =>
    Finset.le_max' prev z (Finset.mem_filter.mpr ⟨hz,hp⟩)))

end Sack
end SplcMarket
end

#print axioms SplcMarket.Sack
#print axioms SplcMarket.Sack.multipliers
#print axioms SplcMarket.Sack.strict
#print axioms SplcMarket.Sack.weak
#print axioms SplcMarket.Sack.spending
#print axioms SplcMarket.Sack.zero_mem
#print axioms SplcMarket.Sack.rate_mem
#print axioms SplcMarket.Sack.multiplier_nonneg
#print axioms SplcMarket.Sack.count_multipliers
#print axioms SplcMarket.Sack.threshold
