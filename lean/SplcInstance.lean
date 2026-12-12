import SplcAlphabet
import SplcSupport
import SplcInput

/-! One rational input construction for the sparse game and its copies.
The second segment fills exactly the rest of the new budget box. -/
namespace ThresholdMarket

open SplcMarket

def funds (V E C : Type) [Fintype V] [Fintype E] [Fintype C] :=
  ∑ i : Person V E × C, pocket i.1

theorem funds_eq (V E C : Type) [Fintype V] [Fintype E] [Fintype C] :
    (funds V E C : ℝ) = Fintype.card C * money V E := by
  simp [funds, money, Rat.cast_sum, Fintype.sum_prod_type, pocket_eq,
    mul_add, Finset.mul_sum]

namespace Graph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (C : Type) [Fintype C]

def table : Table (Person V E × C) (Good V E × C) Bool where
  B := funds V E C
  budget i := pocket i.1
  len _ k := if k then funds V E C - 1 else 1
  slope i j k := G.rate i.1 j.1 k

theorem table_alphabet (i : Person V E × C) (j : Good V E × C) (k : Bool) :
    (G.table C).budget i ∈ budgets ∧ (G.table C).slope i j k ∈ allRates :=
  ⟨pocket_mem _, G.rate_mem _ _ _⟩

omit [Fintype V] in
theorem rate_eq (i : Person V E) (j : Good V E) (k : Bool) :
    (G.rate i j k : ℝ) = if k then line G i j else line G i j + kink G i j := by
  cases k <;> simp [rate,G.base_eq,G.extra_eq]

omit [DecidableEq E] in
theorem budget_bound [Nonempty C] (G : Graph V E) : 1 < funds V E C := by
  have h : (1:ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos (α := C)
  have hm := (legal G).high
  have ht := (mul_le_mul_of_nonneg_right h (zero_lt_one.trans hm).le)
  rw [one_mul] at ht
  have hs := hm.trans_le ht
  rwa [← funds_eq, ← Rat.cast_one (α := ℝ), Rat.cast_lt] at hs

theorem table_valid [Nonempty C] : (G.table C).Valid where
  positive i := by
    change 0 < pocket i.1
    apply (Rat.cast_pos (K := ℝ)).mp
    rw [pocket_eq]
    exact budget_pos _
  total := rfl
  nonneg j k := by
    cases k
    · exact zero_le_one
    · exact sub_nonneg.mpr (G.budget_bound C).le
  capacity j := by
    rw [Fintype.sum_bool]
    exact sub_add_cancel _ _
  slopes i j k := by
    apply (Rat.cast_nonneg (K := ℝ)).mp
    change 0 ≤ (G.rate i.1 j.1 k : ℝ)
    rw [G.rate_eq]
    obtain ⟨hl,hk⟩ := (legal G).slopes i.1 j.1
    split
    · exact hl
    · exact add_nonneg hl hk
  decreasing i j := by
    intro a b hab
    apply (Rat.cast_le (K := ℝ)).mp
    change (G.rate i.1 j.1 b : ℝ) ≤ (G.rate i.1 j.1 a : ℝ)
    rw [G.rate_eq,G.rate_eq]
    cases a <;> cases b <;> simp_all
    · exact kink_nonneg G _ _
    · exact False.elim ((by decide : ¬true ≤ false) hab)

theorem buyer_tail (i : Person V E × C) :
    ∃ j, 0 < (G.table C).slope i j true := by
  obtain ⟨j,h,_⟩ := (legal G).full i.1
  refine ⟨(j,i.2),(Rat.cast_pos (K := ℝ)).mp ?_⟩
  change 0 < (G.rate i.1 j true : ℝ)
  simp only [G.rate_eq, ↓reduceIte]
  exact lt_of_lt_of_le (by norm_num [R]) h

theorem good_tail (ho : ∀ v, ∃ e, G.tail e = v) (j : Good V E × C) :
    ∃ i, 0 < (G.table C).slope i j true := by
  obtain ⟨i,h⟩ := covered_tails G ho j.1
  refine ⟨(i,j.2),(Rat.cast_pos (K := ℝ)).mp ?_⟩
  change 0 < (G.rate i j.1 true : ℝ)
  simp only [G.rate_eq, ↓reduceIte]
  exact h

/-- With one copy the actual input table has both claimed degree bounds. -/
theorem sparse :
    (∀ i, ∃ s : Finset (Good V E × Unit), s.card ≤ 3 ∧
      ∀ j, j ∉ s → ∀ k, (G.table Unit).slope i j k = 0) ∧
    (∀ j, ∃ s : Finset (Person V E × Unit), s.card ≤ 5 ∧
      ∀ i, i ∉ s → ∀ k, (G.table Unit).slope i j k = 0) := by
  constructor
  · rintro ⟨i,_⟩
    refine ⟨(G.projects i).image (fun j => (j,())), Finset.card_image_le.trans
      (G.projects_bound _), ?_⟩
    rintro ⟨j,_⟩ hj k
    obtain ⟨hl,hk⟩ := G.outside_projects i j
      (fun hm => hj (Finset.mem_image.mpr ⟨_,hm,rfl⟩))
    apply (Rat.cast_eq_zero (α := ℝ)).mp
    change (G.rate i j k : ℝ) = 0
    simp [G.rate_eq,hl,hk]
  · rintro ⟨j,_⟩
    refine ⟨(G.buyers j).image (fun i => (i,())),Finset.card_image_le.trans
      (G.buyers_bound _), ?_⟩
    rintro ⟨i,_⟩ hi k
    obtain ⟨hl,hk⟩ := G.outside_buyers i j
      (fun hm => hi (Finset.mem_image.mpr ⟨_,hm,rfl⟩))
    apply (Rat.cast_eq_zero (α := ℝ)).mp
    change (G.rate i j k : ℝ) = 0
    simp [G.rate_eq,hl,hk]

end Graph
end ThresholdMarket

#print axioms ThresholdMarket.funds
#print axioms ThresholdMarket.funds_eq
#print axioms ThresholdMarket.Graph.table
#print axioms ThresholdMarket.Graph.table_alphabet
#print axioms ThresholdMarket.Graph.rate_eq
#print axioms ThresholdMarket.Graph.budget_bound
#print axioms ThresholdMarket.Graph.table_valid
#print axioms ThresholdMarket.Graph.buyer_tail
#print axioms ThresholdMarket.Graph.good_tail
#print axioms ThresholdMarket.Graph.sparse
