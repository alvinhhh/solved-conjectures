import FoldAllSizes
import FoldBijection
import FoldCounts
import FoldPeriod

/-! Closed binomial sums for the two counts in Schneider and Tasnim's Table 1. -/

noncomputable section
namespace FoldGap

/-- Every individual strip, considered without the strips on the other axis,
must have weakly decreasing visit counts. -/
def stripCondition (d : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ i, i < d → ∀ j, j+1 < d → visits d (j+1) (a i) ≤ visits d j (a i)

def separateStrips (μ : YoungDiagram) (d : ℕ) : Prop :=
  stripCondition d (arms μ d) ∧ stripCondition d (legs μ d)

theorem separateStrips_iff {μ : YoungDiagram} {d : ℕ} (h : IsDurfee μ d) :
    separateStrips μ d ↔ ValidC μ d := by
  unfold ValidC decreasing
  rw [strip_gaps (arms_profile h), strip_gaps (legs_profile h)]
  rfl

def countP (n : ℕ) : ℕ :=
  Nat.card {μ : YoungDiagram // μ.card = n ∧
    ∃ d, IsDurfee μ d ∧ monotoneFold d (arms μ d) (legs μ d)}

def countC (n : ℕ) : ℕ :=
  Nat.card {μ : YoungDiagram // μ.card = n ∧ ∃ d, IsDurfee μ d ∧ separateStrips μ d}

/-- For each pair of residue words sum binomial coefficients over bounded
remainders. Only the first count includes forced periods in the base cost. -/
def termP (d n : ℕ) : ℕ :=
  ∑ a : Residue d × Residue d, weightedCount (price d) (commonPeriod d) (baseP a) n

def termC (d n : ℕ) : ℕ :=
  ∑ a : Admissible d × Admissible d, weightedCount (price d) (commonPeriod d) (baseC a) n

theorem fixedP {d : ℕ} (hd : 0 < d) (n : ℕ) :
    Finite {μ : YoungDiagram // IsDurfee μ d ∧ μ.card = n ∧ ValidP μ d} ∧
    Nat.card {μ : YoungDiagram // IsDurfee μ d ∧ μ.card = n ∧ ValidP μ d} = termP d n := by
  let _ : Nonempty (Slot d) := ⟨Sum.inl ⟨0, hd⟩⟩
  let e := (diagramParamEquiv d n).trans (periodEquivP d n)
  have hf := indexed_finite (price d) (period_pos hd) (price_dvd d) (@baseP d) n
  exact ⟨@Finite.of_equiv _ _ hf e.symm, (Nat.card_congr e).trans
    (indexed_card (price d) (period_pos hd) (price_dvd d) (@baseP d) n)⟩

theorem fixedC {d : ℕ} (hd : 0 < d) (n : ℕ) :
    Finite {μ : YoungDiagram // IsDurfee μ d ∧ μ.card = n ∧ separateStrips μ d} ∧
    Nat.card {μ : YoungDiagram // IsDurfee μ d ∧ μ.card = n ∧ separateStrips μ d} =
      termC d n := by
  let _ : Nonempty (Slot d) := ⟨Sum.inl ⟨0, hd⟩⟩
  let conv : {μ : YoungDiagram // IsDurfee μ d ∧ μ.card = n ∧ separateStrips μ d} ≃
      {μ : YoungDiagram // IsDurfee μ d ∧ μ.card = n ∧ ValidC μ d} :=
    Equiv.subtypeEquivRight fun μ =>
      ⟨fun h => ⟨h.1, h.2.1, (separateStrips_iff h.1).mp h.2.2⟩,
       fun h => ⟨h.1, h.2.1, (separateStrips_iff h.1).mpr h.2.2⟩⟩
  let e := conv.trans ((diagramSeparateEquiv d n).trans (periodEquivC d n))
  have hf := indexed_finite (price d) (period_pos hd) (price_dvd d) (@baseC d) n
  exact ⟨@Finite.of_equiv _ _ hf e.symm, (Nat.card_congr e).trans
    (indexed_card (price d) (period_pos hd) (price_dvd d) (@baseC d) n)⟩

/-- The empty diagram contributes once. In positive size the summation
limits are exactly the possible side lengths of a Durfee square. -/
theorem table_counts (n : ℕ) :
    countP n = (if n = 0 then 1 else ∑ d ∈ Finset.Icc 1 (Nat.sqrt n), termP d n) ∧
    countC n = (if n = 0 then 1 else ∑ d ∈ Finset.Icc 1 (Nat.sqrt n), termC d n) := by
  by_cases h : n = 0
  · subst n
    simp only [ite_true]
    exact ⟨durfee_zero ValidP ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩,
      durfee_zero separateStrips ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim,
        fun _ hi => (Nat.not_lt_zero _ hi).elim⟩⟩
  have hn := Nat.pos_of_ne_zero h
  simp only [h, ↓reduceIte]
  constructor
  · refine (durfee_sum ValidP hn (fun _ hd => (fixedP hd n).1)).trans ?_
    exact Finset.sum_congr rfl fun _ hd => (fixedP (Finset.mem_Icc.mp hd).1 n).2
  · refine (durfee_sum separateStrips hn (fun _ hd => (fixedC hd n).1)).trans ?_
    exact Finset.sum_congr rfl fun _ hd => (fixedC (Finset.mem_Icc.mp hd).1 n).2

end FoldGap

#print axioms FoldGap.table_counts
