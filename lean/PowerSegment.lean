import PowerStage
import PowerBudget
import PowerTransfer
import PowerBill

/-! Local data for a decomposition of the initial orders. The stage bound
uses the two defining periods. In each gap a list records every newly
starting interval, with repetitions allowed for equal endpoints. -/
namespace RationalPower.Balance

def PairData (b cost : ℕ → ℝ) (x y v : ℕ) : Prop :=
  ∀ j ∈ Finset.Ico x v, 1 ≤ b j ∧
    cost j ≤ charge j x + charge j y + (b j - 1) * mid j / 2

def GapData (φ : ℝ) (b cost : ℕ → ℝ) (s X Y : ℕ) : Prop :=
  ∃ old fresh : List (ℕ × ℕ),
    (∀ z ∈ fresh, 0 < z.1 ∧ s ≤ z.1) ∧
    ∀ j ∈ Finset.Ico s X,
      cost j ≤ bill old charge j + bill fresh charge j ∧
      SlackData φ s Y j (allot φ b j - (bill old charge j + bill fresh q j))

inductive Segment (φ : ℝ) (b cost : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ → Prop
  | full {x y : ℕ} (hy : 0 < y) (hxy : y ≤ x) (h : PairData b cost x y (x+y)) :
      Segment φ b cost x (x+y) (B φ x y) (R φ (x+y : ℕ) y)
  | trunc {x y v : ℕ} (hy : 0 < y) (hxy : y ≤ x) (hx : x ≤ v) (hv : v ≤ x+y)
      (h : PairData b cost x y v) : Segment φ b cost x v (B φ x y) 0
  | gap {s X y Y : ℕ} (hs : s = 0 ∨ 2 ≤ s) (hx : s ≤ X) (hy : y ≤ Y)
      (hc : Y + y ≤ s ∨ s + y ≤ X) (h : GapData φ b cost s X Y) :
      Segment φ b cost s X (R φ s y) (B φ X Y)
  | last {s X y : ℕ} (hx : s ≤ X) (h : GapData φ b cost s X X) :
      Segment φ b cost s X (R φ s y) 0

private theorem pair_pay {φ : ℝ} (hp : 1 < φ) (he : φ^2 = φ+1)
    {b cost : ℕ → ℝ} {x y v : ℕ} (h : PairData b cost x y v) :
    isum x v cost - isum x v (allot φ b) ≤
      isum x v (fun j => charge j x + charge j y - 2*c φ*mid j) := by
  have hc : 0 ≤ 2*c φ - 1/2 := by
    have hφ := (golden_bounds hp he).2
    unfold c
    linarith only [hφ]
  unfold isum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨hb,ht⟩ := h j hj
  have hm : 0 ≤ mid j := by unfold mid; positivity
  have hz := mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hb)) hm
  unfold allot
  linarith only [ht,hz]

private theorem gap_pay {φ : ℝ} {b cost : ℕ → ℝ} {s X Y : ℕ}
    (h : GapData φ b cost s X Y) :
    ∃ δ : ℕ → ℝ, (∀ j ∈ Finset.Ico s X, SlackData φ s Y j (δ j)) ∧
      isum s X cost + isum s X δ ≤ isum s X (allot φ b) := by
  obtain ⟨old,fresh,hf,hj⟩ := h
  refine ⟨fun j => allot φ b j - (bill old charge j + bill fresh q j),
    fun j h => (hj j h).2, ?_⟩
  have hm := bill_le (s := s) (X := X) fresh hf
  have ht : isum s X cost ≤ isum s X (fun j => bill old charge j + bill fresh charge j) :=
    Finset.sum_le_sum (fun j h => (hj j h).1)
  unfold isum at hm ht ⊢
  rw [Finset.sum_add_distrib] at ht
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith only [ht,hm]

theorem segment_pay {φ : ℝ} (hp : 1 < φ) (he : φ^2 = φ+1)
    {b cost : ℕ → ℝ} {a v : ℕ} {u w : ℝ} (h : Segment φ b cost a v u w) :
    isum a v cost + w ≤ u + isum a v (allot φ b) := by
  cases h with
  | full hy hxy h =>
    linarith only [pair_pay hp he h, stage_full hp he hy hxy]
  | trunc hy hxy hx hv h =>
    linarith only [pair_pay hp he h, stage_prefix hp he hy hxy hx hv]
  | gap hs hx hy hc h =>
    obtain ⟨δ,hsl,hpay⟩ := gap_pay h
    linarith only [transfer hp he hs hx hy hc δ hsl,hpay]
  | last _ h =>
    obtain ⟨δ,hsl,hpay⟩ := gap_pay h
    have hδ : 0 ≤ isum a v δ := by
      apply Finset.sum_nonneg
      intro j hj
      have hl := (slack hp he (Finset.mem_Ico.mp hj).1 (hsl j hj)).1
      exact le_trans (by unfold mid; positivity) hl
    exact (add_le_add le_rfl hδ).trans (hpay.trans (le_add_of_nonneg_left (le_max_left _ _)))

end RationalPower.Balance
