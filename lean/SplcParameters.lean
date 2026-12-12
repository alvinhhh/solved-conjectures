import SplcHeight
import SplcCertificate

/-! An explicit binary length estimate. If the basic heights and counts
are at most R, the two grid resolutions are at most R^54 and R^62. -/
namespace SplcMarket.Table

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [Nonempty I] [Nonempty J] [Nonempty K]

structure Bounds (D : Table I J K) (ε : ℚ) (R : ℕ) : Prop where
  four : 4 ≤ R
  buyers : Fintype.card I ≤ R
  goods : Fintype.card J ≤ R
  slots : Fintype.card K ≤ R
  total : Sized R 1 D.B
  low : Sized R 1 D.floorBudget
  high : Sized R 1 D.peak
  error : Sized R 1 ε

variable {D : Table I J K} {ε : ℚ} {R : ℕ}

/-- All four integer limits are evaluated from rational input data.
The exponents are upper bounds, without an optimality assertion. -/
theorem Bounds.parameters (h : D.Bounds ε R) :
    D.precisionQ ε ≤ R^54 ∧ D.resolution ε ≤ R^62 ∧
    D.denominator D.floorBudget D.peak ε ≤ R^82 ∧
    D.numerator D.floorBudget D.peak ε ≤ R^83 := by
  have hf := h.four
  have hr : 2 ≤ R := by omega
  have hn : Sized R 1 (Fintype.card I) := Sized.of_nat _ hr (by rw [pow_one]; exact h.buyers)
  have hm : Sized R 1 (Fintype.card J) := Sized.of_nat _ hr (by rw [pow_one]; exact h.goods)
  have hk : Sized R 1 (Fintype.card K) := Sized.of_nat _ hr (by rw [pow_one]; exact h.slots)
  have one : Sized R 0 1 := by constructor <;> simp
  have two : Sized R 1 2 := by constructor <;> norm_num <;> omega
  have three : Sized R 1 3 := by constructor <;> norm_num <;> omega
  have four : Sized R 1 4 := by constructor <;> norm_num <;> omega
  have hu := (hm.product h.total).product h.high
  have hl := (two.product (hu.plus one hr)).ratio h.low
  have hd := hm.plus (two.ratio hl) hr
  have ha := two.plus ((hd.product hu).ratio h.low) hr
  have ht := (one.grow hr (by decide : 0 ≤ 16)).smaller (h.error.ratio ha)
  have hs : Sized R 28 (Market.beta (Fintype.card J) D.B D.floorBudget D.peak ε) :=
    h.low.ratio (h.low.plus (hd.product ht) hr)
  have h₁ := (hm.product hk).product ((h.total.plus h.high hr).plus hl hr)
  have h₂ := (hl.plus (hm.product h.total) hr).plus h.total hr
  have h₃ := hn.product h.total
  have hρ : Sized R 43 (D.allowance D.floorBudget D.peak ε) :=
    ht.ratio ((h₁.plus h₂ hr).plus h₃ hr)
  have h₄ := two.plus hl hr
  have h₅ := one.plus (hm.product (h.total.plus hk hr)) hr
  have h₆ := three.plus ((four.product hk).ratio h.total) hr
  have hL : Sized R 8 (D.lipschitz D.floorBudget D.peak) :=
    h₄.larger ((h₅.grow hr (by decide)).larger (h₆.grow hr (by decide)))
  have hH : Sized R 6 D.height :=
    (one.grow hr (by decide)).larger ((h.total.grow hr (by decide)).larger hl)
  have hQ : D.precisionQ ε ≤ R^54 :=
    (((two.product hn).product (one.plus hL hr)).ratio hρ).ceiling
  have hδ := hρ.ratio ((four.product hn).product hH)
  have hP : D.resolution ε ≤ R^62 :=
    ((one.plus (hL.product (one.plus hn hr)) hr).ratio hδ).ceiling
  have hD : D.denominator D.floorBudget D.peak ε ≤ R^82 := by
    rw [show 82 = 28+54 from rfl,pow_add]
    exact Nat.mul_le_mul hs.den hQ
  exact ⟨hQ,hP,hD,(((one.grow hr (by decide : 0 ≤ 1)).larger h.total).product
    (Sized.of_nat _ hr hD)).ceiling⟩

theorem Bounds.report [LinearOrder K] (h : D.Bounds ε R) {x : J → ℚ} {p : I → J → ℚ}
    (hv : D.verify ε x p = true) :
    (∀ j, Sized R 83 (x j)) ∧ (∀ i j, Sized R 83 (p i j)) := by
  have ht : ∀ a, D.small D.floorBudget D.peak ε a → Sized R 83 a := by
    intro a ha
    obtain ⟨_,_,hd,hn⟩ := h.parameters
    have hp : 0 < R := lt_of_lt_of_le (by decide) h.four
    exact ⟨ha.2.trans hn,ha.1.trans (hd.trans (Nat.pow_le_pow_right hp (by decide)))⟩
  simp only [verify,check,Bool.and_eq_true,decide_eq_true_eq] at hv
  exact ⟨fun j => ht _ (hv.2.1 j),fun i j => ht _ (hv.2.2 i j)⟩

end SplcMarket.Table

#print axioms SplcMarket.Table.Bounds
#print axioms SplcMarket.Table.Bounds.parameters
#print axioms SplcMarket.Table.Bounds.report
