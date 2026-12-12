import SplcRational
import SplcPair

/-! A decision procedure for report verification, with no optimization oracle. -/
namespace SplcMarket.Table

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder K]

def conditions (D : Table I J K) (x : J → ℚ) (p : I → J → ℚ) (ε : ℚ) : Prop :=
  (∀ j, 0 ≤ x j ∧ x j ≤ D.B) ∧ (∑ j, x j) ≤ D.B + ε ∧
  (∀ i j, 0 ≤ p i j) ∧ (∀ i, payment (p i) x ≤ D.budget i) ∧
  (∀ i, D.demand i x (p i) ε) ∧
  (∀ j, ∑ i, p i j ≤ 1) ∧ (∀ j, x j * (1 - ∑ i, p i j) ≤ ε)

def test (D : Table I J K) (x : J → ℚ) (p : I → J → ℚ) (ε : ℚ) : Bool := by
  exact @decide (D.conditions x p ε) (by unfold conditions demand; infer_instance)

variable {M : Market I J K} {D : Table I J K} {x : J → ℚ} {p : I → J → ℚ} {ε : ℚ}

theorem Represents.test_iff (h : D.Represents M) :
    D.test x p ε = true ↔
      M.Accepts ε (fun j => (x j : ℝ)) (fun i j => (p i j : ℝ)) := by
  simp only [test, decide_eq_true_eq]
  rw [Market.accepts_iff h.order]
  have hx : (∀ j, 0 ≤ x j ∧ x j ≤ D.B) ↔ M.box (fun j => (x j : ℝ)) := by
    unfold Market.box
    rw [← h.total]
    simp only [Rat.cast_nonneg, Rat.cast_le]
  have hb : ∑ j, x j ≤ D.B + ε ↔ ∑ j, (x j : ℝ) ≤ M.B + (ε : ℝ) := by
    rw [← h.total, ← Rat.cast_sum, ← Rat.cast_add, Rat.cast_le]
  have hh : (∀ i, payment (p i) x ≤ D.budget i) ↔
      ∀ i, charge (fun j => (p i j : ℝ)) (fun j => (x j : ℝ)) ≤ M.budget i := by
    apply forall_congr'
    intro i
    rw [← payment_cast, ← h.budget, Rat.cast_le]
  have hu : (∀ j, ∑ i, p i j ≤ 1) ↔ ∀ j, ∑ i, (p i j : ℝ) ≤ 1 := by
    apply forall_congr'
    intro j
    rw [← Rat.cast_sum, ← Rat.cast_one (α := ℝ), Rat.cast_le]
  have hl : (∀ j, x j * (1 - ∑ i, p i j) ≤ ε) ↔
      ∀ j, (x j : ℝ) * (1 - ∑ i, (p i j : ℝ)) ≤ (ε : ℝ) := by
    apply forall_congr'
    intro j
    rw [← Rat.cast_sum, ← Rat.cast_one (α := ℝ), ← Rat.cast_sub,
      ← Rat.cast_mul, Rat.cast_le]
  unfold conditions
  rw [hx,hb,hh,hu,hl]
  refine and_congr_right (fun _ => and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨hp,hc,hd,hq⟩
    have ht := fun i j => (Rat.cast_nonneg (K := ℝ)).mpr (hp i j)
    exact ⟨ht,hc,fun i => (h.demand_iff i (p i) x (ht i) ε).mp (hd i),hq⟩
  · rintro ⟨hp,hc,hd,hq⟩
    exact ⟨fun i j => Rat.cast_nonneg.mp (hp i j),hc,
      fun i => (h.demand_iff i (p i) x (hp i) ε).mpr (hd i),hq⟩

end SplcMarket.Table

#print axioms SplcMarket.Table.conditions
#print axioms SplcMarket.Table.test
#print axioms SplcMarket.Table.Represents.test_iff
