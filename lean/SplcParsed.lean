import SplcCommon
import SplcDecision

/-! The original utility of each buyer is compared with its value at
all affordable real alternatives. Common subdivision is internal. -/
namespace SplcMarket.Pieces

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T] (P : Pieces I J T)

def Feasible (ε : ℝ) (x : J → ℝ) (p : I → J → ℝ) : Prop :=
  (∀ j, 0 ≤ x j ∧ x j ≤ P.B) ∧ (∑ j, x j) ≤ (P.B : ℝ) + ε ∧
  (∀ i j, 0 ≤ p i j) ∧ (∀ i, charge (p i) x ≤ P.budget i) ∧
  (∀ i (y : J → ℝ), (∀ j, 0 ≤ y j ∧ y j ≤ (P.B : ℝ)) → charge (p i) y ≤ P.budget i →
    P.value i y ≤ P.value i x + ε) ∧
  (∀ j, ∑ i, p i j ≤ 1) ∧ (∀ j, x j * (1 - ∑ i, p i j) ≤ ε)

variable [Nonempty I] [Nonempty J]

def verify (ε : ℚ) (x : J → ℚ) (p : I → J → ℚ) :=
  letI : NeZero P.width := ⟨P.width_pos.ne'⟩
  P.common.verify ε x p

def Size (ε : ℚ) (x : J → ℚ) (p : I → J → ℚ) : Prop :=
  letI : NeZero P.width := ⟨P.width_pos.ne'⟩
  let D := P.common
  (∀ j, D.small D.floorBudget D.peak ε (x j)) ∧
    ∀ i j, D.small D.floorBudget D.peak ε (p i j)

variable {P}

theorem Valid.value_eq [NeZero P.width] (h : P.Valid) (i : I) {x : J → ℝ}
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ P.B) :
    h.common_valid.market.utility i x = P.value i x := by
  rw [h.common_valid.market.prefix_utility i x hx (h.common_valid.represents.order i)]
  exact Finset.sum_congr rfl (fun j _ => h.expand i j (x j) (hx j))

theorem Valid.agrees [NeZero P.width] (h : P.Valid) (ε : ℝ) (x : J → ℝ) (p : I → J → ℝ) :
    h.common_valid.market.Accepts ε x p ↔ P.Feasible ε x p := by
  constructor
  · rintro ⟨hx,ht,hn,ha,hd,hu,hl⟩
    refine ⟨hx,ht,hn,ha,?_,hu,hl⟩
    intro i y hy hb
    rw [← h.value_eq i hy,← h.value_eq i hx]
    exact hd i y hy hb
  · rintro ⟨hx,ht,hn,ha,hd,hu,hl⟩
    refine ⟨hx,ht,hn,ha,?_,hu,hl⟩
    intro i y hy hb
    rw [h.value_eq i hy,h.value_eq i hx]
    exact hd i y hy hb

theorem Valid.verify_iff (h : P.Valid) (ε : ℚ) (x : J → ℚ) (p : I → J → ℚ) :
    P.verify ε x p = true ↔
      P.Feasible ε (fun j => x j) (fun i j => p i j) ∧ P.Size ε x p := by
  let : NeZero P.width := ⟨P.width_pos.ne'⟩
  simp only [verify,Table.verify,Table.check,Bool.and_eq_true,decide_eq_true_eq,
    h.common_valid.represents.test_iff,h.agrees,Size]

theorem Valid.totality (h : P.Valid) {ε : ℚ} (he : 0 < ε) :
    ∃ x p, P.verify ε x p = true := by
  let : NeZero P.width := ⟨P.width_pos.ne'⟩
  exact h.common_valid.totality he

end SplcMarket.Pieces

#print axioms SplcMarket.Pieces.Feasible
#print axioms SplcMarket.Pieces.verify
#print axioms SplcMarket.Pieces.Size
#print axioms SplcMarket.Pieces.Valid.value_eq
#print axioms SplcMarket.Pieces.Valid.agrees
#print axioms SplcMarket.Pieces.Valid.verify_iff
#print axioms SplcMarket.Pieces.Valid.totality
