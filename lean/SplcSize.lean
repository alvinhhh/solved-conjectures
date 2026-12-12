import SplcOriginal
import SplcSegments

/-! Output and grid sizes measured before subdivision. A sum of N
budgets may have unrelated denominators. The bound includes this cost. -/
namespace SplcMarket

theorem Sized.sum {A : Type} {R : ℕ} (hr : 2 ≤ R) (s : Finset A)
    {f : A → ℚ} (hf : ∀ i, Sized R 1 (f i)) :
    Sized R (2*s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,mul_zero]
    constructor <;> simp
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi,
      show 2*(s.card+1) = 1+2*s.card+1 by omega]
    exact (hf i).plus ih hr

theorem Sized.power {R m n : ℕ} {q : ℚ} (h : Sized R n q) (hr : 2 ≤ R) (hm : n ≤ m) :
    Sized (R^m) 1 q := by
  have ht := h.grow hr hm
  constructor
  · rw [pow_one]; exact ht.num
  · rw [pow_one]; exact ht.den

namespace Schedule

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {m R : ℕ} {S : Schedule I J m} {ε : ℚ}

structure InputSize (S : Schedule I J m) (ε : ℚ) (R : ℕ) : Prop where
  four : 4 ≤ R
  buyers : Fintype.card I ≤ R
  projects : Fintype.card J ≤ R
  length : m ≤ R
  budget : ∀ i, Sized R 1 (S.budget i)
  rate : ∀ i j k, Sized R 1 (S.rate i j k)
  precision : Sized R 1 ε

theorem Valid.parameter_bounds [NeZero S.pieces.width] (h : S.Valid)
    (hs : S.InputSize ε R) :
    S.pieces.common.Bounds ε (R^(2*Fintype.card I+2)) := by
  have hi := Fintype.card_pos (α := I)
  have hr : 2 ≤ R := le_trans (by decide) hs.four
  have hp : 1 ≤ 2*Fintype.card I+2 := by omega
  have hR : R ≤ R^(2*Fintype.card I+2) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < R) hp
  refine ⟨hs.four.trans hR,hs.buyers.trans hR,hs.projects.trans hR,?_,?_,?_,?_,
    hs.precision.power hr hp⟩
  · rw [Fintype.card_fin]
    apply S.pieces.width_bound.trans
    rw [Fintype.card_fin]
    calc
      _ ≤ R*R+1 := Nat.add_le_add_right (Nat.mul_le_mul hs.buyers hs.length) _
      _ ≤ R^3 := by
        rw [pow_succ,pow_two]
        have ht : 1 ≤ R*R := Nat.one_le_iff_ne_zero.mpr (by positivity)
        exact (Nat.add_le_add_left ht _).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hr)
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  · change Sized _ _ S.B
    rw [← h.total]
    apply (Sized.sum hr Finset.univ hs.budget).power hr
    rw [Finset.card_univ]
    omega
  · let D := S.pieces.common
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp
      (Finset.min'_mem _ (Finset.univ_nonempty.image D.budget))
    change S.budget i = S.pieces.common.floorBudget at he
    rw [← he]
    exact (hs.budget i).power hr hp
  · let D := S.pieces.common
    let a := fun t : I × J × Fin S.pieces.width => D.slope t.1 t.2.1 t.2.2
    obtain ⟨⟨i,j,k⟩,_,he⟩ := Finset.mem_image.mp
      (Finset.max'_mem _ (Finset.univ_nonempty.image a))
    change D.slope i j k = S.pieces.common.peak at he
    obtain ⟨t,ht⟩ := h.retained i j k
    rw [← he,show D.slope i j k = S.rate i j t from ht]
    exact (hs.rate i j t).power hr hp

/-- With N explicit buyers and a height bound R on the original budgets,
rates, precision and dimensions, the bit length is O((N+1) log R).
The supplied lengths may have arbitrary denominators. -/
theorem Valid.short_report (h : S.Valid)
    (hs : S.InputSize ε R) {x : J → ℚ} {p : I → J → ℚ} (hv : S.pieces.verify ε x p = true) :
    (∀ j, Sized R ((2*Fintype.card I+2)*83) (x j)) ∧
    (∀ i j, Sized R ((2*Fintype.card I+2)*83) (p i j)) := by
  let : NeZero S.pieces.width := ⟨S.pieces.width_pos.ne'⟩
  have ht := (h.parameter_bounds hs).report (x := x) (p := p) hv
  have he (q : ℚ) (hq : Sized (R^(2*Fintype.card I+2)) 83 q) :
      Sized R ((2*Fintype.card I+2)*83) q :=
    ⟨by rw [pow_mul]; exact hq.num, by rw [pow_mul]; exact hq.den⟩
  exact ⟨fun j => he _ (ht.1 j),fun i j => he _ (ht.2 i j)⟩

end Schedule
end SplcMarket

#print axioms SplcMarket.Sized.sum
#print axioms SplcMarket.Sized.power
#print axioms SplcMarket.Schedule.InputSize
#print axioms SplcMarket.Schedule.Valid.parameter_bounds
#print axioms SplcMarket.Schedule.Valid.short_report
