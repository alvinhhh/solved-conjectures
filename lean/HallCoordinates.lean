import HallRemainders

/-! Both neighborhood tests in the original coordinates. -/

namespace HallShift.Coordinates

open scoped Classical

variable {ι : Type} [Fintype ι] (n : ι → ℕ) [∀ j, NeZero (n j)] {p : ℕ}

def Distinguishes (p : ℕ) (A : Set (Host n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A,
    (∀ j, (x j).val % (ordProj[p] (n j)) = (y j).val % (ordProj[p] (n j))) → x = y

variable (hp : p.Prime) (S : Set (Host n))

include hp

theorem open_test (card : Fintype.card S = ordProj[p] (∏ j, n j)) :
    (∃ B, TotalPerfect S B) ↔ Distinguishes n p S := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : ∀ j, NeZero (ordCompl[p] (n j)) := fun j =>
    ⟨(Nat.ordCompl_pos p (NeZero.ne (n j))).ne'⟩
  have prim : Fintype.card (Primary n p) = ordProj[p] (∏ j, n j) := by
    unfold Primary
    simp only [Fintype.card_pi, ZMod.card]
    exact size n p Finset.univ
  have cop : (Fintype.card (Primary n p)).Coprime (Fintype.card (Rest n p)) := by
    unfold Rest
    rw [prim]
    apply Nat.Coprime.pow_left
    simp only [Fintype.card_pi, ZMod.card]
    exact Nat.coprime_fintype_prod_right_iff.mpr
      (fun j => Nat.coprime_ordCompl hp (NeZero.ne (n j)))
  have eq := card.trans prim.symm
  rw [open_joint (split hp n) S cop eq, Fintype.bijective_iff_injective_and_card, and_iff_left eq]
  constructor
  · intro h x hx y hy e
    exact congrArg Subtype.val (h (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) ((same hp n x y).mpr e))
  · intro h x y e
    exact Subtype.ext (h _ x.property _ y.property ((same hp n _ _).mp e))

theorem closed_test (card : Fintype.card (insert 0 S : Set (Host n)) =
    ordProj[p] (∏ j, n j)) :
    (∃ B, Perfect S B) ↔ Distinguishes n p (insert 0 S) := by
  simp only [closed_iff]
  apply open_test n hp
  simpa only [← Nat.card_eq_fintype_card] using card

end HallShift.Coordinates

namespace HallSeries

/-- The same connected circulant has two longest admissible series.
At every periodic step the indicated subgroup is the full stabilizer. -/
theorem longest_counterexample :
    (ball.length = 3 ^ 2 ∧ ball.Nodup ∧ 0 ∈ ball ∧ 1 ∈ ball ∧
      (∀ a ∈ ball, a < 72 ∧ (72 - a) % 72 ∈ ball)) ∧
    Stabilizer ball 72 72 ∧
    (Stabilizer ball 36 12 ∧ Stabilizer ball 18 6 ∧ Stabilizer ball 3 1) ∧
    Longest ball 72 [36,12,3,1] ∧ Longest ball 72 [18,6,3,1] ∧
    ([36,12,3,1] : List ℕ) ≠ [18,6,3,1] := by
  refine ⟨directions, aperiodic, full_periods, ⟨first_series, ?_⟩, ⟨second_series, ?_⟩, by decide⟩
  all_goals
    intro k hk
    exact bound72 hk (by decide) (by decide)

end HallSeries
