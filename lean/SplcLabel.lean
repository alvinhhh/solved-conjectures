import SplcEvaluate
import SplcFinite

/-! Evaluate the grid coloring by rational comparisons. -/
namespace SplcMarket.Table

open Market KuhnGrid

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [Nonempty I] [Nonempty J] [Nonempty K] {n p : ℕ}
    (D : Table I J K) (e : Key I J K ≃ Fin n)

def coordinates (v : Fin n → Fin (p+1)) (t : Key I J K) : ℚ :=
  ((v (e t)).val : ℚ) / p

def label (v : Fin n → Fin (p+1)) : ℕ :=
  let x := coordinates e v
  let T := D.updateQ x
  match Finset.min (Finset.univ.filter fun i =>
      T (e.symm i) < x (e.symm i) ∨ x (e.symm i) = 1) with
  | some i => i.val
  | none => n

variable [LinearOrder K] {D} {ε : ℚ} (h : D.Valid) (he : 0 < ε)

omit [Fintype I] [Fintype J] [Fintype K] [Nonempty I] [Nonempty J] [Nonempty K]
  [LinearOrder K] in
theorem coordinates_cast (v : Fin n → Fin (p+1)) :
    (fun t => (coordinates e v t : ℝ)) = Grid.point e p v := by
  funext t
  simp only [coordinates,Grid.point,Rat.cast_div,Rat.cast_natCast]

theorem Valid.label_eq (v : Fin n → Fin (D.resolution ε+1)) :
    D.label e v = (h.cube he e).RL v := by
  let f := Grid.liftMap e h.market.onCube (fun _ hw => h.market.onCube_range hw)
  let y := discrete_map (D.resolution ε) v
  have hy (i : Fin n) : (coordinates e v (e.symm i) : ℝ) = y.val i := by
    change (fun t => (coordinates e v t : ℝ)) (e.symm i) = _
    rw [coordinates_cast]
    simp only [Grid.point,Equiv.apply_symm_apply]
    rfl
  have hT (i : Fin n) : (D.updateQ (coordinates e v) (e.symm i) : ℝ) = (f y).val i := by
    rw [h.update_cast,coordinates_cast]
    rfl
  have hz : (Finset.univ.filter fun i =>
      D.updateQ (coordinates e v) (e.symm i) < coordinates e v (e.symm i) ∨
        coordinates e v (e.symm i) = 1) =
      (Finset.univ.filter fun i => (f y).val i < y.val i ∨ y.val i = 1) := by
    apply Finset.filter_congr
    intro i _
    rw [← hT,← hy, Rat.cast_lt,← Rat.cast_one (α := ℝ),Rat.cast_inj]
  change D.label e v = @rl_point n f y
  unfold label rl_point
  dsimp only
  rw [hz]
  cases (Finset.univ.filter fun i => (f y).val i < y.val i ∨ y.val i = 1).min <;> rfl

end SplcMarket.Table

#print axioms SplcMarket.Table.coordinates
#print axioms SplcMarket.Table.label
#print axioms SplcMarket.Table.coordinates_cast
#print axioms SplcMarket.Table.Valid.label_eq
