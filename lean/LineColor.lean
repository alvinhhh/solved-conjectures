import LineFlow

/-! The first strict coordinate descent or upper face, tested with
integer arithmetic after a single clearing of the input constants. -/
namespace SplcMarket.Table
open Market KuhnLine

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [Nonempty I] [Nonempty J] [Nonempty K] [DecidableEq J] {n g : ℕ}
  (D : Table I J K) (e : Key I J K ≃ Fin n) (v : Point n g)

def falls : Key I J K → Bool
  | .inl (i,j,k) => D.fillFlag e v i j k
  | .inr (.inl i) => D.multiplierFlag e v i
  | .inr (.inr (i,j)) => D.priceFlag e v i j

def colorWord : ℕ :=
  match Finset.min (Finset.univ.filter fun i =>
    D.falls e v (e.symm i) = true ∨ (v i).val = g) with
  | some i => i.val
  | none => n

variable [LinearOrder K] {D : Table I J K} (h : D.Valid)
include h

theorem Valid.falls_iff (t : Key I J K) :
    D.falls e v t = true ↔ D.updateQ (coordinates e v) t < coordinates e v t := by
  rcases t with ⟨i,j,k⟩ | i | ⟨i,j⟩
  · exact h.fill_flag e v i j k
  · exact h.multiplier_flag e v i
  · exact h.price_flag e v i j

theorem Valid.color_eq (hg : 0 < g) : D.colorWord e v = D.label e v := by
  have top (i : Fin n) : coordinates e v (e.symm i) = 1 ↔ (v i).val = g := by
    rw [coordinates,Equiv.apply_symm_apply,div_eq_iff (by positivity),one_mul,Nat.cast_inj]
  have eq : (Finset.univ.filter fun i =>
      D.falls e v (e.symm i) = true ∨ (v i).val = g) =
      (Finset.univ.filter fun i =>
      D.updateQ (coordinates e v) (e.symm i) < coordinates e v (e.symm i) ∨
        coordinates e v (e.symm i) = 1) := by
    ext i
    simp only [Finset.mem_filter,top,h.falls_iff]
  unfold colorWord
  rw [eq]
  rfl

end SplcMarket.Table

#print axioms SplcMarket.Table.falls
#print axioms SplcMarket.Table.colorWord
#print axioms SplcMarket.Table.Valid.falls_iff
#print axioms SplcMarket.Table.Valid.color_eq
