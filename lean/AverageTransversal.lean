import AverageDesignDefs
import Mathlib.Data.Nat.GCD.Basic

namespace Transport.Average

private theorem unique_lt {k t : ℕ} [NeZero t] (ht : k.factorial ∣ t - 1)
    {i j : Fin k} (hij : i < j) {x y x' y' : ZMod t}
    (hi : x + (i.val : ZMod t) * y = x' + (i.val : ZMod t) * y')
    (hj : x + (j.val : ZMod t) * y = x' + (j.val : ZMod t) * y') :
    x = x' ∧ y = y' := by
  have hd : j.val - i.val ∣ t - 1 :=
    dvd_trans (Nat.dvd_factorial (by omega) (by omega)) ht
  have hc : Nat.Coprime (j.val - i.val) t := by
    have ht' := NeZero.pos t
    simpa [Nat.sub_add_cancel ht'] using
      (Nat.coprime_add_iff_right (c := 1) hd).mpr (Nat.coprime_one_right _)
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc
  rw [Nat.cast_sub (by omega)] at hu
  have hy : y = y' := by
    apply hu.mul_left_cancel
    rw [sub_mul, sub_mul, ← add_sub_add_left_eq_sub _ _ x, hi, hj, add_sub_add_left_eq_sub]
  subst y'
  exact ⟨add_right_cancel hi, rfl⟩

theorem transversal_unique {k t : ℕ} [NeZero t] (ht : k.factorial ∣ t - 1)
    {i j : Fin k} (hij : i ≠ j) {x y x' y' : ZMod t}
    (hi : x + (i.val : ZMod t) * y = x' + (i.val : ZMod t) * y')
    (hj : x + (j.val : ZMod t) * y = x' + (j.val : ZMod t) * y') :
    x = x' ∧ y = y' := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact unique_lt ht h hi hj
  · exact unique_lt ht h hj hi

end Transport.Average
