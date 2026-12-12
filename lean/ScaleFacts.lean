import Witness
import SliceBounds
import TernaryProjection

open Finset TernaryWitness
open TernarySlice (countTarget)
namespace JohnsonRavi

variable {L q s t N : ℕ}

/-- The two residues of complementary sizes vanish together or add to the period. -/
private theorem residues (hL : 0 < L) (hd : L ∣ N) (ht : t ≤ N) :
    ((N-t)%L = 0 ∧ t%L = 0) ∨ (N-t)%L + t%L = L := by
  have h : ((N-t)%L + t%L)%L = 0 := by
    rw [← Nat.add_mod, Nat.sub_add_cancel ht, Nat.mod_eq_zero_of_dvd hd]
  have h₁ := Nat.mod_lt (N-t) hL
  have h₂ := Nat.mod_lt t hL
  rcases lt_or_ge ((N-t)%L + t%L) L with he | he
  · rw [Nat.mod_eq_of_lt he] at h
    omega
  · rw [Nat.mod_eq_sub_mod he, Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem count_compl (hL : 0 < L) (hd : 3*L ∣ N) (ht : t ≤ N) :
    countTarget L s (N-t) = countTarget L s t := by
  have he : E L (N-t) = E L t := by
    unfold E
    rcases residues hL (dvd_trans (dvd_mul_left _ _) hd) ht with ⟨h,k⟩ | h
    · rw [h,k]
    · rw [show L-(N-t)%L = t%L by omega, show L-t%L = (N-t)%L by omega, mul_comm]
  have hu : U L (N-t) = U L t := by
    unfold U
    dsimp only
    rcases residues (by omega) hd ht with h | h <;> omega
  change E L (N-t) + (s-L)*U L (N-t) = E L t + (s-L)*U L t
  rw [he,hu]

/-- Natural count expressed without truncated subtraction below the period. -/
theorem below_period (hL : 0 < L) (hs : L ≤ s) (hs' : s ≤ 3*L) (ht : t < 3*L) :
    (countTarget L s t : ℝ) = (s:ℝ)*t - (t:ℝ)^2 +
      ((3*L-s : ℕ):ℝ) * (max (t-L) (2*t-3*L) : ℕ) := by
  have h := residue_loss hL hs hs' (t := t)
  dsimp only at h
  rw [Nat.mod_eq_of_lt ht] at h
  change ((E L t + (s-L)*U L t : ℕ):ℝ) = _
  rw [Nat.cast_add, Nat.cast_mul (s-L)]
  exact h.symm

theorem middle_count (hL : 0 < L) (hs : L ≤ s) (hs' : s ≤ 3*L)
    (ht : L < t) (ht' : t ≤ 2*L) :
    (countTarget L s t : ℝ) = ((t:ℝ)-L)*(2*L-t) + ((s:ℝ)-L)*L := by
  rw [below_period hL hs hs' (by omega : t < 3*L),
    show max (t-L) (2*t-3*L) = t-L by omega,
    Nat.cast_sub hs', Nat.cast_sub ht.le]
  push_cast
  ring

/-- At the smaller projected scale, the coefficient is a distance modulo L.
At the right endpoint the residue is zero instead of L. -/
private theorem lower_U (hq : 0 < q) (he : L = 3*q) (ht : L < t) (ht' : t ≤ 2*L) :
    (U q t : ℝ) = TernaryProjection.thirdU L ((t:ℝ)-L) := by
  have hu : U q t = min q (min (t-L) (L-(t-L))) := by
    unfold U
    dsimp only
    rw [← he, Nat.mod_eq_sub_mod ht.le]
    rcases lt_or_ge (t-L) L with h | h
    · rw [Nat.mod_eq_of_lt h]
    · rw [show t-L = L by omega, Nat.mod_self]
      omega
  rw [hu, Nat.cast_min, Nat.cast_min, Nat.cast_sub (by omega : t-L ≤ L),
    Nat.cast_sub ht.le, TernaryProjection.thirdU,
    show (L:ℝ)/3 = q by rw [he]; push_cast; ring]

/-- Compare affine functions of s by matching their value at L and their slope. -/
theorem lower_projected (hq : 0 < q) (he : L = 3*q) (hs : q < s) (hs' : s < L)
    (ht : L < t) (ht' : t ≤ 2*L) :
    TernaryProjection.projectedLoss L s t = (countTarget q s t : ℝ) := by
  have hL : 0 < L := by omega
  have hb : countTarget L L t = countTarget q L t := by
    rw [he, TernarySlice.count_boundary hq]
  have hc := middle_count hL le_rfl (by omega) ht ht'
  rw [hb] at hc
  have ha (a : ℕ) (ha : q ≤ a) :
      (countTarget q a t : ℝ) = (E q t : ℝ) + ((a:ℝ)-q) * U q t := by
    change ((E q t + (a-q)*U q t : ℕ):ℝ) = _
    rw [Nat.cast_add, Nat.cast_mul (a-q), Nat.cast_sub ha]
  rw [ha L (by omega)] at hc
  rw [TernaryProjection.projectedLoss, ite_eq_right (by exact_mod_cast not_le.mpr hs' : ¬ (L:ℝ) ≤ s),
    ha s hs.le]
  have h := TernaryProjection.boundary L ((t:ℝ)-L) (Nat.cast_nonneg _)
  rw [← lower_U hq he ht ht', show (L:ℝ)/3 = q by rw [he]; push_cast; ring] at h ⊢
  linarith only [h,hc]

end JohnsonRavi
