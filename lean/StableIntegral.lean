import StableSeed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace StableModes

open Set Filter Real
open scoped Topology

open MeasureTheory

private theorem neg_point {u : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (h : (∫ t in s, u t) < 0) : ∃ x ∈ s, u x < 0 := by
  by_contra! bad
  exact h.not_ge (setIntegral_nonneg hs bad)

private theorem pos_point {u : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (h : 0 < ∫ t in s, u t) : ∃ x ∈ s, 0 < u x := by
  by_contra! bad
  exact h.not_ge (setIntegral_nonpos hs bad)

/-- Integrating from the left cannot introduce the forbidden three signs. -/
theorem prefix_sign {u : ℝ → ℝ} (hu : ∀ x, IntegrableOn u (Iic x))
    (hs : NoMinusPlusMinus u) : NoMinusPlusMinus (fun x => ∫ t in Iic x, u t) := by
  have sub (x y : ℝ) (xy : x < y) :
      (∫ t in Ioc x y, u t) = (∫ t in Iic y, u t) - ∫ t in Iic x, u t := by
    rw [← setIntegral_sdiff measurableSet_Iic (hu y) (Iic_subset_Iic.mpr xy.le), Iic_sdiff_Iic]
  intro x y z xy yz hx hy
  by_contra! hz
  obtain ⟨a, ha, ua⟩ := neg_point measurableSet_Iic hx
  obtain ⟨b, ⟨xb, by'⟩, ub⟩ := pos_point measurableSet_Ioc
    (show 0 < ∫ t in Ioc x y, u t by rw [sub _ _ xy]; exact sub_pos.mpr (hx.trans hy))
  obtain ⟨d, ⟨yd, _⟩, ud⟩ := neg_point measurableSet_Ioc
    (show (∫ t in Ioc y z, u t) < 0 by rw [sub _ _ yz]; exact sub_neg.mpr (hz.trans hy))
  exact ud.not_ge (hs (lt_of_le_of_lt ha xb) (lt_of_le_of_lt by' yd) ua ub)

/-- The same statement for integration from the right. -/
theorem suffix_sign {u : ℝ → ℝ} (hu : ∀ x, IntegrableOn u (Ioi x))
    (hs : NoMinusPlusMinus u) : NoMinusPlusMinus (fun x => ∫ t in Ioi x, u t) := by
  have sub (x y : ℝ) (xy : x < y) :
      (∫ t in Ioc x y, u t) = (∫ t in Ioi x, u t) - ∫ t in Ioi y, u t := by
    rw [← setIntegral_sdiff measurableSet_Ioi (hu x) (show Ioi y ⊆ Ioi x from fun _ h => xy.trans h), Ioi_sdiff_Ioi]
  intro x y z xy yz hx hy
  by_contra! hz
  obtain ⟨a, ⟨_, ay⟩, ua⟩ := neg_point measurableSet_Ioc
    (show (∫ t in Ioc x y, u t) < 0 by rw [sub _ _ xy]; exact sub_neg.mpr (hx.trans hy))
  obtain ⟨b, ⟨yb, bz⟩, ub⟩ := pos_point measurableSet_Ioc
    (show 0 < ∫ t in Ioc y z, u t by rw [sub _ _ yz]; exact sub_pos.mpr (hz.trans hy))
  obtain ⟨d, zd, ud⟩ := neg_point measurableSet_Ioi hz
  exact ud.not_ge (hs (lt_of_le_of_lt ay yb) (lt_of_le_of_lt bz zd) ua ub)

theorem reweight {u w : ℝ → ℝ} (hw : ∀ x, 0 < w x) (hs : NoMinusPlusMinus u) :
    NoMinusPlusMinus (fun x => w x * u x) := by
  intro x y z xy yz hx hy
  have a : u x < 0 := lt_of_not_ge fun up => hx.not_ge (mul_nonneg (hw x).le up)
  have b : 0 < u y := lt_of_not_ge fun un => hy.not_ge (mul_nonpos_of_nonneg_of_nonpos (hw y).le un)
  exact mul_nonneg (hw z).le (hs xy yz a b)


end StableModes

#print axioms StableModes.prefix_sign
#print axioms StableModes.suffix_sign
#print axioms StableModes.reweight
