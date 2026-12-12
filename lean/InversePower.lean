import IVInterpret
import IVShapley
import IVBanzhaf

/-! Both inverse power bounds of Kurz, using uniform orders and normalized swing counts. -/
namespace Inverse
open Finset SSI

variable {α : Type} [DecidableEq α] [Fintype α]

/-- Conjecture 1 of *On the inverse power index problem* (2012), p. 5.
The two designated voters are arbitrary distinct labels. -/
theorem inverse_power {a b : α} (hab : a ≠ b) {v : Game α} (hv : Simple v) :
    1/3 ≤ distance a b (shapley v) ∧
    ratio ((Fintype.card α + 1)/2) ≤ distance a b (banzhaf v) := by
  rw [shapley_eq hv, banzhaf_eq hv]
  exact ⟨shapley_bound hab hv, banzhaf_bound hab hv⟩

/-- Conjecture 13 of *Ready for the design of voting rules?* (2014 preprint), p. 6. -/
theorem uniform_bounds {a b : α} (hab : a ≠ b) {v : Game α} (hv : Simple v) :
    14/37 ≤ distance a b (banzhaf v) ∧ 1/3 ≤ distance a b (shapley v) := by
  have h := inverse_power hab hv
  have hn := Fintype.card_pos_iff.mpr (show Nonempty α from ⟨a⟩)
  exact ⟨(ratio_floor (by omega)).trans h.2, h.1⟩

end Inverse

#print axioms Inverse.inverse_power
#print axioms Inverse.uniform_bounds
