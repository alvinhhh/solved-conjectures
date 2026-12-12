import ElephantPair
import ElephantUniform

namespace Elephant.Interpolation

private theorem liftBounds : Lift.Bounds :=
  ⟨U_density, U_cost, U_cost_zero, U_at_zero, UR_density, UR_cost⟩

variable {K L a : ℝ} {F G : SeqR}

theorem Small.mix_small (hF : Small K F) (hG : Small L G) : Small (8*K*L) (mix F G) :=
  (Lift.both liftBounds hF hG).1

theorem Small.mix_regular (hF : Small K F) (hG : Small L G) : Regular (8*K*L) (mix F G) :=
  (Lift.both liftBounds hF hG).2

theorem Small.atom_small (hF : Small K F) (ha : |a| = 1) : Small (8*K) (mix (atom a) F) :=
  (Lift.unit_left liftBounds hF ha).1

theorem Small.atom_regular (hF : Small K F) (ha : |a| = 1) : Regular (8*K) (mix (atom a) F) :=
  (Lift.unit_left liftBounds hF ha).2

theorem Small.zero_atom_small (hF : Small K F) : Small (4*K) (mix (atom 0) F) :=
  Lift.zero_left liftBounds hF

theorem zero_one_small : Small 4 (mix (atom 0) (atom 1)) :=
  Lift.zero_one liftBounds

theorem opposing_small : Small 8 (mix (atom (-1)) (atom 1)) :=
  (Lift.opposite liftBounds).1

theorem opposing_regular : Regular 8 (mix (atom (-1)) (atom 1)) :=
  (Lift.opposite liftBounds).2

end Elephant.Interpolation
