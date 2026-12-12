import RegionDefs

namespace SketchRegion
open SketchLimit

variable {n k : ℕ}

private theorem mass_reflect (p : ℝ) (x : Cube n) :
    mass (1 - p) x = mass p (x + 1) := by
  unfold mass
  refine Finset.prod_congr rfl fun i _ => ?_
  change bitMass (1 - p) (x i) = bitMass p (x i + 1)
  have bits : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
  rcases bits (x i) with hz | hz
  · simp [hz, bitMass]
  · rw [hz, show (1 : Bit) + 1 = 0 by decide]
    simp [bitMass]

theorem reflect_sim {a b : ℝ} (A : Cube n →ₗ[Bit] Cube k)
    (hs : Sim k a b (out a A) (out b A)) :
    Sim k (1 - a) (1 - b) (out (1 - a) A) (out (1 - b) A) := by
  obtain ⟨K, hK, hsum, ha, hb⟩ := hs
  have reflect (p : ℝ) (h : ∀ y, ∑ x, mass p x * K x y = out p A y) (y : Cube k) :
      ∑ x, mass (1 - p) x * K (x + 1) (y + A 1) = out (1 - p) A y := by
    calc
      _ = ∑ x, mass p x * K x (y + A 1) := by
        refine Fintype.sum_equiv (Equiv.addRight (1 : Cube k)) _ _ fun x => ?_
        rw [mass_reflect]
        rfl
      _ = out p A (y + A 1) := h _
      _ = out (1 - p) A y := by
        symm
        unfold out
        refine Fintype.sum_equiv (Equiv.addRight (1 : Cube n)) _ _ fun x => ?_
        simp only [Equiv.coe_addRight, map_add, add_left_inj, mass_reflect]
  refine ⟨fun x y => K (x + 1) (y + A 1), fun _ _ => hK _ _, ?_, reflect a ha, reflect b hb⟩
  intro x
  exact (Equiv.sum_comp (Equiv.addRight (A 1)) (K (x + 1))).trans (hsum _)

end SketchRegion
