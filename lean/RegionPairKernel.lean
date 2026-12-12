import RegionDefs
import RegionPair

noncomputable section
namespace SketchRegion
open SketchLimit

theorem sim_pair {V : Type} [Fintype V] [AddCommGroup V] [Module Bit V]
    {k : ℕ} {a b : ℝ} (A : Cube k →ₗ[Bit] V) (h : Cube k) (hg : Gate k a b) :
    Sim k a b (step a (A h) (out a A)) (step b (A h) (out b A)) := by
  classical
  obtain ⟨D, hD, hflip⟩ := pair_flip hg h
  let K (x : Cube k) (y : V) :=
    (if A x = y then 1 - D x else 0) + (if A (x+h) = y then D x else 0)
  have hh : h + h = 0 := by
    funext i
    exact (show ∀ z : Bit, z + z = 0 by decide) (h i)
  have forward (p : ℝ) (hp : p ∈ ({a,b} : Set ℝ)) (y : V) :
      ∑ x, mass p x * K x y = step p (A h) (out p A) y := by
    -- Translate the flipped summand back to the same fiber as the unflipped one.
    have shift (f : Cube k → ℝ) :
        (∑ x, if A (x+h) = y then f x else 0) =
          ∑ x, if A x = y then f (x+h) else 0 := by
      symm
      simpa only [Equiv.coe_addRight, add_assoc, hh, add_zero] using
        (Equiv.sum_comp (Equiv.addRight h) (fun x => if A (x+h) = y then f x else 0))
    have fiber (x : Cube k) : A x = y + A h ↔ A (x+h) = y := by
      have hc : A h + A h = 0 := by rw [← map_add, hh, map_zero]
      rw [map_add]
      constructor
      · intro hx
        rw [hx, add_assoc, hc, add_zero]
      · intro hx
        rw [← hx, add_assoc, hc, add_zero]
    calc
      _ = ∑ x, if A x = y then (1-D x)*mass p x + D (x+h)*mass p (x+h) else 0 := by
        simp only [K, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib]
        rw [shift (fun x => mass p x * D x), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : A x = y <;> simp [hx, mul_comm]
      _ = step p (A h) (out p A) y := by
        simp only [hflip p hp, step, out, Finset.mul_sum, fiber, mul_ite, mul_zero]
        rw [shift (fun x => p * mass p x), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : A x = y <;> simp [hx]
  refine ⟨K, ?_, ?_, forward a (by simp), forward b (by simp)⟩
  · intro x y
    unfold K
    apply add_nonneg
    · split
      · exact sub_nonneg.mpr (hD x).2
      · exact le_rfl
    · split
      · exact (hD x).1
      · exact le_rfl
  · intro x
    simp [K, Finset.sum_add_distrib]

end SketchRegion
