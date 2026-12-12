import RegionDefs

namespace SketchRegion
open SketchLimit

private theorem sum_last_mix {k : ℕ} (p u t : ℝ) (f : Cube k → ℝ) :
    (∑ x : Cube (k+1), mass p x *
      (f (Fin.init x) * (if x (Fin.last k) = 0 then u else t))) =
    ((1-p)*u + p*t) * ∑ z, mass p z * f z := by
  rw [sum_snoc, sum_bits]
  simp only [Fin.init_snoc, Fin.snoc_last, bitMass, ite_true, one_ne_zero, ite_false]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

theorem sim_combine {V W : Type} [Fintype V] [AddCommGroup V] [Module Bit V] [Fintype W] [AddCommGroup W] [Module Bit W] {k : ℕ} {a b : ℝ} {c : V} (π : V →ₗ[Bit] W) (P Q : V → ℝ) (P' Q' : W → ℝ)
    (hdel : Sim (k+1) a b P Q) (hq : Sim k a b P' Q')
    (hp' : ∀ y, P' (π y) = P y + P (y+c)) (hq' : ∀ y, Q' (π y) = Q y + Q (y+c))
    (hsum : ∀ (f : W → ℝ) (g : V → ℝ) (r : ℝ), (∀ y, g y + g (y+c) = r) → ∑ y, f (π y) * g y = (∑ z, f z) * r)
    (R : ℝ) (D U T : V → ℝ) (hd : ∀ y, 0 ≤ D y ∧ D y ≤ 1-R)
    (hn : ∀ y, 0 ≤ U y ∧ 0 ≤ T y ∧ U y + U (y+c) = R ∧ T y + T (y+c) = R)
    (ha : ∀ y, (1-R-D y)*P y + D (y+c)*P (y+c) + ((1-a)*U y+a*T y)*(P y+P (y+c)) = step a c P y)
    (hb : ∀ y, (1-R-D y)*Q y + D (y+c)*Q (y+c) + ((1-b)*U y+b*T y)*(Q y+Q (y+c)) = step b c Q y) :
    Sim (k+1) a b (step a c P) (step b c Q) := by
  obtain ⟨K, hK, rK, aK, bK⟩ := hdel
  obtain ⟨L, hL, rL, aL, bL⟩ := hq
  let H (x : Cube (k+1)) (y : V) :=
    (1-R-D y)*K x y + D (y+c)*K x (y+c) +
    L (Fin.init x) (π y) * (if x (Fin.last k) = 0 then U y else T y)
  have law (p : ℝ) (F : V → ℝ) (G : W → ℝ)
      (hKp : ∀ y, ∑ x, mass p x * K x y = F y)
      (hLp : ∀ z, ∑ x, mass p x * L x z = G z)
      (hG : ∀ y, G (π y) = F y + F (y+c))
      (hstep : ∀ y, (1-R-D y)*F y + D (y+c)*F (y+c) +
        ((1-p)*U y+p*T y)*(F y+F (y+c)) = step p c F y) (y : V) :
      ∑ x, mass p x * H x y = step p c F y := by
    simp only [H, mul_add, Finset.sum_add_distrib]
    rw [sum_last_mix p (U y) (T y) (fun z => L z (π y)), hLp, hG]
    simp_rw [mul_left_comm (mass p _) (1-R-D y), mul_left_comm (mass p _) (D (y+c)),
      ← Finset.mul_sum, hKp]
    exact hstep y
  refine ⟨H, ?_, ?_, law a P P' aK aL hp' ha, law b Q Q' bK bL hq' hb⟩
  · intro x y
    refine add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr (hd y).2) (hK x y))
      (mul_nonneg (hd (y+c)).1 (hK x (y+c)))) (mul_nonneg (hL _ _) ?_)
    split
    · exact (hn y).1
    · exact (hn y).2.1
  · intro x
    have shift : (∑ y, D (y+c)*K x (y+c)) = ∑ y, D y*K x y :=
      Equiv.sum_comp (Equiv.addRight c) (fun y => D y * K x y)
    have pair (y : V) :
        (if x (Fin.last k) = 0 then U y else T y) +
        (if x (Fin.last k) = 0 then U (y+c) else T (y+c)) = R := by
      split
      · exact (hn y).2.2.1
      · exact (hn y).2.2.2
    simp only [H, Finset.sum_add_distrib]
    rw [shift, hsum (L (Fin.init x)) _ R pair, rL, ← Finset.sum_add_distrib]
    simp_rw [← add_mul, sub_add_cancel, ← Finset.mul_sum, rK]
    ring

end SketchRegion
