import SketchLimit

/-! Averaging deterministic simulations over two independent choices of a mask. -/

noncomputable section
namespace SketchLimit

variable {n k : ℕ} {p q : ℝ}

structure NoiseKernel (k : ℕ) where
  weight : Cube k → Cube k → ℝ
  nonneg : ∀ x y, 0 ≤ weight x y
  total : ∀ x, ∑ y, weight x y = 1

namespace NoiseKernel

def test (K : NoiseKernel k) (r : ℝ) (f : Cube k → ℝ) :=
  ∑ z, mass r z * ∑ y, K.weight z y * f y

def recode (K : NoiseKernel k) (e : Cube k ≃ₗ[Bit] Cube k) : NoiseKernel k where
  weight x y := K.weight x (e.symm y)
  nonneg x y := K.nonneg x (e.symm y)
  total x := (e.symm.toEquiv.sum_comp (K.weight x)).trans (K.total x)

lemma recode_test (K : NoiseKernel k) (e : Cube k ≃ₗ[Bit] Cube k) (r : ℝ)
    (f : Cube k → ℝ) :
    (K.recode e).test r f = K.test r (fun y => f (e y)) := by
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  rw [← e.toEquiv.sum_comp (fun y => (K.recode e).weight z y * f y)]
  simp [recode]

variable {ι : Type*} [Fintype ι]

def mix (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (K : ι → NoiseKernel k) : NoiseKernel k where
  weight x y := ∑ i, w i * (K i).weight x y
  nonneg x y := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ((K i).nonneg _ _)
  total x := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, NoiseKernel.total, mul_one, ht]

lemma mix_test (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (K : ι → NoiseKernel k) (r : ℝ) (f : Cube k → ℝ) :
    (mix w hw ht K).test r f = ∑ i, w i * (K i).test r f := by
  unfold test
  simp only [mix, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i z => ∑ y, w i * (mass r z * ((K i).weight z y * f y)))]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro y _
  ring

end NoiseKernel

/-- Average over a pair of independently chosen unused input vectors. The
    first marginal matters at p, and the second at q. Recode the output
    by the linear basis chosen from the observed columns. -/
theorem random_masks (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (e : Cube k ≃ₗ[Bit] Cube k) (w : Cube n → Cube k)
    (switch : ∀ u v : Cube k, ∃ K : Cube k → Cube k → ℝ,
      (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = 1) ∧
      ∀ f : Cube k → ℝ,
        (∑ z, mass p z * ∑ y, K z y * f y) = (∑ z, mass p z * f (z + u)) ∧
        (∑ z, mass q z * ∑ y, K z y * f y) = (∑ z, mass q z * f (z + v))) :
    ∃ K : NoiseKernel k, ∀ r ∈ ({p, q} : Set ℝ), ∀ f : Cube k → ℝ,
      K.test r f = ∑ z, mass r z * ∑ u, mass r u * f (e u + w z) := by
  choose κ hκ using switch
  let K (i : Cube n × Cube n) : NoiseKernel k :=
    let u := e.symm (w i.1)
    let v := e.symm (w i.2)
    ⟨κ u v, (hκ u v).1, (hκ u v).2.1⟩
  let weight (i : Cube n × Cube n) := mass p i.1 * mass q i.2
  have hn : ∀ i, 0 ≤ weight i :=
    fun i => mul_nonneg (mass_nonneg hp i.1) (mass_nonneg hq i.2)
  have ht : ∑ i, weight i = 1 := by
    simp only [weight, Fintype.sum_prod_type, ← Finset.mul_sum, mass_total, mul_one]
  refine ⟨(NoiseKernel.mix weight hn ht K).recode e, ?_⟩
  intro r hr f
  rw [NoiseKernel.recode_test, NoiseKernel.mix_test, Fintype.sum_prod_type]
  rcases (show r = p ∨ r = q from hr) with hpr | hqr
  · subst r
    have h (i j : Cube n) :
        (K (i,j)).test p (fun y => f (e y)) =
        ∑ u, mass p u * f (e u + w i) := by
      simpa only [K, NoiseKernel.test, map_add, LinearEquiv.apply_symm_apply] using
        ((hκ (e.symm (w i)) (e.symm (w j))).2.2 (fun y => f (e y))).1
    simp only [h, weight, ← Finset.sum_mul, ← Finset.mul_sum, mass_total, mul_one]
  · subst r
    have h (i j : Cube n) :
        (K (i,j)).test q (fun y => f (e y)) =
        ∑ u, mass q u * f (e u + w j) := by
      simpa only [K, NoiseKernel.test, map_add, LinearEquiv.apply_symm_apply] using
        ((hκ (e.symm (w i)) (e.symm (w j))).2.2 (fun y => f (e y))).2
    rw [Finset.sum_comm]
    simp only [h, weight, ← Finset.sum_mul, mass_total, one_mul]

#print axioms random_masks

end SketchLimit
