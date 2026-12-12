import SplcCube
import KuhnFixedPoint

noncomputable section
namespace SplcMarket

/-- Cubical Brouwer with arbitrary finite coordinates. The Lipschitz estimate
is needed only on the cube itself. -/
theorem finite_box {A : Type} [Fintype A] (T : (A → ℝ) → A → ℝ) {c : ℝ}
    (hc : 0 ≤ c)
    (mem : ∀ x, (∀ t, 0 ≤ x t) → ∀ t, 0 ≤ T x t ∧ T x t ≤ 1)
    (lip : ∀ x y, (∀ t, 0 ≤ x t) → (∀ t, 0 ≤ y t) →
      ∀ δ : ℝ, 0 ≤ δ → (∀ t, |x t - y t| ≤ δ) → ∀ t, |T x t - T y t| ≤ c * δ) :
    ∃ x : A → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ T x = x := by
  let n := Fintype.card A
  let e : A ≃ Fin n := Fintype.equivFin A
  let read (x : @KuhnGrid.unit_cube n) (i : A) := x.val (e i)
  have nonneg (x : @KuhnGrid.unit_cube n) (i : A) : 0 ≤ read x i := x.property.1 (e i)
  let f : @KuhnGrid.unit_cube n → @KuhnGrid.unit_cube n := fun x =>
    ⟨fun j => T (read x) (e.symm j), fun j => (mem _ (nonneg x) (e.symm j)).1,
      fun j => (mem _ (nonneg x) (e.symm j)).2⟩
  have hf : LipschitzWith ⟨c,hc⟩ f := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    change dist (f x).val (f y).val ≤ c * dist x.val y.val
    apply (dist_pi_le_iff (mul_nonneg hc dist_nonneg)).mpr
    intro j
    rw [Real.dist_eq]
    apply lip _ _ (nonneg x) (nonneg y) _ dist_nonneg _ (e.symm j)
    intro t
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x.val y.val (e t)
  obtain ⟨x, hx⟩ := KuhnGrid.fixed_point_unit_cube (n := n) ⟨f,hf.continuous⟩
  refine ⟨read x, fun i => ⟨nonneg x i, x.property.2 (e i)⟩, ?_⟩
  funext i
  have eq : T (read x) (e.symm (e i)) = read x i :=
    congrArg (fun z : @KuhnGrid.unit_cube n => z.val (e i)) hx
  rwa [e.symm_apply_apply] at eq

namespace Market

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [Nonempty I] (M : Market I J K)

theorem has_fixed_state : ∃ s, M.Domain s ∧ M.step s = s := by
  have hc : 0 ≤ M.modulus * (1 + Fintype.card I) :=
    mul_nonneg M.modulus_pos.le (by positivity)
  obtain ⟨x, hx, hf⟩ := finite_box M.onCube hc (fun _ h => M.onCube_range h)
    (fun _ _ h g _ hd hn => M.onCube_bound h g hd hn)
  have h := fun i => (hx i).1
  refine ⟨M.fromCube x, M.fromCube_mem h, ?_⟩
  exact (M.fromCube_step h).symm.trans (congrArg M.fromCube hf)

theorem has_zero_residual : ∃ s, M.Residual s 0 := by
  obtain ⟨s,h,eq⟩ := M.has_fixed_state
  exact ⟨s,h,le_rfl,fun i j k => by simp [eq], fun i => by simp [eq],
    fun i j => by simp [eq]⟩

/-- Existence over the reals, including zero slopes and padded segments. -/
theorem exists_exact : ∃ x p, M.Solution 0 x p := by
  obtain ⟨s,hs⟩ := M.has_zero_residual
  exact ⟨_,_,exact_solution hs⟩

end Market
end SplcMarket
end

#print axioms SplcMarket.finite_box
#print axioms SplcMarket.Market.has_fixed_state
#print axioms SplcMarket.Market.has_zero_residual
#print axioms SplcMarket.Market.exists_exact
