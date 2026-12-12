import KuhnFixedPoint

/-! A complete simplex yields a specified vertex, at the original resolution.
The first-deficit labelling and cubical Sperner theorem are in KuhnFixedPoint
and KuhnCube. No subsequence argument is needed for this bound. -/
noncomputable section
namespace SplcMarket.Grid

open KuhnGrid

variable {A : Type} {n p : ℕ} (e : A ≃ Fin n)
  (T : (A → ℝ) → A → ℝ)
  (mem : ∀ x, (∀ t, 0 ≤ x t) → ∀ t, 0 ≤ T x t ∧ T x t ≤ 1)

def point (p : ℕ) (v : Fin n → Fin (p+1)) (t : A) : ℝ :=
  ((v (e t)).val : ℝ) / p

def liftMap (x : @unit_cube n) : @unit_cube n :=
  ⟨fun j => T (fun i => x.val (e i)) (e.symm j),
   fun j => (mem _ (fun i => x.property.1 (e i)) (e.symm j)).1,
   fun j => (mem _ (fun i => x.property.1 (e i)) (e.symm j)).2⟩

def grid (hp : 0 < p) := @sperner_cube_of_function n (liftMap e T mem) p hp

theorem point_mem (v : Fin n → Fin (p+1)) (t : A) :
    0 ≤ point e p v t ∧ point e p v t ≤ 1 :=
  ⟨(discrete_map p v).property.1 (e t), (discrete_map p v).property.2 (e t)⟩

theorem image (v : Fin n → Fin (p+1)) (t : A) :
    (liftMap e T mem (discrete_map p v)).val (e t) = T (point e p v) t := by
  change T (point e p v) (e.symm (e t)) = _
  rw [e.symm_apply_apply]

/-- Every vertex with the final label in any complete simplex works. -/
theorem residual (hp : 0 < p) {c : ℝ}
    (lip : ∀ x y, (∀ t, 0 ≤ x t) → (∀ t, 0 ≤ y t) →
      ∀ δ : ℝ, 0 ≤ δ → (∀ t, |x t - y t| ≤ δ) → ∀ t, |T x t - T y t| ≤ c * δ)
    {v : Fin (n+1) → Fin n → Fin (p+1)}
    (hv : complete_simplex (grid e T mem hp) n v)
    {a : Fin (n+1)} (ha : (grid e T mem hp).RL (v a) = n) (t : A) :
    |T (point e p (v a)) t - point e p (v a) t| ≤ (1 + c) / p := by
  let f := liftMap e T mem
  have h₀ : point e p (v a) t ≤ T (point e p (v a)) t := by
    rw [← image e T mem]
    apply (reduced_label_props_3 f (discrete_map p (v a)) (e t)).2
    change (grid e T mem hp).RL (v a) > (e t).val
    rw [ha]
    exact (e t).isLt
  obtain ⟨b,hb⟩ := (complete_simplex_iff (SC := grid e T mem hp) n v hv.1).mp hv (e t).val (e t).isLt.le
  have h₁ : T (point e p (v b)) t ≤ point e p (v b) t := by
    rw [← image e T mem]
    exact (reduced_label_props_3 f (discrete_map p (v b)) (e t)).1 hb
  have near (u : A) : |point e p (v a) u - point e p (v b) u| ≤ 1 / (p : ℝ) := by
    have h := le_add_one_of_simplex (grid e T mem hp) v hv.1
    have hdist := dist_discrete_map p hp (v a) (v b) (fun i => ⟨h a b i,h b a i⟩)
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (discrete_map p (v a)).val (discrete_map p (v b)).val
      (e u)).trans hdist
  have h₂ := le_of_abs_le (lip _ _ (fun u => (point_mem e (v a) u).1)
    (fun u => (point_mem e (v b) u).1) _ (by positivity) near t)
  have h₃ := neg_le_of_abs_le (near t)
  rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
  rw [show (1 + c) / (p : ℝ) = 1/p + c*(1/p) by ring]
  linarith only [h₂,h₃,h₁]

end SplcMarket.Grid
end

#print axioms SplcMarket.Grid.point
#print axioms SplcMarket.Grid.liftMap
#print axioms SplcMarket.Grid.grid
#print axioms SplcMarket.Grid.point_mem
#print axioms SplcMarket.Grid.image
#print axioms SplcMarket.Grid.residual
