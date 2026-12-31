import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Order.DenselyOrdered

namespace ClockCone

theorem separator {ι : Type*} [Fintype ι] (C : Set (ι → ℝ)) (hC : Convex ℝ C)
    (hz : (0 : ι → ℝ) ∈ C) (hd : ∀ x ∈ C, ¬ ∀ i, 0 < x i) :
    ∃ g : (ι → ℝ) →L[ℝ] ℝ, (∀ x ∈ C, g x ≤ 0) ∧
      (∀ x, (∀ i, 0 < x i) → 0 < g x) ∧ (∀ x, (∀ i, 0 ≤ x i) → 0 ≤ g x) := by
  let P : Set (ι → ℝ) := Set.univ.pi (fun _ : ι => Set.Ioi (0 : ℝ))
  have hc : Convex ℝ P := convex_pi (fun ⦃_⦄ _ => convex_Ioi 0)
  have ho : IsOpen P := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi)
  have hdis : Disjoint P C := Set.disjoint_left.mpr fun {x} hx h =>
    hd x h (fun i => hx i (Set.mem_univ i))
  obtain ⟨f, u, hp, hc'⟩ := geometric_hahn_banach_open hc ho hC hdis
  have hu : u ≤ 0 := by simpa using hc' 0 hz
  have hweak (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) : f x ≤ u := by
    let v : ℝ → ι → ℝ := fun t i => x i + t
    have hv : Continuous v := continuous_pi fun _ => continuous_const.add continuous_id
    have hzero : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
      rw [closure_Ioi]
      exact Set.mem_Ici.mpr (le_refl (0 : ℝ))
    have hv0 : v 0 = x := funext fun i => add_zero (x i)
    have hbound : f (v 0) ≤ u :=
      ContinuousWithinAt.closure_le (f := f ∘ v) (g := fun _ => u) hzero
        (f.continuous.comp hv).continuousWithinAt continuousWithinAt_const
        (fun t ht => (hp (v t) (fun i _ => add_pos_of_nonneg_of_pos (hx i) ht)).le)
    rwa [hv0] at hbound
  have h0 : 0 ≤ u := by simpa using hweak 0 (fun _ => le_rfl)
  refine ⟨-f, ?_, ?_, ?_⟩
  · intro x hx
    exact neg_nonpos.mpr (h0.trans (hc' x hx))
  · intro x hx
    exact neg_pos.mpr ((hp x (fun i _ => hx i)).trans_le hu)
  · intro x hx
    exact neg_nonneg.mpr ((hweak x hx).trans hu)

end ClockCone
