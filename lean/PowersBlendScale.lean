import PowersBlend

set_option autoImplicit false
set_option warningAsError true

namespace PowerLaw

open Set MeasureTheory

private theorem blend_nonpos {t : ℝ} (ht : t ≤ 0) : blend t = 0 := by
  have ht' : t / 2 ≤ 0 := div_nonpos_iff.mpr (.inr ⟨ht, by norm_num⟩)
  rw [blend, max_eq_left ((min_le_right _ _).trans ht),
    max_eq_left ((min_le_right _ _).trans ht'), add_zero, zero_div]

private theorem blend_div_concave {s : Set ℝ} (hs : Convex ℝ s) (y : ℝ)
    (hy : ∀ t ∈ s, 0 ≤ t / y) : ConcaveOn ℝ s (fun t => blend (t / y)) := by
  have linear : ∀ c : ℝ, ConcaveOn ℝ s (fun t => t / c) := by
    intro c
    refine ⟨hs, ?_⟩
    intro x _ z _ a b _ _ _
    exact le_of_eq (by simp only [smul_eq_mul]; ring)
  have one := concaveOn_const (1 : ℝ) hs
  have avg := ((one.inf (linear y)).add (one.inf (linear (y * 2)))).smul
    (show 0 ≤ (2 : ℝ)⁻¹ by norm_num)
  refine avg.congr ?_
  intro t ht
  change (2 : ℝ)⁻¹ * (min 1 (t / y) + min 1 (t / (y * 2))) = blend (t / y)
  rw [blend, max_eq_right (le_min zero_le_one (hy t ht)),
    max_eq_right (le_min zero_le_one (div_nonneg (hy t ht) (by norm_num))),
    div_mul_eq_div_div, mul_comm, ← div_eq_mul_inv]

theorem blend_scale (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : TwoUniforms μ) (y : ℝ) :
    ConvexOn ℝ (Iic 0) (fun t : ℝ => μ.real {x : ℝ | x*y ≤ t}) ∧
    ConcaveOn ℝ (Ici 0) (fun t : ℝ => μ.real {x : ℝ | x*y ≤ t}) := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have law (t : ℝ) : μ.real {x : ℝ | x*y ≤ t} = 1 - blend (t / y) := by
      rw [← h.2.2, show {x : ℝ | x*y ≤ t} = Ici (t / y) by
        ext x; exact (div_le_iff_of_neg hy).symm]
    constructor
    · have hc := blend_div_concave (convex_Iic 0) y
        (fun _ ht => div_nonneg_of_nonpos (mem_Iic.mp ht) hy.le)
      exact ((convexOn_const (1 : ℝ) (convex_Iic _)).sub hc).congr fun t _ => (law t).symm
    · refine (concaveOn_const (1 : ℝ) (convex_Ici _)).congr ?_
      intro t ht
      simp only [law, blend_nonpos (div_nonpos_iff.mpr (.inl ⟨mem_Ici.mp ht, hy.le⟩)), sub_zero]
  · constructor
    · have below {t : ℝ} (ht : t < 0) : μ.real {x : ℝ | x*0 ≤ t} = 0 := by
        simp [ht.not_ge]
      refine convexOn_iff_slope_mono_adjacent.mpr ⟨convex_Iic _, ?_⟩
      intro a b c _ hc hab hbc
      have hb := hbc.trans_le (mem_Iic.mp hc)
      rw [below hb, below (hab.trans hb), sub_self, zero_div, sub_zero]
      exact div_nonneg measureReal_nonneg (sub_nonneg.mpr hbc.le)
    · refine (concaveOn_const (1 : ℝ) (convex_Ici _)).congr ?_
      intro t ht
      simp [mem_Ici.mp ht, Measure.real]
  · have law (t : ℝ) : μ.real {x : ℝ | x*y ≤ t} = blend (t / y) := by
      rw [← h.2.1, show {x : ℝ | x*y ≤ t} = Iic (t / y) by
        ext x; exact (le_div_iff₀ hy).symm]
    constructor
    · refine (convexOn_const (0 : ℝ) (convex_Iic _)).congr ?_
      intro t ht
      simp only [law, blend_nonpos (div_nonpos_iff.mpr (.inr ⟨mem_Iic.mp ht, hy.le⟩))]
    · exact (blend_div_concave (convex_Ici 0) y
        (fun _ ht => div_nonneg (mem_Ici.mp ht) hy.le)).congr fun t _ => (law t).symm

end PowerLaw
