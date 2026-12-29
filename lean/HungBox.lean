import HungSample

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HungSample
open MeasureTheory Finset Set
open scoped Classical

private theorem box_eq_pi {k : ℕ} (s : Finset (Fin k)) (u t : ℝ) :
    box s u t = Set.pi Set.univ (fun j => if j ∈ s then Iio u else Ioi t) := by
  ext x
  simp only [box, Set.mem_ofPred_eq, Set.mem_univ_pi]
  apply forall_congr'
  intro j
  by_cases hj : j ∈ s <;> simp [hj]

theorem box_meas {k : ℕ} (s : Finset (Fin k)) (u t : ℝ) :
    MeasurableSet (box s u t) := by
  rw [box_eq_pi]
  apply MeasurableSet.pi (Set.countable_univ)
  intro j _
  split
  · exact measurableSet_Iio
  · exact measurableSet_Ioi

private theorem unitLaw_left {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    unitLaw.real (Iio u) = u := by
  have h : Iio u ∩ Ioc 0 1 = Ioo 0 u := by
    ext x
    exact ⟨fun hx => ⟨hx.2.1, hx.1⟩, fun hx => ⟨hx.2, hx.1, hx.2.le.trans hu.2⟩⟩
  rw [unitLaw, measureReal_restrict_apply measurableSet_Iio, h,
    Real.volume_real_Ioo_of_le hu.1, sub_zero]

private theorem unitLaw_right {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    unitLaw.real (Ioi t) = 1 - t := by
  have h : Ioi t ∩ Ioc 0 1 = Ioc t 1 := by
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, ht.1.trans_lt hx.1, hx.2⟩⟩
  rw [unitLaw, measureReal_restrict_apply measurableSet_Ioi, h,
    Real.volume_real_Ioc_of_le ht.2]

theorem box_integral {k : ℕ} (s : Finset (Fin k)) {u t : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    (∫ x, (box s u t).indicator (fun _ => z) x ∂sample unitLaw k) =
      z * (u ^ s.card * (1-t)^(k-s.card)) := by
  rw [integral_indicator_const z (box_meas s u t), smul_eq_mul, mul_comm, box_eq_pi,
    measureReal_def, sample, Measure.pi_pi, ENNReal.toReal_prod]
  congr 1
  rw [← Finset.prod_mul_prod_compl s]
  simp only [← measureReal_def]
  have hs : (sᶜ : Finset (Fin k)).card = k - s.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  rw [← hs, ← Finset.prod_const, ← Finset.prod_const]
  congr 1
  · exact Finset.prod_congr rfl fun j hj => by rw [ite_eq_left hj, unitLaw_left hu]
  · exact Finset.prod_congr rfl fun j hj => by
      rw [ite_eq_right (Finset.mem_compl.mp hj), unitLaw_right ht]

end HungSample
