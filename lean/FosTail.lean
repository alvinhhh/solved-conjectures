import FosCube
import FosRank

/-! Distribution of an order statistic on the unit cube. -/

namespace Fos
open MeasureTheory Finset
noncomputable section

private def side {n : ℕ} (t : ℝ) (A : Finset (Fin n)) (i : Fin n) : Set ℝ :=
  if i ∈ A then Set.Icc 0 t else Set.Ioc t 1

private def box {n : ℕ} (t : ℝ) (A : Finset (Fin n)) : Set (Fin n → ℝ) :=
  Set.univ.pi (side t A)

private theorem box_measurable {n : ℕ} (t : ℝ) (A : Finset (Fin n)) :
    MeasurableSet (box t A) := by
  apply MeasurableSet.univ_pi
  intro i
  unfold side
  split
  · exact measurableSet_Icc
  · exact measurableSet_Ioc

private theorem box_labels {n : ℕ} {t : ℝ} {A : Finset (Fin n)} {y : Fin n → ℝ}
    (hy : y ∈ box t A) : (univ.filter fun i => y i ≤ t) = A := by
  ext i
  simp only [mem_filter, mem_univ, true_and]
  have hi : y i ∈ side t A i := hy i (Set.mem_univ i)
  by_cases h : i ∈ A
  · rw [side, ite_eq_left h] at hi
    exact iff_of_true hi.2 h
  · rw [side, ite_eq_right h] at hi
    exact iff_of_false (not_le.mpr hi.1) h

private theorem box_measure {n : ℕ} (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (A : Finset (Fin n)) :
    (cube n).real (box t A) = t^A.card * (1-t)^(n-A.card) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have he (i : Fin n) : (μ (side t A i)).toReal = if i ∈ A then t else 1-t := by
    unfold side μ
    split
    · have h : Set.Icc 0 t ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩
      rw [Measure.restrict_eq_self _ h, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ht.1]
    · have h : Set.Ioc t 1 ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx => ⟨ht.1.trans hx.1.le, hx.2⟩
      rw [Measure.restrict_eq_self _ h, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
  change ((Measure.pi (fun _ : Fin n => μ)) (Set.univ.pi (side t A))).toReal = _
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [he]
  have hc : (univ.filter fun i => i ∉ A) = univ \ A := by ext i; simp
  rw [Finset.prod_ite, filter_mem_eq_of_subset (subset_univ A), hc, prod_const, prod_const,
    card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]

theorem tail_probability (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (cube n).real {y | t < rankValue y k} =
      ∑ j ∈ Finset.range k, (n.choose j : ℝ) * t^j * (1-t)^(n-j) := by
  let s := (univ : Finset (Fin n)).powerset.filter fun A => A.card < k
  have hd : Set.PairwiseDisjoint (s : Set (Finset (Fin n))) (box t) := by
    intro A _ B _ hne
    exact Set.disjoint_left.mpr fun _ ha hb => hne ((box_labels ha).symm.trans (box_labels hb))
  have hsets : {y | t < rankValue y k} =ᵐ[cube n] ⋃ A ∈ s, box t A := by
    filter_upwards [cube_injective n, cube_bounds n] with y hin hb
    apply propext
    change t < rankValue y k ↔ y ∈ ⋃ A ∈ s, box t A
    rw [rank_tail y hin k hk hn t]
    constructor
    · intro hcard
      let A := univ.filter fun i => y i ≤ t
      refine Set.mem_iUnion₂.mpr ⟨A, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hcard⟩, ?_⟩
      intro i _
      change y i ∈ side t A i
      unfold side
      split
      · next h => exact ⟨(hb i).1, (mem_filter.mp h).2⟩
      · next h => exact ⟨lt_of_not_ge fun hi => h (mem_filter.mpr ⟨mem_univ _, hi⟩), (hb i).2⟩
    · intro h
      obtain ⟨A,hA,hy⟩ := Set.mem_iUnion₂.mp h
      rw [box_labels hy]
      exact (mem_filter.mp hA).2
  rw [measureReal_congr hsets, measureReal_biUnion_finset hd (fun A _ => box_measurable t A)]
  simp_rw [box_measure t ht]
  have he := sum_fiberwise_eq_sum_filter (univ : Finset (Fin n)).powerset (range k)
    Finset.card (fun A => t^A.card * (1-t)^(n-A.card))
  simp only [mem_range] at he
  unfold s
  rw [← he]
  refine sum_congr rfl fun j _ => ?_
  rw [← powersetCard_eq_filter]
  calc
    _ = ∑ _A ∈ (univ : Finset (Fin n)).powersetCard j, t^j * (1-t)^(n-j) :=
      sum_congr rfl fun A hA => by rw [(mem_powersetCard.mp hA).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ,
      Fintype.card_fin, mul_assoc]

end
end Fos

#print axioms Fos.tail_probability
