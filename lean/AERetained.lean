import AEDefs
import AEDecomp
import IVPhi

namespace AERound
open Finset SSI Inverse

variable {α : Type} [DecidableEq α] [Fintype α]

-- Fixing the retained coalition leaves a constant section after rounding.
private theorem rounded_slice (K : Finset α) (v : Game α) {A : Finset α}
    (ha : A ⊆ K) (t : ℝ) : slice K (rounded K v) A t = majority K v A := by
  unfold slice curve
  calc
    _ = ∑ B ∈ Kᶜ.powerset, mass Kᶜ (fun _ => t) B * majority K v A := by
      refine sum_congr rfl fun B hb => ?_
      have hh : (A ∪ B) ∩ K = A := by
        ext j
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨h | h,hk⟩
          · exact h
          · exact (mem_compl.mp (mem_powerset.mp hb h) hk).elim
        · exact fun h => ⟨Or.inl h,ha h⟩
      simp only [rounded, hh]
    _ = _ := by rw [← sum_mul, mass_sum, one_mul]

-- Condition on the other retained voters in the pivotal probability of i.
private theorem swing_slices (K : Finset α) (v : Game α) {i : α}
    (hi : i ∈ K) (t : ℝ) :
    curve univ (diff i v) t = ∑ A ∈ (K.erase i).powerset,
      mass (K.erase i) (fun _ => t) A * (slice K v (insert i A) t - slice K v A t) := by
  have he : curve univ (diff i v) t =
      curve (univ.erase i) (fun S => v (insert i S)) t - curve (univ.erase i) v t := by
    unfold curve
    rw [← sum_sub_distrib]
    simp only [← mul_sub]
    exact avg_diff (fun _ => t) v i
  have hu : univ.erase i = K.erase i ∪ Kᶜ := by
    ext j
    by_cases h : j = i
    · subst j
      simp [hi]
    · by_cases hk : j ∈ K <;> simp [h,hk]
  have hd : Disjoint (K.erase i) Kᶜ := by
    exact disjoint_left.mpr fun _ h h' => mem_compl.mp h' (mem_erase.mp h).2
  rw [he, hu, split_curve hd, split_curve hd, ← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  simp only [slice, insert_union, mul_sub]

private theorem swing_error (K : Finset α) (v : Game α) {i : α}
    (hi : i ∈ K) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |curve univ (diff i (rounded K v)) t - curve univ (diff i v) t| ≤
    ∑ A ∈ K.powerset, mass (K.erase i) (fun _ => t) A *
      |slice K v A t - majority K v A| := by
  have hs := sum_powerset_insert (notMem_erase i K)
    (fun A => mass (K.erase i) (fun _ => t) A * |slice K v A t - majority K v A|)
  rw [insert_erase hi, ← sum_add_distrib] at hs
  rw [swing_slices K _ hi, swing_slices K _ hi, ← sum_sub_distrib, hs]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun A hA => ?_
  have hak : A ⊆ K := (mem_powerset.mp hA).trans (erase_subset _ _)
  have hiak : insert i A ⊆ K := insert_subset_iff.mpr ⟨hi,hak⟩
  have hm := mass_nonneg (fun _ : α => t) (fun _ => ht) (K.erase i) A
  rw [rounded_slice K v hiak, rounded_slice K v hak,
    mass_ignore (fun _ => t) (notMem_erase i K) A,
    ← mul_sub, abs_mul, abs_of_nonneg hm, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hm
  rw [show majority K v (insert i A) - majority K v A -
          (slice K v (insert i A) t - slice K v A t) =
        (slice K v A t - majority K v A) - (slice K v (insert i A) t - majority K v (insert i A))
       by ring]
  exact abs_sub _ _

omit [Fintype α] in
private theorem mass_cont (U A : Finset α) :
    Continuous (fun t : ℝ => mass U (fun _ => t) A) := by
  unfold mass
  apply continuous_finsetProd
  intro j _
  by_cases h : j ∈ A
  · simp only [ite_eq_left h]
    exact continuous_id
  · simp only [ite_eq_right h]
    exact continuous_const.sub continuous_id

theorem retained (K : Finset α) (v : Game α) {i : α} (hi : i ∈ K) :
    |phi (rounded K v) i - phi v i| ≤ ∑ A ∈ K.powerset, ∫ t in (0:ℝ)..1,
      mass (K.erase i) (fun _ => t) A * |slice K v A t - majority K v A| := by
  let f (A : Finset α) (t : ℝ) :=
    mass (K.erase i) (fun _ => t) A * |slice K v A t - majority K v A|
  have hf (A : Finset α) : Continuous (f A) :=
    (mass_cont (K.erase i) A).mul
      (((curve_cont Kᶜ (fun B => v (A ∪ B))).sub continuous_const).abs)
  have hg := curve_cont univ (diff i (rounded K v))
  have hv := curve_cont univ (diff i v)
  rw [phi_integral, phi_integral, ← intervalIntegral.integral_sub
    (hg.intervalIntegrable 0 1) (hv.intervalIntegrable 0 1)]
  change _ ≤ ∑ A ∈ K.powerset, ∫ t in (0:ℝ)..1, f A t
  rw [← intervalIntegral.integral_finsetSum (f:=f) (fun A _ => (hf A).intervalIntegrable 0 1)]
  apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
  apply intervalIntegral.integral_mono_on zero_le_one
    ((hg.sub hv).abs.intervalIntegrable 0 1)
    ((continuous_finsetSum K.powerset (fun A _ => hf A)).intervalIntegrable 0 1)
  exact fun _ ht => swing_error K v hi ht

end AERound

#print axioms AERound.retained
