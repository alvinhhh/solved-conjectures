import ApprovalOrder
import ApprovalScores

namespace ApprovalBound
noncomputable section
open Finset

variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq C]
    {A : I → Finset C} {μ : Masses I} {W : Finset C} {c : C}

namespace Ticket
variable (T : Ticket A μ)

theorem scale_pos : 0 < T.L := lt_of_lt_of_le zero_lt_one T.L_one

theorem w_pos (i : I) : 0 < T.w i :=
  lt_of_lt_of_le (mul_pos (mul_pos delta_pos T.scale_pos) (T.f_pos i)) (T.floor i)

theorem score_nonneg (c : C) : 0 ≤ score A T.w c :=
  sum_nonneg fun i _ => (T.w_pos i).le

theorem f_le (i : I) : T.f i ≤ μ.val i :=
  calc
    _ ≤ T.L * utility A T.q i * T.f i :=
        le_mul_of_one_le_left (T.f_pos i).le (T.cover i)
    _ = _ := T.eq_mass i

theorem F_le : ∑ i, T.f i ≤ 1 :=
  (sum_le_sum (s := univ) fun i _ => T.f_le i).trans_eq μ.total

theorem F_nonneg : 0 ≤ ∑ i, T.f i := sum_nonneg fun i _ => (T.f_pos i).le

theorem fresh_le (W : Finset C) (c : C) :
    ∑ i ∈ fresh A W c, T.f i ≤ gain A μ W c :=
  sum_le_sum fun i _ => T.f_le i

theorem capture (W : Finset C) (c : C) :
    delta * T.L * ∑ i ∈ fresh A W c, T.f i ≤ score A T.w c := by
  rw [mul_sum]
  refine (sum_le_sum (s := fresh A W c) fun i _ => T.floor i).trans ?_
  apply sum_le_sum_of_subset_of_nonneg _ fun i _ _ => (T.w_pos i).le
  exact fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩

/-- On a coverage step we dominate every gain. On a score step it
suffices to dominate the gains of the score-one candidates. -/
theorem mean_gain (W : Finset C) {c : C}
    (hg : ∀ d, d ∉ W → 0 < T.q d → gain A μ W d ≤ gain A μ W c) :
    ∑ i ∈ absent A W, μ.val i * (T.L * utility A T.q i) ≤ T.L * gain A μ W c := by
  have hh : ∑ d, T.q d * gain A μ W d ≤ gain A μ W c := by
    calc
      _ ≤ ∑ d, T.q d * gain A μ W c := by
        refine sum_le_sum fun d _ => ?_
        rcases (T.lottery.1 d).eq_or_lt with h | h
        · simp only [← h, zero_mul, le_refl]
        apply mul_le_mul_of_nonneg_left _ h.le
        by_cases hw : d ∈ W
        · rw [gain_zero _ _ hw]
          exact gain_nonneg _ _ _ _
        · exact hg _ hw h
      _ = _ := by rw [← sum_mul, T.lottery.2, one_mul]
  suffices hi : ∑ i ∈ absent A W, μ.val i * (T.L * utility A T.q i) =
      T.L * ∑ d, T.q d * gain A μ W d by
    rw [hi]
    exact mul_le_mul_of_nonneg_left hh T.scale_pos.le
  unfold gain fresh
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm (s := univ) (t := absent A W)]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, show (univ : Finset C).filter (fun c => c ∈ A i) = A i from by ext; simp]
  unfold utility
  simp only [mul_sum]
  exact sum_congr rfl fun d _ => by ring

theorem mean_bounds (W : Finset C) {c : C}
    (hg : ∀ d, d ∉ W → 0 < T.q d → gain A μ W d ≤ gain A μ W c) :
    1-represented A μ W ≤ T.L * gain A μ W c ∧
    (1-represented A μ W)^2 ≤ (∑ i, T.f i) * (T.L * gain A μ W c) := by
  let v i := μ.val i * (T.L * utility A T.q i)
  have hv (i) : μ.val i ≤ v i := le_mul_of_one_le_right (μ.pos i).le (T.cover i)
  have hv0 (i) : 0 ≤ v i := (μ.pos i).le.trans (hv i)
  have hh : ∑ i ∈ absent A W, v i ≤ _ := T.mean_gain W hg
  have hid (i : I) : μ.val i ^ 2 ≤ T.f i * v i := by
    unfold v
    apply le_of_eq
    rw [sq]
    conv_lhs => rhs; rw [← T.eq_mass i]
    ring
  rw [represented, sub_sub_cancel]
  refine ⟨(sum_le_sum fun i _ => hv i).trans hh, ?_⟩
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul (absent A W)
    (fun i _ => (T.f_pos i).le) (fun i _ => hv0 i) (fun i _ => hid i)
  refine hcs.trans (mul_le_mul ?_ hh (sum_nonneg fun i _ => hv0 i) T.F_nonneg)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (T.f_pos i).le

theorem best_score (W : Finset C) (hne : W ≠ univ) :
    ∃ c, c ∉ W ∧ (∀ d, d ∉ W → score A T.w d ≤ score A T.w c) ∧
      (∀ d, d ∉ W → 0 < T.q d → gain A μ W d ≤ gain A μ W c) := by
  obtain ⟨b, hb, best⟩ := choose_unselected W hne (score A T.w)
  let S := (univ \ W).filter (fun d => score A T.w d = score A T.w b)
  have hS : b ∈ S := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hb⟩,rfl⟩
  obtain ⟨c, hc, maxGain⟩ := exists_max_image S (gain A μ W) ⟨b, hS⟩
  obtain ⟨inSet, eq⟩ := mem_filter.mp hc
  refine ⟨c, (mem_sdiff.mp inSet).2, fun d hd => (best d hd).trans_eq eq.symm, ?_⟩
  intro d hd hp
  apply maxGain
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hd⟩, le_antisymm (best d hd)
    ((T.price b).trans_eq (T.support d hp).symm)⟩

end Ticket
end
end ApprovalBound
