import SevenSlope

/-! A pairwise derivative bound forces an isolated triple. -/
namespace SevenCoupons
noncomputable section
open Finset

def marginal (p : Law) (i : Point) : ℝ := avg p fun x => has x i

def partnerMark (i j : Point) (x : Triple) : ℝ :=
  has x i * (if j ∈ x.val.erase i then 1 else 0)

def joint (p : Law) (i j : Point) : ℝ := avg p (partnerMark i j)

theorem marginal_total (p : Law) (hp : Distribution p) : ∑ i, marginal p i = 3 := by
  unfold marginal
  rw [← avg_sum p univ has]
  have he : ∀ x : Triple, ∑ i, has x i = 3 := by
    intro x
    rw [sum_has, univ_inter, x.property]
    norm_num
  simp only [he, avg_const p hp.total]

theorem mark_sum (i : Point) (x : Triple) : ∑ j, partnerMark i j x = 2 * has x i := by
  unfold partnerMark
  rw [← mul_sum, ← sum_filter]
  by_cases hi : i ∈ x.val
  · have he : (univ.filter fun j => j ∈ x.val.erase i) = x.val.erase i := by
      ext j
      simp
    rw [he, sum_const, card_erase_of_mem hi, x.property, nsmul_eq_mul]
    norm_num [mul_comm]
  · simp [has,hi]

theorem joint_total (p : Law) (i : Point) : ∑ j, joint p i j = 2 * marginal p i := by
  unfold joint marginal
  rw [← avg_sum p univ (fun x j => partnerMark i j x)]
  simp only [mark_sum, avg_scale]

theorem mark_nonneg (i j : Point) (x : Triple) : 0 ≤ partnerMark i j x := by
  unfold partnerMark has
  split <;> split <;> norm_num

theorem joint_bounds (p : Law) (hp : Distribution p) (i j : Point) :
    0 ≤ joint p i j ∧ joint p i j ≤ marginal p i := by
  refine ⟨avg_pos _ _ hp.nonneg (mark_nonneg _ _), ?_⟩
  unfold joint marginal avg
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hp.nonneg x)
  by_cases hi : i ∈ x.val
  · simp only [partnerMark,has,ite_eq_left hi,one_mul]
    split <;> norm_num
  · simp [partnerMark,has,hi]

theorem partners_of_active (p : Law) (hp : Distribution p) (i : Point)
    (hc : (partners (joint p i)).card ≤ 2) (x : Triple) (hx : 0 < p x) (hi : i ∈ x.val) :
    x.val.erase i = partners (joint p i) := by
  apply eq_of_subset_of_card_le
  · intro j hj
    refine mem_filter.mpr ⟨mem_univ _, avg_at p _ hp (mark_nonneg i j) x hx ?_⟩
    simp [partnerMark, hi, has, hj]
  · rwa [card_erase_of_mem hi, x.property]

theorem isolated_of_partners (p : Law) (hp : Distribution p) (i : Point)
    (hi : 0 < marginal p i) (hmax : ∀ j, marginal p j ≤ marginal p i)
    (hc : (partners (joint p i)).card ≤ 2) :
    ∃ x : Triple, i ∈ x.val ∧ p x = marginal p i ∧ Isolated p x := by
  obtain ⟨x,hx,hit⟩ := avg_exists p (fun x => has x i) hp hi
  have hi' : i ∈ x.val := by
    by_contra h
    simp [has,h] at hit
  have hu : ∀ z : Triple, 0 < p z → i ∈ z.val → x = z := by
    intro z hz hiz
    have he := (partners_of_active p hp i hc x hx hi').trans
      (partners_of_active p hp i hc z hz hiz).symm
    apply Subtype.ext
    rw [← insert_erase hi', he, insert_erase hiz]
  have he : p x = marginal p i := by
    rw [← avg_mass p x]
    refine avg_active p _ _ hp ?_
    intro z hz
    by_cases h : i ∈ z.val
    · simp [mass,has,h,hu z hz h]
    · have hn : x ≠ z := by rintro rfl; exact h hi'
      simp [mass,has,h,hn]
  refine ⟨x,hi',he,?_⟩
  intro z hz hzx
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨hjx,hjz⟩ := mem_inter.mp hj
  have ht : 0 < avg p (fun y => has y j - mass x y) := by
    apply avg_at _ _ hp _ z hz
    · simp [has,mass,hjz,Ne.symm hzx]
    · intro y
      by_cases h : x = y
      · subst y
        simp [has,mass,hjx]
      · unfold mass has
        rw [ite_eq_right h]
        split <;> norm_num
  rw [avg_sub,avg_mass,he] at ht
  exact (not_lt_of_ge (hmax j)) (sub_pos.mp ht)

theorem isolated_of_rates (p : Law) (hp : Distribution p)
    (hl : ∀ i, scaleFloor ≤ 1-marginal p i)
    (hg : ∀ i j, 0 < joint p i j →
       rate (1-marginal p i)+rate (1-marginal p j)-rate (1-joint p i j) ≤ rate scaleFloor) :
    ∃ x, 0 < p x ∧ Isolated p x := by
  obtain ⟨i,_,hmax⟩ := exists_max_image (univ : Finset Point) (marginal p) univ_nonempty
  have hmx : ∀ j, marginal p j ≤ marginal p i := fun j => hmax j (mem_univ _)
  have hm : 3/7 ≤ marginal p i := by
    have h₁ := sum_le_sum (s := (univ : Finset Point)) fun j _ => hmx j
    rw [marginal_total p hp,sum_const,all_seven,nsmul_eq_mul] at h₁
    norm_num at h₁
    linarith
  have hc := partner_limit _ _ _ hm (hl i) hmx (joint_bounds p hp i)
    (marginal_total p hp) (joint_total p i) (hg i)
  have hi : 0 < marginal p i := by linarith
  obtain ⟨x,_,he,hx⟩ := isolated_of_partners p hp i hi hmx hc
  exact ⟨x,hi.trans_eq he.symm,hx⟩

end
end SevenCoupons
