import SevenMove

/-! Indicator functions for a point or pair remaining uncollected. -/

namespace SevenCoupons
noncomputable section
open Finset

def keeps (t s : Region) : ℝ := if t ⊆ s then 1 else 0

def retain (p : Law) (t : Region) : ℝ := avg p fun x => keeps t x.val

theorem keeps_inter (t s u : Region) : keeps t (s ∩ u) = keeps t s * keeps t u := by
  by_cases hs : t ⊆ s <;> by_cases hu : t ⊆ u <;>
    simp [keeps,subset_inter_iff,hs,hu]

theorem loss_keeps (p : Law) (t s : Region) :
    loss p (keeps t) s = (1-retain p t) * keeps t s := by
  unfold loss transit retain
  simp only [keeps_inter,avg_scale]
  ring

theorem retain_one (p : Law) (i : Point) : retain p {i} = marginal p i := by
  simp [retain,marginal,keeps,has]

theorem retain_two (p : Law) (i j : Point) (hne : i ≠ j) :
    retain p {i,j} = joint p i j := by
  unfold retain joint
  apply congrArg (avg p)
  funext x
  by_cases hi : i ∈ x.val <;> by_cases hj : j ∈ x.val <;>
    simp [keeps,has,partnerMark,insert_subset_iff,hi,hj,Ne.symm hne]

theorem clock_single (p : Law) (R : Value) (h : Clock p R) (i : Point) :
    (1 - marginal p i) * R {i} = 1 := by
  have he : ∀ x : Triple, R ({i} ∩ x.val) = R {i} * has x i := by
    intro x
    by_cases hi : i ∈ x.val
    · rw [inter_eq_left.mpr (singleton_subset_iff.mpr hi)]
      simp [has,hi]
    · have hd : ({i} : Region) ∩ x.val = ∅ := by
        ext j
        by_cases hj : j = i <;> simp [hj,hi]
      simp [hd,has,hi,h.empty]
  have hr := h.recurs {i}
  rw [loss,transit,indicator_one _ (singleton_ne_empty _)] at hr
  simp only [he,avg_scale] at hr
  unfold marginal
  linarith

theorem marginal_small (p : Law) (R : Value) (h : Clock p R) (i : Point) :
    0 < 1 - marginal p i := by
  by_contra! he
  have hq := mul_nonpos_of_nonpos_of_nonneg he (clock_nonneg p R h {i})
  rw [clock_single _ _ h] at hq
  norm_num at hq

def oneTime (p : Law) (t s : Region) := (1/(1-retain p t)) * keeps t s

def twoTime (p : Law) (t s : Region) := rate (1-retain p t) * keeps t s

theorem loss_oneTime (p : Law) (t s : Region) (ht : 0 < 1-retain p t) :
    loss p (oneTime p t) s = keeps t s := by
  unfold oneTime
  rw [loss_mul,loss_keeps,← mul_assoc,one_div,inv_mul_cancel₀ ht.ne',one_mul]

theorem loss_twoTime (p : Law) (t s : Region) (ht : 0 < 1-retain p t) :
    loss p (twoTime p t) s = oneTime p t s := by
  unfold oneTime twoTime
  rw [loss_mul,loss_keeps,← mul_assoc]
  have he : rate (1-retain p t)*(1-retain p t) = 1/(1-retain p t) := by
    unfold rate
    field_simp
  rw [he]

def unionValue (f : Region → Value) (i j : Point) : Value :=
  fun s => f {i} s + f {j} s - f {i,j} s

theorem union_loss (p : Law) (f g : Region → Value) (i j : Point)
    (h : ∀ t s, 0 < 1-retain p t → loss p (f t) s = g t s)
    (hi : 0 < 1-retain p {i}) (hj : 0 < 1-retain p {j}) (hij : 0 < 1-retain p {i,j})
    (s : Region) : loss p (unionValue f i j) s = unionValue g i j s := by
  unfold unionValue
  rw [loss_sub,loss_add,h _ _ hi,h _ _ hj,h _ _ hij]

theorem union_le (i j : Point) (s : Region) : unionValue keeps i j s ≤ indicator s := by
  by_cases he : s = ∅
  · simp [unionValue,he,keeps,indicator_zero]
  rw [indicator_one _ he]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> norm_num [unionValue,keeps,insert_subset_iff,hi,hj]

theorem pair_lower (p : Law) (R G : Value) (h : Clock p R) (g : Second p R G)
    (i j : Point) (hne : i ≠ j) (s : Region) (hi : i ∈ s) (hj : j ∈ s) :
    rate (1-marginal p i) + rate (1-marginal p j) - rate (1-joint p i j) ≤ G s := by
  have hi' : 0 < 1-retain p {i} := by rw [retain_one]; exact marginal_small _ _ h _
  have hj' : 0 < 1-retain p {j} := by rw [retain_one]; exact marginal_small _ _ h _
  have hij : 0 < 1-retain p {i,j} := by
    rw [retain_two p i j hne]
    linarith [(joint_bounds p h.valid i j).2,marginal_small p R h i]
  have h₁ : ∀ u, unionValue (oneTime p) i j u ≤ R u := by
    apply comparison p R h
    · simp [unionValue,oneTime,keeps,h.empty]
    · intro u
      rw [union_loss p _ keeps i j (loss_oneTime p) hi' hj' hij,h.recurs]
      exact union_le i j u
  have h₂ : ∀ u, unionValue (twoTime p) i j u ≤ G u := by
    apply comparison p R h
    · simp [unionValue,twoTime,keeps,g.empty]
    · intro u
      rw [union_loss p _ (oneTime p) i j (loss_twoTime p) hi' hj' hij,g.recurs]
      exact h₁ u
  simpa [unionValue,twoTime,retain_one,retain_two p i j hne,keeps,insert_subset_iff,hi,hj] using h₂ s

theorem single_lower (p : Law) (R G : Value) (h : Clock p R) (g : Second p R G)
    (i : Point) (s : Region) (hi : i ∈ s) : rate (1-marginal p i) ≤ G s := by
  have hi' : 0 < 1-retain p {i} := by rw [retain_one]; exact marginal_small _ _ h _
  have h₁ : ∀ u, oneTime p {i} u ≤ R u := by
    apply comparison p R h
    · simp [oneTime,keeps,h.empty]
    · intro u
      rw [loss_oneTime p _ _ hi',h.recurs]
      simpa [unionValue] using union_le i i u
  have h₂ : ∀ u, twoTime p {i} u ≤ G u := by
    apply comparison p R h
    · simp [twoTime,keeps,g.empty]
    · intro u
      rw [loss_twoTime p _ _ hi',g.recurs]
      exact h₁ u
  simpa [twoTime,retain_one,keeps,hi] using h₂ s

theorem clock_isolation (p : Law) (R G : Value) (h : Clock p R) (g : Second p R G)
    (hr : R univ ≤ 297/100) (hbest : Best R) :
    ∃ x, 0 < p x ∧ Isolated p x := by
  apply isolated_of_rates p h.valid
  · intro i
    by_contra! hf
    have hm : 0 < marginal p i := by unfold scaleFloor at hf; linarith
    obtain ⟨x,hx,hi⟩ := avg_exists p (fun x => has x i) h.valid hm
    have hi' : i ∈ x.val := by by_contra he; simp [has,he] at hi
    have ht := (single_lower p R G h g i x.val hi').trans (active_bound p R G h g hr hbest x hx)
    have hk := marginal_small p R h i
    unfold rate at ht
    exact (one_div_lt_one_div_of_lt (pow_pos hk 2) (pow_lt_pow_left₀ hf hk.le (by decide : 2 ≠ 0))).not_ge ht
  · intro i j hm
    obtain ⟨x,hx,hq⟩ := avg_exists p (partnerMark i j) h.valid hm
    have hi : i ∈ x.val := by by_contra he; simp [partnerMark,has,he] at hq
    have hj : j ∈ x.val.erase i := by
      by_contra he
      rw [partnerMark,ite_eq_right he,mul_zero] at hq
      exact lt_irrefl _ hq
    exact (pair_lower p R G h g i j (mem_erase.mp hj).1.symm x.val hi (mem_erase.mp hj).2).trans
      (active_bound p R G h g hr hbest x hx)

end
end SevenCoupons
