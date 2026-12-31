import ApprovalCore

namespace ApprovalBound
noncomputable section
open Finset

variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq C]
    {A : I → Finset C}

theorem swap_scores (A : I → Finset C) (w : I → ℝ) (x : C → ℝ) :
    ∑ i, w i * utility A x i = ∑ c, x c * score A w c := by
  simp only [utility, score, backing, mul_sum]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, show univ.filter (fun c => c ∈ A i) = A i from by ext; simp]
  exact sum_congr rfl fun c _ => mul_comm _ _

theorem committee_scores (A : I → Finset C) (w : I → ℝ) (W : Finset C) :
    ∑ i, w i * ((A i ∩ W).card : ℝ) = ∑ c ∈ W, score A w c := by
  classical
  have h := swap_scores A w (fun c => if c ∈ W then 1 else 0)
  have h' (i : I) : utility A (fun c => if c ∈ W then 1 else 0) i =
      ((A i ∩ W).card : ℝ) := by
    unfold utility
    rw [← sum_filter, show (A i).filter (fun c => c ∈ W) = A i ∩ W from by ext; simp]
    simp
  simp only [h', ite_mul, one_mul, zero_mul] at h
  simpa only [← sum_filter, filter_mem_eq_inter, univ_inter] using h

/-- A single comparison against each outsider is enough for all fractional committees. -/
def Budget (W : Finset C) (σ : C → ℝ) (B : ℝ) : Prop :=
  ∀ t : ℝ, (t = 0 ∨ ∃ d, d ∉ W ∧ t = σ d) → ∑ c ∈ W, max (t-σ c) 0 ≤ B

variable {W : Finset C} {σ : C → ℝ} {B : ℝ}

omit [Fintype C] in
theorem Budget.extend (hb : Budget W σ B) {c : C} (hc : c ∉ W) {a : ℝ}
    (hp : 0 ≤ a) (hz : 0 ≤ σ c)
    (h : ∀ d, d ∉ W → σ d - σ c ≤ a) :
    Budget (insert c W) σ (B+a) := by
  intro t ht
  rw [sum_insert hc, add_comm]
  rcases ht with rfl | ⟨d, hd, rfl⟩
  · exact add_le_add (hb 0 (.inl rfl)) (max_le (by linarith only [hz,hp]) hp)
  · have hd' := fun hdw => hd (mem_insert_of_mem hdw)
    exact add_le_add (hb _ (.inr ⟨d, hd', rfl⟩)) (max_le (h _ hd') hp)

omit [Fintype C] [DecidableEq C] in
theorem Budget.mono (hb : Budget W σ B) {B' : ℝ} (hle : B ≤ B') :
    Budget W σ B' :=
  fun t ht => (hb t ht).trans hle

theorem Budget.compare (hb : Budget W σ B) {x : C → ℝ} (hx : Fractional W.card x) :
    (∑ c, x c * σ c) - ∑ c ∈ W, σ c ≤ B := by
  obtain ⟨t, hm, ht⟩ : ∃ t : ℝ, (t = 0 ∨ ∃ d, d ∉ W ∧ t = σ d) ∧
      ∀ c, c ∉ W → σ c ≤ t := by
    by_cases ne : (univ \ W).Nonempty
    · obtain ⟨d, hd, hdmax⟩ := exists_max_image (univ \ W) σ ne
      exact ⟨σ d, .inr ⟨d, (mem_sdiff.mp hd).2, rfl⟩, fun c hc =>
        hdmax c (mem_sdiff.mpr ⟨mem_univ c, hc⟩)⟩
    · exact ⟨0, .inl rfl, fun c hc =>
        (ne ⟨c, mem_sdiff.mpr ⟨mem_univ c, hc⟩⟩).elim⟩
  have pair (c : C) :
      x c * (σ c - t) ≤ if c ∈ W then (σ c - t) + max (t-σ c) 0 else 0 := by
    split
    · by_cases h : t ≤ σ c
      · exact (mul_le_of_le_one_left (sub_nonneg.mpr h) (hx.1 c).2).trans
          (le_add_of_nonneg_right (le_max_right _ _))
      · exact (mul_nonpos_of_nonneg_of_nonpos (hx.1 c).1 (sub_nonpos.mpr (le_of_not_ge h))).trans
          (by linarith only [le_max_left (t-σ c) 0])
    · rename_i h
      exact mul_nonpos_of_nonneg_of_nonpos (hx.1 c).1 (sub_nonpos.mpr (ht c h))
  have sum := sum_le_sum (s := univ) fun c _ => pair c
  simp only [← sum_filter, filter_mem_eq_inter, univ_inter, mul_sub,
    sum_sub_distrib, sum_add_distrib, ← sum_mul, hx.2, sum_const, nsmul_eq_mul] at sum
  linarith only [sum, hb t hm]

theorem Budget.efficient {w : I → ℝ} (hb : Budget W (score A w) B)
    (hw : ∀ i, 0 < w i) (hne : (univ : Finset I).Nonempty)
    (hbound : B ≤ 8/9 * ∑ i, w i) : Efficient A W := by
  intro x hx
  by_contra! bad
  have strict : ∑ i, 8/9 * w i <
      ∑ i, w i * (utility A x i - ((A i ∩ W).card : ℝ)) := by
    apply sum_lt_sum_of_nonempty hne
    intro i _
    rw [mul_comm (8/9 : ℝ)]
    exact mul_lt_mul_of_pos_left (bad i) (hw i)
  simp only [mul_sub, sum_sub_distrib, ← mul_sum, swap_scores, committee_scores] at strict
  exact (not_lt_of_ge ((hb.compare hx).trans hbound)) strict

end
end ApprovalBound
