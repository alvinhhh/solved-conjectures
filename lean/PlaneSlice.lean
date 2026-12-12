import PlaneBase

/-! Finite slice averages and the degree of products and truncated savings. -/

namespace SteinerTime
open Finset
noncomputable section
universe u v
variable {α : Type u} {ι : Type v}

section Averages
variable [Fintype α]

theorem slice_avg_add (k : ℕ) (f g : Finset α → ℝ) :
    avg k (f + g) = avg k f + avg k g := by
  simp only [avg, Pi.add_apply, sum_add_distrib, add_div]

theorem slice_avg_sub (k : ℕ) (f g : Finset α → ℝ) :
    avg k (f - g) = avg k f - avg k g := by
  simp only [avg, Pi.sub_apply, sum_sub_distrib, sub_div]

theorem slice_avg_smul (k : ℕ) (a : ℝ) (f : Finset α → ℝ) :
    avg k (a • f) = a * avg k f := by
  simp only [avg, Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_div_assoc]

theorem slice_avg_sum (k : ℕ) (s : Finset ι) (f : ι → Finset α → ℝ) :
    avg k (∑ i ∈ s, f i) = ∑ i ∈ s, avg k (f i) := by
  simp only [avg, Finset.sum_apply]
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

end Averages

variable [DecidableEq α]

theorem Low.finset_sum {d : ℕ} (s : Finset ι) (f : ι → Finset α → ℝ)
    (hf : ∀ i ∈ s, Low d (f i)) : Low d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Low.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact Low.add (hf i (mem_insert_self _ _)) (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem Low.const (d : ℕ) (a : ℝ) : Low d (fun _ : Finset α => a) := by
  have he : (fun _ : Finset α => a) = a • subInd (∅ : Finset α) := by
    funext E
    simp [subInd]
  rw [he]
  exact Low.scale _ (Low.atom _ (by simp))

theorem Low.mono {d e : ℕ} {f : Finset α → ℝ} (hf : Low d f) (h : d ≤ e) : Low e f := by
  induction hf with
  | atom T hT => exact Low.atom T (hT.trans h)
  | zero => exact Low.zero
  | add _ _ ih jh => exact Low.add ih jh
  | scale a _ ih => exact Low.scale a ih

theorem low_mul (d e : ℕ) (f g : Finset α → ℝ) (hf : Low d f) (hg : Low e g) :
    Low (d+e) (f*g) := by
  induction hf with
  | zero => rw [zero_mul]; exact Low.zero
  | add _ _ ih jh => rw [add_mul]; exact Low.add ih jh
  | scale a _ ih => rw [smul_mul_assoc]; exact Low.scale a ih
  | atom T hT =>
    induction hg with
    | zero => rw [mul_zero]; exact Low.zero
    | add _ _ ih jh => rw [mul_add]; exact Low.add ih jh
    | scale a _ ih => rw [mul_smul_comm]; exact Low.scale a ih
    | atom R hR =>
      have he : subInd T * subInd R = subInd (T ∪ R) := by
        funext E
        by_cases ht : T ⊆ E <;> simp [subInd, union_subset_iff, ht]
      rw [he]
      exact Low.atom _ ((card_union_le T R).trans (Nat.add_le_add hT hR))

private theorem slice_subInd_sum (L E : Finset α) (h : ℕ) :
    (∑ T ∈ L.powersetCard h, subInd T E) = ((L ∩ E).card.choose h : ℝ) := by
  have he : (L.powersetCard h).filter (· ⊆ E) = (L ∩ E).powersetCard h := by
    ext T
    simp only [mem_filter, mem_powersetCard, subset_inter_iff]
    exact and_right_comm
  simp only [subInd, sum_boole, he, card_powersetCard]

theorem low_trunc (D : Family α) (H : ℕ) : Low H (truncSaving D H) := by
  have he : truncSaving D H =
      ∑ h ∈ Icc 2 H, (-1 : ℝ)^h • (∑ L ∈ D, ∑ T ∈ L.powersetCard h, subInd T) := by
    funext E
    simp only [truncSaving, col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sum,
      slice_subInd_sum]
  rw [he]
  refine Low.finset_sum _ _ fun h hh => Low.scale _ ?_
  refine Low.finset_sum _ _ fun L _ => Low.finset_sum _ _ fun T hT => Low.atom T ?_
  exact (mem_powersetCard.mp hT).2.le.trans (mem_Icc.mp hh).2

variable [Fintype α]

theorem slice_avg_subInd (T : Finset α) (k : ℕ) (hk : k ≤ Fintype.card α) :
    avg k (subInd T) = (k.choose T.card : ℝ) / ((Fintype.card α).choose T.card : ℝ) := by
  by_cases hT : T.card ≤ k
  · have hk' : ((Fintype.card α).choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hk).ne'
    have ht' : ((Fintype.card α).choose T.card : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (hT.trans hk)).ne'
    unfold avg full subInd
    rw [sum_boole, card_filter_powersetCard_subset T univ k (subset_univ _) hT,
      card_univ, div_eq_div_iff hk' ht', mul_comm, mul_comm (k.choose T.card : ℝ)]
    exact_mod_cast (Nat.choose_mul (n := Fintype.card α) hT).symm
  · have hz : ∀ E ∈ full α k, subInd T E = 0 := by
      intro E hE
      exact ite_eq_right fun h => hT ((card_le_card h).trans (mem_powersetCard.mp hE).2.le)
    rw [avg, sum_eq_zero hz, Nat.choose_eq_zero_of_lt (lt_of_not_ge hT)]
    simp

theorem low_avg (d : ℕ) (f : Finset α → ℝ) (hf : Low d f) :
    ∃ c : ℕ → ℝ, ∀ k : ℕ, k ≤ Fintype.card α → avg k f = binEval d c k := by
  induction hf with
  | atom T hT =>
    refine ⟨fun j => if j = T.card then 1 / ((Fintype.card α).choose T.card : ℝ) else 0,
      fun k hk => ?_⟩
    rw [slice_avg_subInd T k hk, binEval,
      sum_eq_single_of_mem T.card (mem_range.mpr (Nat.lt_succ_of_le hT))]
    · simp [div_eq_mul_inv, mul_comm]
    · intro j _ hj
      simp [hj]
  | zero =>
    exact ⟨fun _ => 0, fun k _ => by simp [avg, binEval]⟩
  | add _ _ ih jh =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨b, hb⟩ := jh
    refine ⟨fun j => c j + b j, fun k hk => ?_⟩
    rw [slice_avg_add, hc k hk, hb k hk]
    simp only [binEval, add_mul, sum_add_distrib]
  | scale a _ ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨fun j => a * c j, fun k hk => ?_⟩
    rw [slice_avg_smul, hc k hk]
    simp only [binEval, mul_sum, mul_assoc]

theorem low_symm (d : ℕ) (f : Finset α → ℝ) (hf : Low d f) :
    Low d (symmSlice f) := by
  obtain ⟨c, hc⟩ := low_avg d f hf
  have he : symmSlice f = ∑ h ∈ range (d+1), c h • (∑ T ∈ full α h, subInd T) := by
    funext E
    rw [symmSlice, hc E.card (card_le_univ E)]
    simp only [binEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, full, slice_subInd_sum,
      univ_inter]
  rw [he]
  refine Low.finset_sum _ _ fun h hh => Low.scale _ ?_
  refine Low.finset_sum _ _ fun T hT => Low.atom T ?_
  exact (mem_powersetCard.mp hT).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hh))

/-- Pascal's identity makes a forward difference shift the coefficient sequence. -/
theorem slice_binEval_diff (d : ℕ) (c : ℕ → ℝ) (k : ℕ) :
    binEval (d+1) c (k+1) - binEval (d+1) c k = binEval d (fun i => c (i+1)) k := by
  unfold binEval
  rw [sum_range_succ' _ (d+1), sum_range_succ' _ (d+1)]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ', Nat.cast_add, mul_add,
    sum_add_distrib, add_sub_add_right_eq_sub, add_sub_cancel_right]

theorem coeff_bound (d : ℕ) (c : ℕ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hc : ∀ k : ℕ, k ≤ d → |binEval d c k| ≤ b) (h : ℕ) (hh : h ≤ d) :
    |c h| ≤ 2^h * b := by
  induction h generalizing d c b with
  | zero =>
    have h0 := hc 0 (Nat.zero_le d)
    rw [binEval, sum_range_succ'] at h0
    simpa using h0
  | succ h ih =>
    cases d with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hh)
    | succ d =>
      have hdiff : ∀ k : ℕ, k ≤ d → |binEval d (fun i => c (i+1)) k| ≤ b + b := by
        intro k hk
        rw [← slice_binEval_diff]
        exact (abs_sub _ _).trans (add_le_add (hc _ (Nat.succ_le_succ hk))
          (hc k (Nat.le_succ_of_le hk)))
      have step := ih d (fun i => c (i+1)) (b+b) (add_nonneg hb hb) hdiff
        (Nat.le_of_succ_le_succ hh)
      rw [pow_succ, mul_assoc, two_mul]
      exact step


end
end SteinerTime

#print axioms SteinerTime.slice_avg_add
#print axioms SteinerTime.slice_avg_sub
#print axioms SteinerTime.slice_avg_smul
#print axioms SteinerTime.slice_avg_sum
#print axioms SteinerTime.Low.finset_sum
#print axioms SteinerTime.Low.const
#print axioms SteinerTime.Low.mono
#print axioms SteinerTime.low_mul
#print axioms SteinerTime.low_trunc
#print axioms SteinerTime.slice_avg_subInd
#print axioms SteinerTime.low_avg
#print axioms SteinerTime.low_symm
#print axioms SteinerTime.slice_binEval_diff
#print axioms SteinerTime.coeff_bound
