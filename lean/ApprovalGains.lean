import ApprovalCore

namespace ApprovalBound
noncomputable section
open Finset

variable {I C : Type} [Fintype I] [DecidableEq C] {A : I → Finset C}
    {μ : Masses I} {W : Finset C} {c : C}

theorem fresh_absent (A : I → Finset C) (W : Finset C) (c : C) (f : I → ℝ) :
    (∑ i ∈ fresh A W c, f i) + (∑ i ∈ absent A (insert c W), f i) =
    ∑ i ∈ absent A W, f i := by
  have he : absent A (insert c W) = (absent A W).filter fun i => c ∉ A i := by
    ext i
    simp [absent, disjoint_insert_right, and_comm]
  rw [he]
  exact sum_filter_add_sum_filter_not (absent A W) (fun i => c ∈ A i) f

theorem gain_nonneg (A : I → Finset C) (μ : Masses I) (W : Finset C) (c : C) :
    0 ≤ gain A μ W c :=
  sum_nonneg fun i _ => (μ.pos i).le

theorem represented_insert (A : I → Finset C) (μ : Masses I) (W : Finset C) (c : C) :
    represented A μ (insert c W) = represented A μ W + gain A μ W c := by
  unfold represented gain
  linarith only [fresh_absent A W c μ.val]

theorem represented_le (A : I → Finset C) (μ : Masses I) (W : Finset C) :
    represented A μ W ≤ 1 :=
  sub_le_self _ (sum_nonneg fun i _ => (μ.pos i).le)

theorem gain_insert_le (A : I → Finset C) (μ : Masses I) (W : Finset C) (c d : C) :
    gain A μ (insert c W) d ≤ gain A μ W d := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (μ.pos i).le)
  intro i hi
  simp only [fresh, absent, mem_filter, disjoint_insert_right] at hi ⊢
  exact ⟨⟨hi.1.1, hi.1.2.2⟩, hi.2⟩

theorem gain_zero (A : I → Finset C) (μ : Masses I) (hc : c ∈ W) :
    gain A μ W c = 0 := by
  have hem : fresh A W c = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi', hc'⟩ := mem_filter.mp hi
    exact disjoint_left.mp (mem_filter.mp hi').2 hc' hc
  simp only [gain, hem, sum_empty]

theorem gain_rest (A : I → Finset C) (μ : Masses I) (W : Finset C) (c : C) :
    represented A μ W + gain A μ W c ≤ 1 :=
  (represented_insert A μ W c).symm.le.trans (represented_le A μ _)

def Safe (A : I → Finset C) (μ : Masses I) (W : Finset C) : Prop :=
  ∀ d : C, 0 < gain A μ W d →
    (W.card : ℝ) * gain A μ W d < represented A μ W + gain A μ W d

theorem represented_empty (A : I → Finset C) (μ : Masses I) :
    represented A μ ∅ = 0 := by
  simp [represented, absent, μ.total]

theorem Safe.start (A : I → Finset C) (μ : Masses I) : Safe A μ ∅ := by
  intro d hd
  simpa [represented_empty] using hd

theorem Safe.jr (a : Safe A μ W) : JR A μ W := by
  intro S hS hcommon
  obtain ⟨d, hd⟩ := hcommon
  by_contra! hs
  have he : S ⊆ fresh A W d := by
    intro i hi
    refine mem_filter.mpr ⟨?_, hd i hi⟩
    refine mem_filter.mpr ⟨mem_univ _, disjoint_left.mpr ?_⟩
    exact fun c hia hw => hs i hi c hw hia
  have hx : 1 ≤ (W.card : ℝ)*gain A μ W d :=
    hS.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg he (fun i _ _ => (μ.pos i).le)) (Nat.cast_nonneg _))
  have gp : 0 < gain A μ W d := by
    by_contra! h
    linarith only [hx, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg W.card) h]
  exact (not_lt_of_ge (gain_rest A μ W d)) (hx.trans_lt (a d gp))

theorem Safe.step (a : Safe A μ W) (hc : c ∉ W)
    (opt : (∀ d, d ∉ W → gain A μ W d ≤ gain A μ W c) ∨
      ((∀ d, d ∉ W → (W.card : ℝ) * gain A μ W d ≤ represented A μ W) ∧
       1-represented A μ W ≤ 0 ∨
       (∀ d, d ∉ W → (W.card : ℝ) * gain A μ W d ≤ represented A μ W) ∧
       0 < gain A μ W c)) :
    Safe A μ (insert c W) := by
  intro d hd
  have hmono := gain_insert_le A μ W c d
  have hpos := hd.trans_le hmono
  have hn : d ∉ W := fun h => (ne_of_gt hpos) (gain_zero A μ h)
  have hm := mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg W.card)
  rw [represented_insert, card_insert_of_notMem hc, Nat.cast_add, Nat.cast_one]
  rcases opt with o | ⟨_, full⟩ | ⟨o, gainpos⟩
  · linarith only [hm, a d hpos, o d hn]
  · linarith only [full, hpos, gain_rest A μ W d]
  · linarith only [hm, o d hn, gainpos]

end
end ApprovalBound
