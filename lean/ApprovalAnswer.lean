import ApprovalMix
import ApprovalPrefixes

namespace ApprovalBound
open Finset
noncomputable section

variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq C]

theorem supporting_ticket [Nonempty I] (A : I → Finset C) (μ : Masses I)
    (ha : ∀ i, (A i).Nonempty) : Nonempty (Ticket A μ) := by
  obtain ⟨y, hy, hp, opt⟩ := exists_comparison A μ ha
  obtain ⟨r, hr, ok⟩ := exists_mix A μ y hy opt
  obtain ⟨bound, supp⟩ := valid_scores A μ y hy hp r hr ok
  let L := (y.2)⁻¹
  let p := utility A y.1
  let f i := μ.val i / (L * p i)
  let w := priceWeight A μ y r
  have hL : 0 < L := inv_pos.mpr hp
  have hl : 1 ≤ L := by
    let i := Classical.arbitrary I
    have hs := (hy.2.2 i).trans (utility_le_one A hy.1 i)
    change 1 ≤ y.2⁻¹
    rw [← one_div, le_div_iff₀ hp, one_mul]
    exact hs
  have hq (i : I) : 0 < p i := hp.trans_le (hy.2.2 i)
  have hcost (i : I) :
      w i = L*(1-delta)*r i + delta*L*f i := by
    change (1-delta)*r i/y.2 + delta*μ.val i /p i =
      L*(1-delta)*r i + delta*L*(μ.val i/(L*p i))
    have h1 : (1-delta)*r i/y.2 = L*(1-delta)*r i := by
      unfold L
      rw [div_eq_mul_inv]
      ring
    rw [h1]
    have hpi := hq i
    field_simp
  refine ⟨⟨L, y.1, w, f, hl, hy.1, ?_, ?_, ?_, ?_, ?_, bound, supp⟩⟩
  · intro i
    change 1 ≤ y.2⁻¹ * p i
    rw [inv_mul_eq_div, le_div_iff₀ hp, one_mul]
    exact hy.2.2 i
  · intro i
    exact mul_div_cancel₀ _ (mul_pos hL (hq i)).ne'
  · exact fun i => div_pos (μ.pos i) (mul_pos hL (hq i))
  · intro i
    rw [hcost]
    exact le_add_of_nonneg_left (mul_nonneg
      (mul_nonneg hL.le (by norm_num [delta])) (hr.1 i))
  · simp only [hcost, sum_add_distrib, ← mul_sum, hr.2]
    ring

/-- The ranking precedes the universal quantifiers over prefix sizes and
fractional committees. An empty ballot makes the efficiency test automatic. -/
theorem all_prefixes (A : I → Finset C) (μ : Masses I) :
    ∃ l : List C, Solves A μ l := by
  classical
  have he : (univ : Finset I).Nonempty := by
    by_contra empty
    have h := μ.total
    rw [not_nonempty_iff_eq_empty.mp empty, sum_empty] at h
    exact zero_ne_one h
  obtain ⟨i,_⟩ := he
  have : Nonempty I := ⟨i⟩
  by_cases ha : ∀ j, (A j).Nonempty
  · obtain ⟨T⟩ := supporting_ticket A μ ha
    exact T.ranking
  · obtain ⟨j, hj⟩ := not_forall.mp ha
    exact empty_ballot A μ j (not_nonempty_iff_eq_empty.mp hj)

def uniform (I : Type) [Fintype I] [Nonempty I] : Masses I where
  val _ := (Fintype.card I : ℝ)⁻¹
  pos _ := inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  total := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

/-- Equal voters, with the exact integer quota inequality and integral
committee utility made explicit. -/
theorem prefix_jr_wfpo [Nonempty I] (A : I → Finset C) :
    ∃ l : List C, l.Nodup ∧ l.toFinset = univ ∧
      ∀ k : ℕ, k ≤ l.length →
        (∀ S : Finset I, Fintype.card I ≤ k*S.card →
          (∃ c, ∀ i ∈ S, c ∈ A i) → ∃ i ∈ S, ∃ c ∈ (l.take k).toFinset, c ∈ A i) ∧
        (∀ x : C → ℝ, (∀ c, 0 ≤ x c ∧ x c ≤ 1) → (∑ c, x c) = (k : ℝ) →
          ∃ i, (∑ c ∈ A i, x c) - ((A i ∩ (l.take k).toFinset).card : ℝ) ≤ 8/9) := by
  obtain ⟨l, hn, hu, all⟩ := all_prefixes A (uniform I)
  refine ⟨l, hn, hu, fun k hk => ?_⟩
  have hc : (l.take k).toFinset.card = k := by
    rw [List.toFinset_card_of_nodup hn.take, List.length_take, min_eq_left hk]
  obtain ⟨hj, he⟩ := all k hk
  constructor
  · intro S hs hcommon
    apply hj S _ hcommon
    simp only [uniform, sum_const, nsmul_eq_mul, hc]
    rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := I)),
      one_mul]
    exact_mod_cast hs
  · intro x hx hsize
    exact he x ⟨hx, by rw [hc]; exact hsize⟩

end
end ApprovalBound
