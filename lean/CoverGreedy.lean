import CoverBasic

open Finset

namespace CoverIndex

/-- One residue contains at least the average number of uncovered points. -/
private lemma large_fiber (u : Finset ℕ) {d : ℕ} (hd : 0 < d) :
    ∃ a < d, #u ≤ d * #{x ∈ u | x % d = a} := by
  obtain ⟨a, ha, hmax⟩ := exists_max_image (range d)
    (fun b => #{x ∈ u | x % d = b}) ⟨0, mem_range.mpr hd⟩
  refine ⟨a, mem_range.mp ha, ?_⟩
  calc
    #u = ∑ b ∈ range d, #{x ∈ u | x % d = b} :=
      card_eq_sum_card_fiberwise (f := fun x => x % d)
        (fun x _ => mem_range.mpr (Nat.mod_lt x hd))
    _ ≤ ∑ _b ∈ range d, #{x ∈ u | x % d = a} := sum_le_sum hmax
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

/-- Keep the old choices and cover a large fibre of the complement. -/
private lemma greedy_gain {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {s : Finset ℕ} (hds : d ∉ s) (f : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, (1 - (#(points n s f) : ℚ) / n) / d ≤
      (#(points n (insert d s) g) : ℚ) / n - (#(points n s f) : ℚ) / n := by
  let u := range n \ points n s f
  obtain ⟨a, ha, havg⟩ := large_fiber u hd
  let g := Function.update f d a
  refine ⟨g, ?_⟩
  have hdis : Disjoint (points n s f) (u.filter fun x => x % d = a) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (mem_filter.mp hy).1).2 hx
  have hadd : #(points n s f) + #{x ∈ u | x % d = a} ≤
      #(points n (insert d s) g) := by
    rw [← card_union_of_disjoint hdis]
    apply card_le_card
    intro x hx
    rcases mem_union.mp hx with hold | hnew
    · obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hold
      refine mem_biUnion.mpr ⟨e, mem_insert_of_mem he, ?_⟩
      have hed : e ≠ d := fun h => hds (h ▸ he)
      simpa only [g, Function.update_of_ne hed] using hxe
    · obtain ⟨hxu, hxa⟩ := mem_filter.mp hnew
      refine mem_biUnion.mpr ⟨d, mem_insert_self _ _, mem_cell.mpr
        ⟨mem_range.mp (mem_sdiff.mp hxu).1, ?_⟩⟩
      simpa only [g, Function.update_self, Nat.ModEq, Nat.mod_eq_of_lt ha] using hxa
  have htotal : #u + #(points n s f) = n := by
    unfold u
    rw [card_sdiff_add_card_eq_card (points_subset n s f), card_range]
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hdq, ← sub_div, div_mul_eq_mul_div, le_div_iff₀ hnq,
    sub_mul, one_mul, div_mul_cancel₀ _ hnq.ne']
  have hmul : #u + d * #(points n s f) ≤ d * #(points n (insert d s) g) := by
    rw [add_comm]
    exact (Nat.add_le_add_left havg _).trans (by rw [← Nat.left_distrib]; exact Nat.mul_le_mul_left d hadd)
  have hq : (#u : ℚ) + d * #(points n s f) ≤ d * #(points n (insert d s) g) := by
    exact_mod_cast hmul
  have heq : (#u : ℚ) + #(points n s f) = n := by exact_mod_cast htotal
  linarith only [heq, hq]

private lemma potential_step {v z w t : ℚ} (hv : v ≤ 1) (hz : 0 ≤ z)
    (hzv : z ≤ v) (ht : 0 ≤ t) (hgain : (1 - z) * t ≤ w - z) :
    (1 - v) * z + z ^ 2 / 2 + (1 - v) * t ≤ (1 - v) * w + w ^ 2 / 2 := by
  have h := mul_le_mul_of_nonneg_left hgain (add_nonneg (sub_nonneg.mpr hv) hz)
  linarith only [h, sq_nonneg (w - z), mul_nonneg (mul_nonneg hz (sub_nonneg.mpr hzv)) ht]

private lemma greedy_partial {n : ℕ} (hn : 0 < n) (s : Finset ℕ) (hs : s ⊆ mods n) :
    ∃ f : ℕ → ℕ, (1 - rho n) * (∑ d ∈ s, (1 : ℚ) / d) ≤
      (1 - rho n) * ((#(points n s f) : ℚ) / n) + ((#(points n s f) : ℚ) / n) ^ 2 / 2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [points]⟩
  | @insert d s hds ih =>
    have hs' : s ⊆ mods n := (subset_insert d s).trans hs
    have hd := pos_of_mem (hs (mem_insert_self d s))
    obtain ⟨f, hf⟩ := ih hs'
    obtain ⟨g, hg⟩ := greedy_gain hn hd hds f
    refine ⟨g, ?_⟩
    have hbound : (#(points n s f) : ℚ) / n ≤ rho n :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_points_le hs' f) (by positivity)
    rw [sum_insert hds, add_comm ((1 : ℚ) / d), mul_add]
    exact (add_le_add hf le_rfl).trans (potential_step (rho_le_one hn)
      (by positivity) hbound (by positivity) (by rw [mul_one_div]; exact hg))

theorem greedy {n : ℕ} (hn : 0 < n) :
    (1 - rho n) * mass n ≤ rho n - rho n ^ 2 / 2 := by
  obtain ⟨f, hf⟩ := greedy_partial hn (mods n) (Subset.rfl)
  apply hf.trans
  let z := (#(points n (mods n) f) : ℚ) / n
  have hz : 0 ≤ z := by unfold z; positivity
  have hbound : z ≤ rho n :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_hits_le n f) (by positivity)
  change (1 - rho n) * z + z ^ 2 / 2 ≤ _
  linarith only [mul_nonneg (sub_nonneg.mpr hbound) (add_nonneg
    (sub_nonneg.mpr (rho_le_one hn)) (add_nonneg (show 0 ≤ (1 : ℚ) by norm_num) hz))]

end CoverIndex
