import SixGallaiCliques

/-! The five-block induction step, including the exceptional three-colour case. -/
namespace SixGallai
open Finset

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {col : V → V → C} {U I : Finset V} {X : V → Finset V} {K R S : Finset C}

omit [DecidableEq C] in
/-- With one internal colour, the largest block limits each of the other four. -/
theorem five_sum (w : V → ℕ) (five : I.card = 5)
    (pair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → w i + w j ≤ 5) :
    ∑ i ∈ I, w i ≤ 11 := by
  by_cases allSmall : ∀ i ∈ I, w i ≤ 2
  · have h : ∑ i ∈ I, w i ≤ ∑ _i ∈ I, (2 : ℕ) := sum_le_sum allSmall
    rw [sum_const_nat (m := 2) (fun _ _ => rfl), five] at h
    omega
  · obtain ⟨i, hi, large⟩ : ∃ i ∈ I, 2 < w i := by
      by_contra h
      exact allSmall (fun i hi => Nat.le_of_not_gt (fun h' => h ⟨i, hi, h'⟩))
    obtain ⟨j, hj, ij⟩ : ∃ j ∈ I, i ≠ j := by
      obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp (show 1 < I.card by omega)
      by_cases ia : i = a
      · exact ⟨b, hb, ia ▸ ab⟩
      · exact ⟨a, ha, ia⟩
    have atMost := pair i hi j hj ij
    have h : ∑ j ∈ I.erase i, w j ≤ ∑ _j ∈ I.erase i, (5 - w i) := by
      apply sum_le_sum
      intro k hk
      obtain ⟨ki, hki⟩ := mem_erase.mp hk
      have := pair i hi k hki ki.symm
      omega
    rw [sum_const_nat (m := 5 - w i) (fun _ _ => rfl), card_erase_of_mem hi, five] at h
    rw [← sum_erase_add _ _ hi]
    omega

theorem Partition.five_three (p : Partition col U I X R) (sym : Symm col)
    (adm : Admissible col U) (pal : Palette col U K) (five : I.card = 5)
    (rem : (K \ R).card = 1) : U.card ≤ 11 := by
  obtain ⟨c, ec⟩ := card_eq_one.mp rem
  have inside : ∀ i ∈ I, Palette col (X i) {c} := by
    intro i hi
    rw [← ec]
    exact p.clean sym adm pal five hi
  rw [p.order]
  apply five_sum _ five
  intro i hi j hj ij
  exact joined_cliques sym adm (p.block_subset hi) (p.block_subset hj)
    (p.2.2.2.1 hi hj ij) (p.2.2.2.2.2 i hi j hj ij).2 (inside i hi) (inside j hj)

/-- Summing the five recursive bounds spends each triangle colour at most once. -/
theorem Partition.five_step (p : Partition col U I X R) (sym : Symm col)
    (adm : Admissible col U) (pal : Palette col U K) (five : I.card = 5)
    (size : K.card = (K \ R).card + 2)
    (ih : ∀ i ∈ I, (X i).card ≤ bound (K \ R).card (colours col (X i) S).card) :
    U.card ≤ bound K.card S.card := by
  let n := (K \ R).card
  rw [p.order, size]
  change _ ≤ bound (n + 2) S.card
  have parity : (n + 2) % 2 = n % 2 := by omega
  by_cases even : n % 2 = 0
  · have block : ∀ i ∈ I, (X i).card ≤ B n := by
      intro i hi
      have h := ih i hi
      change _ ≤ bound n _ at h
      simpa [bound, even] using h
    have h : ∑ i ∈ I, (X i).card ≤ ∑ _i ∈ I, B n := sum_le_sum block
    rw [sum_const_nat (m := B n) (fun _ _ => rfl), five] at h
    simpa [bound, parity, even, B_step] using h
  · have block : ∀ i ∈ I, (X i).card ≤ B n + (colours col (X i) S).card := by
      intro i hi
      refine (ih i hi).trans ?_
      change bound n _ ≤ _
      unfold bound
      split
      · omega
      · exact Nat.add_le_add_left (min_le_left _ _) _
    have h : ∑ i ∈ I, (X i).card ≤ ∑ i ∈ I, (B n + (colours col (X i) S).card) :=
      sum_le_sum block
    rw [sum_add_distrib, sum_const_nat (m := B n) (fun _ _ => rfl), five] at h
    have budget := p.colour_budget sym adm pal five S
    have more := h.trans (Nat.add_le_add_left budget (5 * B n))
    change _ ≤ 5 * B n + min S.card n at more
    simpa [bound, parity, even, B_step] using more

end SixGallai

#print axioms SixGallai.five_sum
#print axioms SixGallai.Partition.five_three
#print axioms SixGallai.Partition.five_step
