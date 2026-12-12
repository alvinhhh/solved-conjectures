import KnappRows

open Finset
noncomputable section
namespace Knapp
variable {α : Type*} [DecidableEq α]
open scoped Classical

theorem rank_union_eq_iff_unlocked_empty (G : IntervalGreedoid α) (U J : Finset α)
    (hdis : Disjoint U J) :
    rank G (U ∪ J) = rank G U ↔ unlocked G J U = ∅ := by
  classical
  constructor
  · intro hr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨heJ, hegt⟩ := (mem_unlocked G J U e).mp he
    have hsub : insert e U ⊆ U ∪ J := Finset.insert_subset (Finset.mem_union_right U heJ)
      Finset.subset_union_left
    have hle := rank_mono G hsub
    omega
  · intro hempty
    have hle := rank_mono G (Finset.subset_union_left : U ⊆ U ∪ J)
    by_contra hne
    have hgt : rank G U < rank G (U ∪ J) := by omega
    obtain ⟨B, hB⟩ := exists_basis G U
    obtain ⟨e, heJ, heF⟩ := (rank_unlock_iff G U J B hB hdis).mp hgt
    have heB : e ∉ B := fun he => Finset.disjoint_left.mp hdis (hB.2.1 he) heJ
    have hegt := (rank_insert_gt_iff G U B e hB).mpr ⟨heB, heF⟩
    have hemem := (mem_unlocked G J U e).mpr ⟨heJ, hegt⟩
    simp [hempty] at hemem

theorem contractionRank_le (G : IntervalGreedoid α) (E A B : Finset α)
    (hAE : A ⊆ E) (hB : IsBasis G B A) :
    contractionRank G A B (E \ A) ≤ rank G E - rank G A := by
  unfold contractionRank
  rw [IsBasis.card_eq_rank G hB]
  apply Nat.sub_le_sub_right
  exact rank_mono G (Finset.union_subset (hB.2.1.trans hAE) Finset.sdiff_subset)

theorem contractionRank_full_of_singletons (G : IntervalGreedoid α) (E A B : Finset α)
    (hAE : A ⊆ E) (hB : IsBasis G B (A ∩ singletons G E))
    (hfull : rank G (singletons G E) = rank G E) :
    contractionRank G A B (E \ A) = rank G E - B.card := by
  classical
  let S := singletons G E
  have hher : ∀ D, G.feasible D → D ⊆ S → ∀ C, C ⊆ D → G.feasible C := by
    intro D hD hDS C hCD
    exact (singleton_restriction_hereditary G E D ⟨hD, hDS⟩ C hCD).1
  obtain ⟨D, hD, hDX⟩ := basis_extension_avoids G S S (A ∩ S) B
    (Finset.Subset.refl _) Finset.inter_subset_right hB hher
  have hDtarget : D ⊆ B ∪ (E \ A) := by
    intro d hd
    rcases Finset.mem_union.mp (hDX hd) with hdB | hdRest
    · exact Finset.mem_union_left _ hdB
    · obtain ⟨hdS, hdNot⟩ := Finset.mem_sdiff.mp hdRest
      have hdE : d ∈ E := (Finset.mem_filter.mp hdS).1
      have hdA : d ∉ A := fun h => hdNot (Finset.mem_inter.mpr ⟨h, hdS⟩)
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hdE, hdA⟩)
  have hlower := card_le_rank G hD.1 hDtarget
  rw [IsBasis.card_eq_rank G hD, hfull] at hlower
  have hBE : B ⊆ E := (hB.2.1.trans Finset.inter_subset_left).trans hAE
  have hupper := rank_mono G (Finset.union_subset hBE (Finset.sdiff_subset : E \ A ⊆ E))
  have heq : rank G (B ∪ (E \ A)) = rank G E := Nat.le_antisymm hupper hlower
  unfold contractionRank
  rw [heq]

theorem first_rank_zero_iff (G : IntervalGreedoid α) (E A : Finset α) (hAE : A ⊆ E) :
    rank G A = 0 ↔ A ⊆ E \ singletons G E := by
  rw [rank_zero_iff_no_singletons]
  constructor
  · intro h e heA
    refine mem_sdiff.mpr ⟨hAE heA, ?_⟩
    intro heS
    exact h e heA (mem_filter.mp heS).2
  · intro h e heA heF
    obtain ⟨heE, heNS⟩ := mem_sdiff.mp (h heA)
    exact heNS (mem_filter.mpr ⟨heE, heF⟩)

theorem first_alt_zero (G : IntervalGreedoid α) (A : Finset α) (hr : rank G A = 0) :
    alt G 0 A = 1 := by
  have hterm (I : Finset α) (hI : I ∈ A.powerset) :
      (if G.feasible I then (-1 : ℤ) ^ (0-I.card) else 0) =
      if I = ∅ then 1 else 0 := by
    by_cases hF : G.feasible I
    · have hle := card_le_rank G hF (mem_powerset.mp hI)
      have hzero : I.card = 0 := by omega
      have he : I = ∅ := card_eq_zero.mp hzero
      simp [he, G.empty]
    · have he : I ≠ ∅ := fun h => hF (h.symm ▸ G.empty)
      simp [hF, he]
  unfold alt
  calc
    _ = ∑ I ∈ A.powerset, if I = ∅ then (1 : ℤ) else 0 := sum_congr rfl hterm
    _ = 1 := by simp

theorem first_count_zero (G : IntervalGreedoid α) (E : Finset α) : countAt G E 0 = 1 := by
  have hiff (U : Finset α) : (G.feasible U ∧ U.card = 0) ↔ U = ∅ := by
    constructor
    · exact fun h => card_eq_zero.mp h.2
    · intro h
      subst U
      exact ⟨G.empty, rfl⟩
  unfold countAt
  calc
    _ = ∑ U ∈ E.powerset, if U = ∅ then (1 : ℤ) else 0 := by
      refine sum_congr rfl fun U _ => ?_
      simp only [hiff]
    _ = 1 := by simp

theorem first_row_zero (G : IntervalGreedoid α) (E : Finset α) (b : Finset α → Finset α)
    (hb : Selects G E b) (A V : Finset α) (hAE : A ⊆ E) (hVA : V ⊆ E \ A) :
    rowTerm G E b 0 A V =
      if rank G A = 0 ∧ rank G (E \ A) = rank G E ∧ rank G V = 0 then
        (-1 : ℤ)^V.card else 0 := by
  have hB := hb A hAE
  have hbound := contractionRank_le G E A (b A) hAE hB
  have hAr := rank_mono G hAE
  by_cases hA : rank G A = 0
  · have hbcard : (b A).card = 0 := (IsBasis.card_eq_rank G hB).trans hA
    have hbempty : b A = ∅ := card_eq_zero.mp hbcard
    have hcr (U : Finset α) : cr G b A U = rank G U := by
      simp [cr, contractionRank, hbempty]
    have halt := first_alt_zero G A hA
    have hiff : rank G (E \ A) - rank G V = rank G E ↔
        rank G (E \ A) = rank G E ∧ rank G V = 0 := by
      have hdel := rank_mono G (sdiff_subset : E \ A ⊆ E)
      have hVr := rank_mono G hVA
      omega
    simp only [rowTerm, hcr, Nat.sub_zero, hiff, hA, true_and, halt, one_mul]
    split <;> simp_all
  · have hnot : cr G b A (E \ A) - cr G b A V ≠ rank G E := by
      change contractionRank G A (b A) (E \ A) - contractionRank G A (b A) V ≠ _
      omega
    simp [rowTerm, hnot, hA]

theorem first_zero_rank_sum (G : IntervalGreedoid α) (E L : Finset α) (hLE : L ⊆ E) :
    (∑ V ∈ L.powerset, if rank G V = 0 then (-1 : ℤ)^V.card else 0) =
      if L ∩ (E \ singletons G E) = ∅ then 1 else 0 := by
  rw [← sum_filter]
  have hf : L.powerset.filter (fun V => rank G V = 0) =
      (L ∩ (E \ singletons G E)).powerset := by
    ext V
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hVL, hr⟩
      exact subset_inter hVL ((first_rank_zero_iff G E V (hVL.trans hLE)).mp hr)
    · intro hV
      have hVL := hV.trans inter_subset_left
      exact ⟨hVL, (first_rank_zero_iff G E V (hVL.trans hLE)).mpr
        (hV.trans inter_subset_right)⟩
  rw [hf, sum_powerset_neg_one_pow_card]

theorem first_row_sum_zero (G : IntervalGreedoid α) (E : Finset α) (b : Finset α → Finset α)
    (hb : Selects G E b) (A : Finset α) (hAE : A ⊆ E) :
    (∑ V ∈ (E \ A).powerset, rowTerm G E b 0 A V) =
      if A = E \ singletons G E then
        (if rank G (singletons G E) = rank G E then 1 else 0) else 0 := by
  let N := E \ singletons G E
  change (∑ V ∈ (E \ A).powerset, rowTerm G E b 0 A V) =
    if A = N then (if rank G (singletons G E) = rank G E then 1 else 0) else 0
  have hNS : N ⊆ E := sdiff_subset
  have hsets : (E \ A) ∩ N = N \ A := by
    ext e
    simp only [mem_inter, mem_sdiff]
    constructor
    · exact fun h => ⟨h.2, h.1.2⟩
    · exact fun h => ⟨⟨hNS h.1, h.2⟩, h.1⟩
  have hrow (V : Finset α) (hV : V ∈ (E \ A).powerset) :=
    first_row_zero G E b hb A V hAE (mem_powerset.mp hV)
  by_cases hA : rank G A = 0
  · by_cases hdel : rank G (E \ A) = rank G E
    · calc
        _ = ∑ V ∈ (E \ A).powerset, if rank G V = 0 then (-1 : ℤ)^V.card else 0 := by
          refine sum_congr rfl fun V hV => ?_
          rw [hrow V hV]
          simp [hA, hdel]
        _ = if N \ A = ∅ then 1 else 0 := by
          rw [first_zero_rank_sum G E (E \ A) sdiff_subset]
          change (if (E \ A) ∩ N = ∅ then 1 else 0) = _
          rw [hsets]
        _ = _ := by
          have hAN : A ⊆ N := (first_rank_zero_iff G E A hAE).mp hA
          have heq : N \ A = ∅ ↔ A = N :=
            ⟨fun h => Subset.antisymm hAN (sdiff_eq_empty_iff_subset.mp h),
             fun h => by rw [h, Finset.sdiff_self]⟩
          by_cases hANeq : A = N
          · have hS : singletons G E ⊆ E := filter_subset _ _
            have hEsub : E \ N = singletons G E := Finset.sdiff_sdiff_eq_self hS
            have hfull : rank G (singletons G E) = rank G E := by
              rw [hANeq, hEsub] at hdel
              exact hdel
            rw [ite_eq_left (heq.mpr hANeq), ite_eq_left hANeq, ite_eq_left hfull]
          · rw [ite_eq_right (fun h => hANeq (heq.mp h)), ite_eq_right hANeq]
    · have hz : (∑ V ∈ (E \ A).powerset, rowTerm G E b 0 A V) = 0 := by
        apply sum_eq_zero
        intro V hV
        rw [hrow V hV]
        simp [hA, hdel]
      rw [hz]
      by_cases hANeq : A = N
      · have hS : singletons G E ⊆ E := filter_subset _ _
        have hEsub : E \ N = singletons G E := Finset.sdiff_sdiff_eq_self hS
        have hnfull : rank G (singletons G E) ≠ rank G E := by
          simpa [hANeq, hEsub] using hdel
        simp [hANeq, hnfull]
      · simp [hANeq]
  · have hz : (∑ V ∈ (E \ A).powerset, rowTerm G E b 0 A V) = 0 := by
      apply sum_eq_zero
      intro V hV
      rw [hrow V hV]
      simp [hA]
    rw [hz]
    have hANeq : A ≠ N := by
      intro heq
      apply hA
      apply (first_rank_zero_iff G E A hAE).mpr
      change A ⊆ N
      intro e heA
      exact heq ▸ heA
    simp [hANeq]

theorem first_conv_zero (G : IntervalGreedoid α) (E : Finset α) (b : Finset α → Finset α)
    (hb : Selects G E b) :
    convAt G E b 0 = if rank G (singletons G E) = rank G E then 1 else 0 := by
  unfold convAt
  calc
    _ = ∑ A ∈ E.powerset, if A = E \ singletons G E then
        (if rank G (singletons G E) = rank G E then (1 : ℤ) else 0) else 0 := by
      exact sum_congr rfl fun A hA => first_row_sum_zero G E b hb A (mem_powerset.mp hA)
    _ = _ := by simp [sdiff_subset]

theorem singleton_full (G : IntervalGreedoid α) (E : Finset α)
    (b : Finset α → Finset α) (hb : Selects G E b) (he : CoefficientsAgree G E b) :
    rank G (singletons G E) = rank G E := by
  have hc := he 0 (Nat.zero_le _)
  rw [first_count_zero, first_conv_zero G E b hb] at hc
  by_contra hn
  simp [hn] at hc

#print axioms singleton_full
#print axioms contractionRank_le
#print axioms contractionRank_full_of_singletons
end Knapp
