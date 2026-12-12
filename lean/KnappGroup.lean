import KnappWeights

open Finset
noncomputable section
namespace Knapp
variable {α : Type*} [DecidableEq α]
open scoped Classical

private theorem lower_sum {I U : Finset α} (hi : I ⊆ U)
    (f : Finset α → ℤ) :
    (∑ W ∈ U.powerset, if I ⊆ W then f (W \ I) else 0) =
      ∑ D ∈ (U \ I).powerset, f D := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun W => W \ I) (fun D => I ∪ D) ?_ ?_ ?_ ?_ ?_
  · intro W hW
    obtain ⟨hWU, _⟩ := mem_filter.mp hW
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hWU) (Subset.refl _))
  · intro D hD
    have hd := mem_powerset.mp hD
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset hi (hd.trans sdiff_subset)),
      subset_union_left⟩
  · intro W hW
    exact union_sdiff_of_subset (mem_filter.mp hW).2
  · intro D hD
    have hd := mem_powerset.mp hD
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun t => t.1.resolve_left t.2,
      fun t => ⟨Or.inr t, (mem_sdiff.mp (hd t)).2⟩⟩
  · exact fun _ _ => rfl

private theorem lower_cancel {I U : Finset α} (hi : I ⊆ U) :
    (∑ W ∈ U.powerset, if I ⊆ W then (-1 : ℤ) ^ (W \ I).card else 0) =
      if I = U then 1 else 0 := by
  rw [lower_sum hi (fun D => (-1 : ℤ) ^ D.card), sum_powerset_neg_one_pow_card]
  have h : U \ I = ∅ ↔ I = U :=
    ⟨fun t => Subset.antisymm hi (sdiff_eq_empty_iff_subset.mp t),
      fun t => by rw [t, Finset.sdiff_self]⟩
  simp only [h]

private theorem rank_group (G : IntervalGreedoid α) (S N : Finset α) (k : ℕ)
    (f : Finset α → ℤ) :
    (∑ U ∈ S.powerset, if rank G U = k then delta G N U * f U else 0) =
      ∑ F ∈ S.powerset, if rank G F = k ∧ closure G S F = F then
        delta G N F * (∑ U ∈ F.powerset, if rank G U = k then f U else 0) else 0 := by
  let T := S.powerset.filter (fun U => rank G U = k)
  let C := S.powerset.filter (fun F => rank G F = k ∧ closure G S F = F)
  have hmap : ∀ U ∈ T, closure G S U ∈ C := by
    intro U hU
    obtain ⟨hUS, hrU⟩ := mem_filter.mp hU
    have hsub := mem_powerset.mp hUS
    exact mem_filter.mpr ⟨mem_powerset.mpr (closure_subset G S U),
      (rank_closure G S U hsub).trans hrU, closure_idem G S U hsub⟩
  have hfiber (F : Finset α) (hF : F ∈ C) :
      T.filter (fun U => closure G S U = F) =
        F.powerset.filter (fun U => rank G U = k) := by
    obtain ⟨hFS, hrF, hcF⟩ := mem_filter.mp hF
    ext U
    constructor
    · intro h
      obtain ⟨hU, hcU⟩ := mem_filter.mp h
      obtain ⟨hUS, hrU⟩ := mem_filter.mp hU
      exact mem_filter.mpr ⟨mem_powerset.mpr
        (by simpa [hcU] using subset_closure G (mem_powerset.mp hUS)), hrU⟩
    · intro h
      obtain ⟨hUF', hrU⟩ := mem_filter.mp h
      have hUF := mem_powerset.mp hUF'
      refine mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_powerset.mpr (hUF.trans (mem_powerset.mp hFS)), hrU⟩, ?_⟩
      exact (closure_eq_of_rank_eq G S U F hUF (hrU.trans hrF.symm)).trans hcF
  change (∑ U ∈ S.powerset, if rank G U = k then delta G N U * f U else 0) = _
  rw [← Finset.sum_filter]
  change (∑ U ∈ T, delta G N U * f U) = _
  calc
    _ = ∑ F ∈ C, ∑ U ∈ T.filter (fun U => closure G S U = F),
        delta G N U * f U := (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ = ∑ F ∈ C, delta G N F *
        (∑ U ∈ F.powerset.filter (fun U => rank G U = k), f U) := by
      refine sum_congr rfl fun F hF => ?_
      rw [hfiber F hF, Finset.mul_sum]
      refine sum_congr rfl fun U hU => ?_
      obtain ⟨hUF, hrU⟩ := mem_filter.mp hU
      have hrF := (mem_filter.mp hF).2.1
      have hd : delta G N U = delta G N F := by
        unfold delta
        rw [unlocked_eq_of_rank_eq G N U F (mem_powerset.mp hUF)
          (hrU.trans hrF.symm)]
      rw [hd]
    _ = _ := by simp only [C, Finset.sum_filter]

private theorem sum_fullWeight (G : IntervalGreedoid α) (k : ℕ) (F : Finset α) :
    (∑ U ∈ F.powerset, fullWeight G k U) =
      if rank G F = k then alt G k F else 0 := by
  calc
    _ = ∑ U ∈ F.powerset, ∑ W ∈ F.powerset,
        if W ⊆ U then
          (if rank G W = k then (-1 : ℤ) ^ (U \ W).card * alt G k W else 0)
        else 0 := by
      refine sum_congr rfl fun U hU => ?_
      exact sub_sum (mem_powerset.mp hU) _
    _ = ∑ W ∈ F.powerset,
        if rank G W = k then (if W = F then 1 else 0) * alt G k W else 0 := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun W hW => ?_
      by_cases hrW : rank G W = k
      · simp only [hrW, ite_true]
        calc
          _ = (∑ U ∈ F.powerset, if W ⊆ U then (-1 : ℤ) ^ (U \ W).card else 0) *
              alt G k W := by
            rw [Finset.sum_mul]
            exact sum_congr rfl fun U _ => by split <;> simp
          _ = _ := by rw [lower_cancel (mem_powerset.mp hW)]
      · simp [hrW]
    _ = _ := by
      have h (W : Finset α) :
          (if rank G W = k then (if W = F then 1 else 0) * alt G k W else 0) =
            if W = F then (if rank G F = k then alt G k F else 0) else 0 := by
        by_cases hWF : W = F <;> simp [hWF]
      simp_rw [h]
      simp

private theorem rank_sum_fullWeight (G : IntervalGreedoid α) (k : ℕ) (F : Finset α)
    (hrF : rank G F = k) :
    (∑ U ∈ F.powerset, if rank G U = k then fullWeight G k U else 0) =
      alt G k F := by
  have hzero (U : Finset α) (hUF : U ⊆ F) (hrU : rank G U ≠ k) :
      fullWeight G k U = 0 := by
    unfold fullWeight
    refine sum_eq_zero fun W hW => ?_
    have hWU := mem_powerset.mp hW
    have hne : rank G W ≠ k := by
      intro hrW
      have h₁ := rank_mono G hWU
      have h₂ := rank_mono G hUF
      omega
    simp [hne]
  calc
    _ = ∑ U ∈ F.powerset, fullWeight G k U := by
      refine sum_congr rfl fun U hU => ?_
      by_cases hrU : rank G U = k
      · simp [hrU]
      · simp [hrU, hzero U (mem_powerset.mp hU) hrU]
    _ = _ := by rw [sum_fullWeight, ite_eq_left hrF]

theorem defect_group (G : IntervalGreedoid α) (S N : Finset α) (k : ℕ) :
    defect G S N k = ∑ F ∈ S.powerset,
      if rank G F = k ∧ closure G S F = F then
        delta G N F *
          ((∑ I ∈ F.powerset, if G.feasible I ∧ I.card = k then (1 : ℤ) else 0) -
            alt G k F)
      else 0 := by
  unfold defect
  rw [rank_group]
  refine sum_congr rfl fun F _ => ?_
  by_cases hclosed : rank G F = k ∧ closure G S F = F
  · simp only [hclosed]
    apply congrArg (fun z : ℤ => delta G N F * z)
    calc
      _ = (∑ U ∈ F.powerset, if rank G U = k then (if G.feasible U then (1 : ℤ) else 0) else 0) -
          ∑ U ∈ F.powerset, if rank G U = k then fullWeight G k U else 0 := by
        rw [← Finset.sum_sub_distrib]
        exact sum_congr rfl fun U _ => by split <;> simp
      _ = _ := by
        rw [rank_sum_fullWeight G k F hclosed.1]
        apply congrArg (fun z : ℤ => z - alt G k F)
        refine sum_congr rfl fun U _ => ?_
        by_cases hf : G.feasible U
        · simp [hf, rank_eq_card G hf]
        · simp [hf]
  · simp [hclosed]

#print axioms defect_group
end Knapp
