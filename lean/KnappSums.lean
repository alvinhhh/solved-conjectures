import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.SDiff

/-! Finite subset sums for the convolution at y = 1. -/
open Finset
namespace Knapp
variable {α : Type*} [DecidableEq α]

/-- Complementing in U sends the sets containing I to the subsets of U \ I. -/
theorem upper_sum {I U : Finset α} (hi : I ⊆ U) (f : Finset α → ℤ) :
    (∑ W ∈ U.powerset, if I ⊆ W then f (U \ W) else 0) =
      ∑ D ∈ (U \ I).powerset, f D := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun W => U \ W) (fun D => U \ D) ?_ ?_ ?_ ?_ ?_
  · intro W hW
    obtain ⟨_, hIW⟩ := mem_filter.mp hW
    exact mem_powerset.mpr (sdiff_subset_sdiff (Subset.refl _) hIW)
  · intro D hD
    have hd := mem_powerset.mp hD
    refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, ?_⟩
    intro x hx
    exact mem_sdiff.mpr ⟨hi hx, fun h => (mem_sdiff.mp (hd h)).2 hx⟩
  · intro W hW
    exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hW).1)
  · intro D hD
    exact Finset.sdiff_sdiff_eq_self ((mem_powerset.mp hD).trans sdiff_subset)
  · exact fun _ _ => rfl

/-- Extend the summation domain by a zero indicator. -/
theorem sub_sum {I U : Finset α} (hi : I ⊆ U) (f : Finset α → ℤ) :
    (∑ W ∈ I.powerset, f W) =
      ∑ W ∈ U.powerset, if W ⊆ I then f W else 0 := by
  rw [← Finset.sum_filter]
  have h : U.powerset.filter (fun W => W ⊆ I) = I.powerset := by
    ext W
    simp only [mem_filter, mem_powerset]
    exact ⟨fun t => t.2, fun t => ⟨t.trans hi, t⟩⟩
  rw [h]

theorem upper_cancel {I U : Finset α} (hi : I ⊆ U) :
    (∑ W ∈ U.powerset, if I ⊆ W then (-1 : ℤ) ^ (U \ W).card else 0) =
      if I = U then 1 else 0 := by
  rw [upper_sum hi (fun D => (-1 : ℤ) ^ D.card), sum_powerset_neg_one_pow_card]
  have h : U \ I = ∅ ↔ I = U :=
    ⟨fun t => Subset.antisymm hi (sdiff_eq_empty_iff_subset.mp t),
     fun t => by rw [t, Finset.sdiff_self]⟩
  simp only [h]

/-- The alternating sum inverts summation over subsets. -/
theorem subset_inversion (U : Finset α) (f : Finset α → ℤ) :
    (∑ W ∈ U.powerset, (-1 : ℤ) ^ (U \ W).card * (∑ I ∈ W.powerset, f I)) =
      f U := by
  calc
    _ = ∑ W ∈ U.powerset, ∑ I ∈ U.powerset,
        (if I ⊆ W then (-1 : ℤ) ^ (U \ W).card else 0) * f I := by
      refine sum_congr rfl fun W hw => ?_
      rw [sub_sum (mem_powerset.mp hw) f, Finset.mul_sum]
      exact sum_congr rfl fun I _ => by split <;> simp
    _ = ∑ I ∈ U.powerset, (if I = U then 1 else 0) * f I := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun I hi => ?_
      rw [← Finset.sum_mul, upper_cancel (mem_powerset.mp hi)]
    _ = f U := by simp

/-- Separate the two parts of a subset of a disjoint union. -/
theorem sum_disjoint_union {S N : Finset α} (hd : Disjoint S N) (f : Finset α → ℤ) :
    (∑ A ∈ (S ∪ N).powerset, f A) =
      ∑ W ∈ S.powerset, ∑ I ∈ N.powerset, f (W ∪ I) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => p.1 ∪ p.2) (fun A => (A ∩ S, A ∩ N)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨W,I⟩ h
    obtain ⟨hW,hI⟩ := mem_product.mp h
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hW) (mem_powerset.mp hI))
  · intro A _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨W,I⟩ h
    obtain ⟨hW,hI⟩ := mem_product.mp h
    have w : W ⊆ S := mem_powerset.mp hW
    have i : I ⊆ N := mem_powerset.mp hI
    have dis := disjoint_left.mp hd
    apply Prod.ext <;> ext x <;> simp only [mem_inter, mem_union] <;> grind
  · intro A h
    have ha := mem_powerset.mp h
    ext x
    simp only [mem_union, mem_inter]
    have ha' : x ∈ A → x ∈ S ∨ x ∈ N := fun hx => mem_union.mp (ha hx)
    tauto
  · exact fun _ _ => rfl

/-- Reindex a disjoint pair by its union and the first of its two parts. -/
theorem sum_pairs (S : Finset α) (f : Finset α → Finset α → ℤ) :
    (∑ W ∈ S.powerset, ∑ C ∈ (S \ W).powerset, f W C) =
      ∑ U ∈ S.powerset, ∑ W ∈ U.powerset, f W (U \ W) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨p.1 ∪ p.2, p.1⟩)
    (fun p => ⟨p.2, p.1 \ p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨W,C⟩ h
    obtain ⟨hw,hc⟩ := mem_sigma.mp h
    have cw : C ⊆ S \ W := mem_powerset.mp hc
    exact mem_sigma.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp hw)
      (cw.trans sdiff_subset)), mem_powerset.mpr subset_union_left⟩
  · rintro ⟨U,W⟩ h
    obtain ⟨hu,hw⟩ := mem_sigma.mp h
    exact mem_sigma.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hw).trans (mem_powerset.mp hu)),
      mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hu) (Subset.refl _))⟩
  · rintro ⟨W,C⟩ h
    have hc : C ⊆ S \ W := mem_powerset.mp (mem_sigma.mp h).2
    have h' : (W ∪ C) \ W = C := by
      ext x
      simp only [mem_sdiff, mem_union]
      exact ⟨fun t => t.1.resolve_left t.2, fun t => ⟨Or.inr t, (mem_sdiff.mp (hc t)).2⟩⟩
    exact congrArg (fun D => Sigma.mk W D) h'
  · rintro ⟨U,W⟩ h
    have hw : W ⊆ U := mem_powerset.mp (mem_sigma.mp h).2
    exact congrArg (fun D => Sigma.mk D W) (union_sdiff_of_subset hw)
  · rintro ⟨W,C⟩ h
    have hc : C ⊆ S \ W := mem_powerset.mp (mem_sigma.mp h).2
    have h' : (W ∪ C) \ W = C := by
      ext x
      simp only [mem_sdiff, mem_union]
      exact ⟨fun t => t.1.resolve_left t.2, fun t => ⟨Or.inr t, (mem_sdiff.mp (hc t)).2⟩⟩
    exact congrArg (f W) h'.symm

#print axioms subset_inversion
#print axioms sum_pairs
#print axioms sum_disjoint_union
end Knapp

namespace Knapp
variable {α : Type*} [DecidableEq α]

theorem sign_cancel (n : ℕ) : (-1 : ℤ) ^ n * (-1) ^ n = 1 := by
  rw [← mul_pow]
  simp

theorem sign_sub {a b : ℕ} (h : b ≤ a) :
    (-1 : ℤ) ^ (a-b) = (-1) ^ a * (-1) ^ b := by
  calc
    _ = (-1 : ℤ) ^ (a-b) * ((-1)^b * (-1)^b) := by rw [sign_cancel, mul_one]
    _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h]

theorem avoid_cancel (L Q : Finset α) :
    (∑ J ∈ L.powerset, if Disjoint J Q then (-1 : ℤ) ^ J.card else 0) =
      if L ⊆ Q then 1 else 0 := by
  rw [← Finset.sum_filter]
  have h : L.powerset.filter (fun J => Disjoint J Q) = (L \ Q).powerset := by
    ext J
    rw [mem_filter, mem_powerset, mem_powerset, disjoint_left]
    constructor
    · exact fun t x hx => mem_sdiff.mpr ⟨t.1 hx, t.2 hx⟩
    · exact fun t => ⟨t.trans sdiff_subset, fun _ hx => (mem_sdiff.mp (t hx)).2⟩
  rw [h, sum_powerset_neg_one_pow_card]
  simp only [sdiff_eq_empty_iff_subset]

/-- Cancellation over the elements without feasible singletons.
At full rank the restriction must also avoid Q. -/
theorem unlock_count {N Q : Finset α} (hq : Q ⊆ N) (full : Prop) [Decidable full] :
    (∑ I ∈ N.powerset, ∑ J ∈ (N \ I).powerset,
        if (full → Disjoint I Q) ∧ Disjoint J Q then (-1 : ℤ) ^ J.card else 0) =
      if full then 1 else (2 : ℤ) ^ Q.card := by
  have step (I : Finset α) :
      (∑ J ∈ (N \ I).powerset,
        if (full → Disjoint I Q) ∧ Disjoint J Q then (-1 : ℤ) ^ J.card else 0) =
        if (full → Disjoint I Q) ∧ N \ I ⊆ Q then 1 else 0 := by
    by_cases h : full → Disjoint I Q
    · have he (P : Prop) : ((full → Disjoint I Q) ∧ P) ↔ P :=
        ⟨And.right, fun hp => ⟨h,hp⟩⟩
      simp only [he, avoid_cancel]
    · simp only [h, false_and, ite_false, sum_const_zero]
  simp_rw [step]
  by_cases ht : full
  · rw [ite_eq_left ht]
    have h (I : Finset α) (hi : I ∈ N.powerset) :
        ((full → Disjoint I Q) ∧ N \ I ⊆ Q) ↔ I = N \ Q := by
      rw [show (full → Disjoint I Q) ↔ Disjoint I Q from
        ⟨fun f => f ht, fun h _ => h⟩, disjoint_left]
      have hI := mem_powerset.mp hi
      constructor
      · rintro ⟨hd, hsub⟩
        ext x
        exact ⟨fun hx => mem_sdiff.mpr ⟨hI hx, hd hx⟩, fun hx => by
          by_contra hn
          exact (mem_sdiff.mp hx).2 (hsub (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, hn⟩))⟩
      · rintro rfl
        exact ⟨fun _ hx => (mem_sdiff.mp hx).2, (Finset.sdiff_sdiff_eq_self hq).subset⟩
    calc
      _ = ∑ I ∈ N.powerset, if I = N \ Q then (1 : ℤ) else 0 := by
        refine sum_congr rfl fun I hi => ?_
        simp only [h I hi]
      _ = 1 := by simp [sdiff_subset]
  · rw [ite_eq_right ht]
    have h (I : Finset α) : N \ I ⊆ Q ↔ N \ Q ⊆ I := by
      constructor <;> intro h x hx <;> by_contra hn
      · exact (mem_sdiff.mp hx).2 (h (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, hn⟩))
      · exact (mem_sdiff.mp hx).2 (h (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, hn⟩))
    simp only [ht, false_implies, true_and, h]
    have hsub : N \ Q ⊆ N := sdiff_subset
    rw [upper_sum hsub (fun _ => (1 : ℤ)), Finset.sdiff_sdiff_eq_self hq]
    simp

#print axioms unlock_count
end Knapp
