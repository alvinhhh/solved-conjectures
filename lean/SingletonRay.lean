import SingletonToggle
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SingletonRatio
open Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {a : ι} {x : ι → ℝ}
    {g h : Finset ι → ℝ}

theorem marker (ha : x a = -1) : rank x {a} = 1 := by
  have hm : a ∈ flipSet x ∅ := by simp [flipSet, ha]
  have ht : wt (weights x) {a} ≤ threshold x :=
    sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr hm)
      (fun _ _ _ => abs_nonneg _)
  rw [rank, capped, min_eq_right ht]
  simp [wt, weights, ha]

theorem singletons (ha : x a = -1) (hp : Pins x a) (hg : Poly g) (hh : Poly h)
    (he : ∀ S, rank x S = g S + h S) (i : ι) :
    h {i} = h {a} * weights x i := by
  have hi := hp _ (summand_zero hg hh he) i
  have h0 : x a < 0 := by rw [ha]; norm_num
  rcases lt_or_ge (x i) 0 with hx | hx
  · simp only [signed, ite_eq_left hx, ite_eq_left h0, neg_neg] at hi
    rw [weights, abs_of_neg hx]; linarith only [hi]
  · simp only [signed, ite_eq_right (not_lt.mpr hx), ite_eq_left h0, neg_neg] at hi
    rwa [weights, abs_of_nonneg hx]

theorem singleton_rank (ha : x a = -1) (hp : Pins x a) (i : ι) :
    rank x {i} = |x i| := by
  have hz : Poly (fun _ : Finset ι => (0:ℝ)) := ⟨rfl, fun _ _ _ => le_rfl, fun _ _ => le_rfl⟩
  have he := singletons ha hp hz (rank_poly x) (by intro S; simp) i
  rwa [marker ha, one_mul] at he

theorem proportional (ha : x a = -1) (hp : Pins x a) (hg : Poly g) (hh : Poly h)
    (he : ∀ S, rank x S = g S + h S) (S : Finset ι) : h S = h {a} * rank x S := by
  have low (T : Finset ι) (ht : wt (weights x) T ≤ threshold x) :
      h T = h {a} * wt (weights x) T := by
    rw [additive hg hh he ht, wt, Finset.mul_sum]
    exact sum_congr rfl fun i _ => singletons ha hp hg hh he i
  have high (T : Finset ι) (ht : threshold x ≤ wt (weights x) T) : h T = h univ :=
    saturated (fun _ => abs_nonneg _) hg hh he ht
  rcases le_total (wt (weights x) S) (threshold x) with hs | hs
  · rw [rank, capped, min_eq_right hs]
    exact low S hs
  · rw [rank, capped, min_eq_left hs, high S hs, ← high (flipSet x ∅) le_rfl]
    exact low _ le_rfl

theorem extreme_rank (ha : x a = -1) (hp : Pins x a) : Extreme (rank x) := by
  refine ⟨⟨{a}, by rw [marker ha]; exact one_pos⟩, ?_⟩
  intro g h hg hh he
  have h0 : 0 ≤ h {a} := hh.zero ▸ hh.mono (empty_subset {a})
  have g0 : 0 ≤ g {a} := hg.zero ▸ hg.mono (empty_subset {a})
  exact ⟨h {a}, h0, by linarith only [g0, he {a}, marker ha], proportional ha hp hg hh he⟩

theorem reduced_rank (ha : x a = -1) (hp : Pins x a) : Reduced (rank x) a := by
  intro g h hg hh he hind S
  have h0 : h {a} = 0 := (hind ∅ (notMem_empty _)).trans hh.zero
  rw [proportional ha hp hg hh he S, h0, zero_mul]

#print axioms marker
#print axioms singletons
#print axioms singleton_rank
#print axioms proportional
#print axioms extreme_rank
#print axioms reduced_rank
end SingletonRatio
