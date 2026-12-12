import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.UniformSpace.Real
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LeftRightNhds

/-! Eventual pointwise bounds on a common interval for left-continuous functions. -/

namespace Fos
open Set Filter
open scoped Topology

/-- A dense set in a neighborhood of x meets every sufficiently short interval to its left. -/
private theorem left_bound {g : ℝ → ℝ} {x ε : ℝ} {S : Set ℝ}
    (hc : ContinuousWithinAt g (Iio x) x) (hx : x ∈ interior (closure S))
    (hs : ∀ y ∈ S, |g y| ≤ ε) : |g x| ≤ ε := by
  by_contra! hbad
  have h : {y | ε < |g y|} ∈ 𝓝[<] x := hc.abs (Ioi_mem_nhds hbad)
  have hi : interior (closure S) ∈ 𝓝[<] x :=
    mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hx)
  obtain ⟨l, hl, hsub⟩ := (nhdsLT_basis x).mem_iff.mp (inter_mem h hi)
  obtain ⟨y, hy⟩ := exists_between hl
  have hy' : y ∈ closure S := interior_subset (hsub hy).2
  obtain ⟨z, hz, hS⟩ := mem_closure_iff.mp hy' (Ioo l x) isOpen_Ioo hy
  exact (not_lt_of_ge (hs z hS)) (hsub hz).1

/-- A countable cover of an open interval is somewhere dense in that interval. -/
private theorem cover_interval {a b : ℝ} (hab : a < b) (S : ℕ → Set ℝ)
    (hcover : ∀ x ∈ Ioo a b, ∃ N, x ∈ S N) :
    ∃ N : ℕ, (Ioo a b ∩ interior (closure (S N))).Nonempty := by
  let F (N : ℕ) := Icc a b ∩ closure (S N)
  have hclosed (N : ℕ) : IsClosed (F N) := isClosed_Icc.inter isClosed_closure
  have hsub : Ioo a b ⊆ ⋃ N, F N := by
    intro x hx
    obtain ⟨N, hN⟩ := hcover x hx
    exact mem_iUnion.mpr ⟨N, Ioo_subset_Icc_self hx, subset_closure hN⟩
  by_contra hn
  have hnd (N : ℕ) : IsNowhereDense (F N) := by
    unfold IsNowhereDense
    rw [(hclosed N).closure_eq]
    unfold F
    rw [interior_inter, interior_Icc]
    exact Set.not_nonempty_iff_eq_empty.mp fun h => hn ⟨N, h⟩
  have hempty := interior_iUnion_eq_empty_of_isClosed_nat hclosed hnd
  obtain ⟨x, hx⟩ := exists_between hab
  have hmem : x ∈ interior (⋃ N, F N) := interior_maximal hsub isOpen_Ioo hx
  rw [hempty] at hmem
  exact hmem

theorem fixed_interval (f : ℕ → ℝ → ℝ) {a b ε : ℝ} (hab : a < b) (he : 0 < ε)
    (hc : ∀ n : ℕ, ∀ x ∈ Set.Ioo a b, ContinuousWithinAt (f n) (Set.Iio x) x)
    (hlim : ∀ x ∈ Set.Ioo a b, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds 0)) :
    ∃ u v : ℝ, a < u ∧ u < v ∧ v < b ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Set.Icc u v, |f n x| ≤ ε := by
  let S (N : ℕ) := {x : ℝ | ∀ n ≥ N, |f n x| ≤ ε}
  have hcover (x : ℝ) (hx : x ∈ Ioo a b) : ∃ N, x ∈ S N := by
    have h : ∀ᶠ n : ℕ in atTop, |f n x| < ε :=
      (hlim x hx).abs.eventually (gt_mem_nhds (by simpa only [abs_zero] using he))
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    exact ⟨N, fun n hn => (hN n hn).le⟩
  obtain ⟨N, hN⟩ := cover_interval hab S hcover
  obtain ⟨l, r, hlr, hsub⟩ := (isOpen_Ioo.inter isOpen_interior).exists_Ioo_subset hN
  obtain ⟨u, hlu, hur⟩ := exists_between hlr
  obtain ⟨v, huv, hvr⟩ := exists_between hur
  refine ⟨u, v, (hsub ⟨hlu, hur⟩).1.1, huv, (hsub ⟨hlu.trans huv, hvr⟩).1.2,
    N, fun n hn x hx => ?_⟩
  obtain ⟨hxab, hxd⟩ := hsub (show x ∈ Ioo l r from
    ⟨hlu.trans_le hx.1, hx.2.trans_lt hvr⟩)
  exact left_bound (hc n x hxab) hxd (fun _ hy => hy n hn)

end Fos

#print axioms Fos.fixed_interval
