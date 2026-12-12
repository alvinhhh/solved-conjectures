import ElephantPole
import ElephantTail

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
namespace Elephant.Inversion

variable {c r d l : ℝ} {h : ℝ → ℝ}

theorem removed_small (hh : Weighted (3/2) h) (hl : l < 5/4) (hd : |d| < 1/16)
    (hclose : |l-r| ≤ 2*|d|) :
    wnorm (3/2) (removed r l h) ≤ 2 * wnorm (3/2) h := by
  have hbl : l < 3/2 := by linarith
  refine (hh.removed_norm hbl r).trans
    (mul_le_mul_of_nonneg_right ?_ (wnorm_nonneg _ _))
  have ht : |l-r| / (3/2-l) ≤ 1 := (div_le_one (sub_pos.mpr hbl)).mpr (by linarith)
  linarith

/-- Extract the ratio of linear factors and expand the remaining reciprocal as a geometric series. -/
theorem invert_at_root (hc : 3/4 ≤ c) (hr : |r-1| ≤ 1/8) (hd : |d| < 1/16)
    (hh : Weighted (3/2) h) (hs : wnorm (3/2) h < 1/16)
    (hl : l ∈ Ioo (3/4 : ℝ) (5/4)) (hroot : (r-l)*(c+lap h (-l))+d = 0)
    (hclose : |l-r| ≤ 2*|d|) :
    let η := inverseTail c (removed r l h)
    Weighted (3/2) η ∧ wnorm (3/2) η ≤ 4 * wnorm (3/2) h ∧
      ∀ s : ℝ, 0 ≤ s → 0 < denom c r d h s ∧
        1 / denom c r d h s = (s+r)/(s+l) * (1/c) * (1 + lap η s) := by
  have hbl : l < 3/2 := by linarith [hl.2]
  have hk := hh.removed_weighted hbl r
  have hkn := removed_small hh hl.2 hd hclose
  have hsmall : wnorm (3/2) (removed r l h) < c := by linarith
  obtain ⟨hw, hn, ht⟩ := reciprocal hk hsmall
  refine ⟨hw, hn.trans ?_, ?_⟩
  · apply (div_le_iff₀ (sub_pos.mpr hsmall)).mpr
    have hh0 := wnorm_nonneg (3/2) h
    have hdif : 1/2 ≤ c - wnorm (3/2) (removed r l h) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hdif hh0]
  intro s hs0
  have hsb : -s ≤ 3/2 := by linarith
  have hsl : 0 < s+l := by linarith [hl.1]
  have hsr : 0 < s+r := by linarith [(abs_le.mp hr).1]
  obtain ⟨hpos, hrec⟩ := ht s hsb
  rw [hh.factor hbl hsb hsl hsr hroot]
  refine ⟨mul_pos (div_pos hsl hsr) hpos, ?_⟩
  rw [mul_assoc, ← hrec, one_div, one_div, mul_inv, inv_div]

theorem invert (hc : 3/4 ≤ c) (hr : |r-1| ≤ 1/8) (hd : |d| < 1/16)
    (hh : Weighted (3/2) h) (hs : wnorm (3/2) h < 1/16) :
    ∃ l : ℝ, ∃ η : ℝ → ℝ, 3/4 < l ∧ l < 5/4 ∧ |l-r| ≤ 2*|d| ∧
      Weighted (3/2) η ∧ wnorm (3/2) η ≤ 4 * wnorm (3/2) h ∧
      ∀ s : ℝ, 0 ≤ s → 0 < denom c r d h s ∧
        1 / denom c r d h s = (s+r)/(s+l) * (1/c) * (1 + lap η s) := by
  obtain ⟨l, hl, he, hclose⟩ := choose_root hc hr hd hh hs
  exact ⟨l, inverseTail c (removed r l h), hl.1, hl.2, hclose,
    invert_at_root hc hr hd hh hs hl he hclose⟩

end Elephant.Inversion
