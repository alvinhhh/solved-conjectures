import SSIBridge
import SSIGrowth
import SSIBalanced
import SSISize

namespace SSI
open Finset

variable {α : Type} [DecidableEq α] [Fintype α]

/-- The one-norm of the discrepancy, with either threshold convention. -/
noncomputable def distance (s : Bool) (w : α → ℝ) (q : ℝ) : ℝ :=
  ∑ i, |phi (V s w q) i - w i|

/-- Choose the threshold convention on the shorter side of the quota interval. -/
theorem reduce_quota (s : Bool) (w : α → ℝ) (h1 : W w univ = 1) (q : ℝ) :
    ∃ b : Bool, distance s w q = distance b w (min q (1-q)) := by
  rcases le_total q (1-q) with h | h
  · exact ⟨s, by rw [min_eq_left h]⟩
  rw [min_eq_right h]
  cases s
  · refine ⟨true, sum_congr rfl fun i _ => ?_⟩
    rw [dual w h1 q i]
  · refine ⟨false, sum_congr rfl fun i _ => ?_⟩
    rw [dual w h1 (1-q) i, sub_sub_cancel]

/-- A single finite electorate witnesses the lower estimate for both
threshold conventions, including an attained weight cap through one quarter. -/
theorem lower_both (q δ : ℝ) (hq : 0 < q) (hq1 : q < 1) (hδ : 0 < δ) :
    ∃ (m : ℕ) (w : Voters m → ℝ),
      (∀ i, 0 < w i) ∧ W w univ = 1 ∧
      (∀ i, w i ≤ min δ (1/4)) ∧ (∃ i, w i = min δ (1/4)) ∧
      ∀ s : Bool, rate q δ ≤ 512 * distance s w q := by
  have hm0 : 0 < min q (1-q) := lt_min hq (sub_pos.mpr hq1)
  have hm1 : min q (1-q) ≤ 1/2 := by
    rcases le_total q (1-q) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith
  obtain ⟨k, m, c, w, hk, hm, hs, hc, hcap, he, hw, h1, hmax, hhit, hh, hl⟩ :=
    electorate (min q (1-q)) δ hm0 hm1 hδ
  refine ⟨m, w, hw, h1, hmax, hhit, ?_⟩
  intro s
  obtain ⟨b, hb⟩ := reduce_quota s w h1 q
  obtain ⟨p, hp, hp2, hd⟩ := matched_error m k hk hm b _ c hc he w hh hl
  rw [hb]
  exact growth q δ p c _ k m hq hq1 hδ hk hm hs hc hcap hp hp2 hd

theorem lower (q δ : ℝ) (hq : 0 < q) (hq1 : q < 1) (hδ : 0 < δ) :
    ∃ (m : ℕ) (w : Voters m → ℝ),
      (∀ i, 0 < w i) ∧ W w univ = 1 ∧
      (∀ i, w i ≤ min δ (1/4)) ∧ (∃ i, w i = min δ (1/4)) ∧
      rate q δ ≤ 512 * err w q := by
  obtain ⟨m, w, hw, h1, hu, ha, h⟩ := lower_both q δ hq hq1 hδ
  exact ⟨m, w, hw, h1, hu, ha, h false⟩

end SSI

#print axioms SSI.reduce_quota
#print axioms SSI.lower_both
#print axioms SSI.lower
