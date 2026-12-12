import IVDual
import IVMomentPair
import IVPhi
import IVPair
import IVDistance

namespace Inverse
open Finset SSI

variable {α : Type} [DecidableEq α]

private theorem insert_mono {v : Game α} (hm : Monotone v) (i : α) :
    Monotone (fun S => v (insert i S)) :=
  fun _ _ h => hm (insert_subset_insert i h)

/-- Conditioning on any finite set of voters produces an increasing event curve. -/
theorem curve_event {v : Game α} (hm : Monotone v) (hb : Binary v) (U : Finset α) :
    Event (curve U v) := by
  induction U using Finset.induction_on generalizing v with
  | empty =>
    have he : curve ∅ v = fun _ => v ∅ := by funext t; simp [curve, mass]
    rw [he]
    rcases hb ∅ with h | h
    · rw [h]
      exact Event.zero
    · rw [h]
      exact Event.one
  | @insert i U hi ih =>
    rw [show curve (insert i U) v = _ from funext (curve_insert hi v)]
    refine Event.split (ih hm hb) (ih (insert_mono hm i) (fun S => hb (insert i S))) ?_
    intro t ht
    refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hm (subset_insert i S)) ?_
    exact mass_nonneg (fun _ => t) (fun _ => ht) U S

private theorem moment_limits {q : ℝ → ℝ} (h : Event q) :
    0 ≤ first q ∧ first q ≤ 1/2 ∧ 0 ≤ second q ∧ second q ≤ 1/2 :=
  moments_range h.differentiable.continuous (fun _ ht => h.range01 ht)

private theorem moment_gap {q : ℝ → ℝ} (h : Event q) : 0 ≤ first q - second q := by
  obtain ⟨_, hx, hy, _⟩ := moment_limits h
  exact le_trans (le_min (by linarith only [hy])
    (le_min (by norm_num) (by linarith only [hx]))) h.moments

private theorem active_bound {q : ℝ → ℝ} (h : Event q)
    (hx : first q < 5/12) (hr : first q - second q < 1/6) :
    2 * second q ≤ first q - second q := by
  rcases min_le_iff.mp h.moments with he | he
  · exact he
  rcases min_le_iff.mp he with he | he
  · linarith only [he, hr]
  · linarith only [he, hr, hx]

/-- Small distance would force the lower branch of the moment inequality
for both conditional events. The resulting gaps cannot have sum below 1/6. -/
private theorem distance_from_moments {q r : ℝ → ℝ} (hq : Event q) (hr : Event r)
    {e s₁ s₂ d : ℝ} (he : 0 ≤ e)
    (h₁ : s₁ = 1 - first q - first r - e) (h₂ : s₂ = second q + second r - e)
    (hd : 3/4 - s₁ ≤ d/2 ∧ 1/4 - s₂ ≤ d/2 ∧ 1 - s₁ - s₂ ≤ d/2) :
    1/3 ≤ d := by
  by_contra! h
  have hx : first q + first r < 5/12 := by linarith only [h, hd.1, he, h₁]
  have hy : 1/12 < second q + second r := by linarith only [h, hd.2.1, he, h₂]
  have hg : (first q - second q) + (first r - second r) < 1/6 := by
    linarith only [h, hd.2.2, he, h₁, h₂]
  have hq' := active_bound hq (by linarith only [hx, (moment_limits hr).1])
    (by linarith only [hg, moment_gap hr])
  have hr' := active_bound hr (by linarith only [hx, (moment_limits hq).1])
    (by linarith only [hg, moment_gap hq])
  linarith only [hq', hr', hg, hy]

/-- The Shapley vector of any simple game is at least 1/3 away in ℓ¹ from
the vector assigning 3/4 to a and 1/4 to b. -/
theorem shapley_bound [Fintype α] {a b : α} (hab : a ≠ b) {v : Game α} (hv : Simple v) :
    1/3 ≤ distance a b (phi v) := by
  let U := (univ.erase a).erase b
  let A := curve U v
  let B := curve U (fun S => v (insert a S))
  let C := curve U (fun S => v (insert b S))
  let F := curve U (fun S => v (insert a (insert b S)))
  have ha : Event A := curve_event hv.1 hv.2.1 U
  have hb : Event B := curve_event (insert_mono hv.1 a) (fun S => hv.2.1 (insert a S)) U
  have hc : Event C := curve_event (insert_mono hv.1 b) (fun S => hv.2.1 (insert b S)) U
  have hf : Event F := curve_event (insert_mono (insert_mono hv.1 a) b)
    (fun S => hv.2.1 (insert a (insert b S))) U
  have h₁ : phi v a = ∫ t in (0:ℝ)..1, ((1-t)*(B t - A t) + t*(F t - C t)) := by
    rw [phi_integral]
    exact intervalIntegral.integral_congr fun t _ => (pair_curve hab v t).1
  have h₂ : phi v b = ∫ t in (0:ℝ)..1, ((1-t)*(C t - A t) + t*(F t - B t)) := by
    rw [phi_integral]
    exact intervalIntegral.integral_congr fun t _ => (pair_curve hab v t).2
  obtain ⟨h₃, h₄⟩ := paired_moments ha.differentiable.continuous hb.differentiable.continuous
    hc.differentiable.continuous hf.differentiable.continuous h₁ h₂
  rw [← hb.dual_moments.1] at h₃
  rw [← hb.dual_moments.2] at h₄
  exact distance_from_moments hc hb.dual
    (add_nonneg (moment_limits ha).2.2.1 (sub_nonneg.mpr (moment_limits hf).2.1))
    h₃ h₄ (discrepancies hab (phi_sum hv))

end Inverse

#print axioms Inverse.curve_event
#print axioms Inverse.shapley_bound
