import PowersSteps
import PowersTilt

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerLaw

open Set Filter Real
open scoped Topology

variable {V H : ℝ → ℝ}

private theorem smaller (hv : StrictMono V) (cv : Continuous V) (mh : Monotone H)
    {a b c : ℝ} (bc : b < c) (bad : chord V H b c < chord V H a b) :
    ∃ t : ℝ, b < t ∧ t < c ∧ chord V H b t < chord V H a b := by
  have lim : ContinuousWithinAt (fun t => chord V H a b * (V t - V b)) (Iio c) c :=
    continuousWithinAt_const.mul (cv.continuousWithinAt.sub continuousWithinAt_const)
  have q := (div_lt_iff₀ (sub_pos.mpr (hv bc))).mp bad
  obtain ⟨t, ht, tc, bt⟩ := ((lim.eventually (eventually_gt_nhds q)).and
    ((show ∀ᶠ t in 𝓝[<] c, t < c from self_mem_nhdsWithin).and
      ((eventually_gt_nhds bc).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨t, bt, tc, (div_lt_iff₀ (sub_pos.mpr (hv bt))).mpr
    ((sub_le_sub (mh tc.le) (le_refl (H b))).trans_lt ht)⟩

private theorem larger (hv : StrictMono V) (cv : Continuous V)
    (ch : ∀ x, ContinuousWithinAt H (Ici x) x)
    {a b c : ℝ} (ab : a < b) (bad : chord V H a b < chord V H b c) :
    ∃ t : ℝ, a < t ∧ t < b ∧ chord V H t b < chord V H b c := by
  have lim : ContinuousWithinAt (fun t => chord V H t b) (Ioi a) a :=
    (continuousWithinAt_const.sub ((ch a).mono Ioi_subset_Ici_self)).div
      (continuousWithinAt_const.sub cv.continuousWithinAt) (sub_pos.mpr (hv ab)).ne'
  obtain ⟨t, ht, at', tb⟩ := ((lim.eventually (eventually_lt_nhds bad)).and
    ((show ∀ᶠ t in 𝓝[>] a, a < t from self_mem_nhdsWithin).and
      ((eventually_lt_nhds ab).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨t, at', tb, ht⟩

/-- A strict decrease of successive secants cannot precede a strict increase. -/
def OneTurn (V H : ℝ → ℝ) : Prop :=
  ∀ ⦃a b c d e f⦄, a < b → b < c → c ≤ d → d < e → e < f →
    chord V H b c < chord V H a b → chord V H e f ≤ chord V H d e

theorem modal_turn (hm : Modal V H) : OneTurn V H := by
  intro a b c d e f ab bc cd de ef bad
  rcases hm with up|down|⟨m, up, down⟩
  · exact (bad.not_ge (up a b c ab bc)).elim
  · exact down d e f de ef
  rcases le_total c m with l|r
  · exact (bad.not_ge (up a b c ab bc l)).elim
  exact down d e f de ef (r.trans cd)

theorem mode_of_turn (hv : StrictMono V) (cv : Continuous V) (mh : Monotone H)
    (ch : ∀ x, ContinuousWithinAt H (Ici x) x)
    (hs : OneTurn V H) : Modal V H := by
  unfold Modal
  by_cases up : ∀ a b c, a < b → b < c → chord V H a b ≤ chord V H b c
  · exact Or.inl up
  by_cases down : ∀ a b c, a < b → b < c → chord V H b c ≤ chord V H a b
  · exact Or.inr (Or.inl down)
  push Not at up down
  obtain ⟨a, b, c, ab, bc, bad⟩ := up
  obtain ⟨d, e, f, de, ef, good⟩ := down
  let D : Set ℝ := {z | ∃ x y, x < y ∧ y < z ∧ chord V H y z < chord V H x y}
  have ne : D.Nonempty := ⟨c, a, b, ab, bc, bad⟩
  have lo : BddBelow D := by
    refine ⟨d, ?_⟩
    rintro z ⟨x, y, xy, yz, hyz⟩
    by_contra! zd
    exact good.not_ge (hs xy yz zd.le de ef hyz)
  refine Or.inr (Or.inr ⟨sInf D, ?_, ?_⟩)
  · intro x y z xy yz zm
    by_contra! w
    obtain ⟨t, yt, tz, ht⟩ := smaller hv cv mh yz w
    exact (tz.trans_le zm).not_ge (csInf_le lo (show t ∈ D from ⟨x,y,xy,yt,ht⟩))
  · intro x y z xy yz mx
    by_contra! w
    obtain ⟨t, xt, ty, ht⟩ := larger hv cv ch xy w
    obtain ⟨v, ⟨s, u, su, uv, cut⟩, vt⟩ := exists_lt_of_csInf_lt ne (mx.trans_lt xt)
    exact ht.not_ge (hs su uv vt.le ty yz cut)

theorem mode_of_windows (hv : StrictMono V) (cv : Continuous V) (mh : Monotone H)
    (ch : ∀ x, ContinuousWithinAt H (Ici x) x)
    (hs : ∀ h : ℝ, 0 < h → NoDip (fun t => chord V H t (t+h))) : Modal V H :=
  mode_of_turn hv cv mh ch (fun _ _ _ _ _ _ => no_turns hv cv ch hs)

theorem windows_powers {E : Set ℝ} (mh : Monotone H)
    (ch : ∀ x, ContinuousWithinAt H (Ici x) x) (lp : LogWindows H) : Powers H E := by
  intro r _ hr
  exact mode_of_windows (strict_axis hr) (continuous_axis r) mh ch
    (fun _ h => windows_sliding mh lp hr h)

theorem test_equivalence {E : Set ℝ} (he : Tests E) (mh : Monotone H)
    (ch : ∀ x, ContinuousWithinAt H (Ici x) x) :
    Powers H E ↔ LogWindows H :=
  ⟨powers_windows mh he, windows_powers mh ch⟩


end PowerLaw

#print axioms PowerLaw.OneTurn
#print axioms PowerLaw.modal_turn
#print axioms PowerLaw.mode_of_turn
#print axioms PowerLaw.mode_of_windows
#print axioms PowerLaw.windows_powers
#print axioms PowerLaw.test_equivalence
