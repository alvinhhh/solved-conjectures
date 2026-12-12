import DirectionAnswer
import DirectionCompact
import Mathlib.Analysis.Calculus.LocalExtr.Basic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CriticalDirection
open Set Filter Topology

/-- A stationary zero of the explicit numerator in the coordinates x and s=y−x. -/
def Contact (c x s : ℝ) : Prop :=
  L c x (x+s) = 0 ∧
    HasDerivAt (fun u => L c u (u+s)) 0 x ∧
    HasDerivAt (fun v => L c x (x+v)) 0 s

def stationarySlopes : Set ℝ :=
  {c | 0 < c ∧ ∃ x s : ℝ, (x,s) ∈ zone ∧ Contact c x s}

private theorem smooth {a b : ℝ → ℝ} {r : ℝ} (c : ℝ)
    (da : DifferentiableAt ℝ a r) (db : DifferentiableAt ℝ b r)
    (ha : 0 < a r) (hb : 0 < b r) :
    DifferentiableAt ℝ (fun t => L c (a t) (b t)) r := by
  have ha' := ha.ne'
  have hb' := hb.ne'
  unfold L first F Fp
  fun_prop (disch := positivity)

private theorem contact_of_zero {x s : ℝ} (hx : 0 < x) (hs : 0 < s)
    (he : L endpoint x (x+s) = 0) : Contact endpoint x s := by
  have hf := (feasible_iff (c := endpoint)).mpr
    ⟨(show (-1:ℝ) ≤ 1 by norm_num).trans endpoint_gt_one.le, le_rfl⟩
  have hu : IsLocalMin (fun u => L endpoint u (u+s)) x := by
    filter_upwards [eventually_gt_nhds hx] with u hu
    exact he.le.trans (hf _ _ hu (lt_add_of_pos_right u hs))
  have hv : IsLocalMin (fun v => L endpoint x (x+v)) s := by
    filter_upwards [eventually_gt_nhds hs] with v hv
    exact he.le.trans (hf _ _ hx (lt_add_of_pos_right x hv))
  have du : DifferentiableAt ℝ (fun u => L endpoint u (u+s)) x :=
    smooth (a := fun u => u) (b := fun u => u+s) endpoint
      (by fun_prop) (by fun_prop) hx (add_pos hx hs)
  have dv : DifferentiableAt ℝ (fun v => L endpoint x (x+v)) s :=
    smooth (a := fun _ => x) (b := fun v => x+v) endpoint
      (by fun_prop) (by fun_prop) hx (add_pos hx hs)
  exact ⟨he, du.hasDerivAt.congr_deriv hu.deriv_eq_zero,
    dv.hasDerivAt.congr_deriv hv.deriv_eq_zero⟩

theorem stationary_endpoint : IsLeast stationarySlopes endpoint := by
  constructor
  · obtain ⟨p, hp, he⟩ := endpoint_touch
    exact ⟨one_pos.trans endpoint_gt_one, p.1, p.2, hp,
      contact_of_zero (lt_of_lt_of_le (by norm_num) hp.1.1) (one_pos.trans_le hp.2.1) he⟩
  · rintro c ⟨hc, x, s, hp, he, _, _⟩
    have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/100) hp.1.1
    have hs : 0 < s := one_pos.trans_le hp.2.1
    have hxy := lt_add_of_pos_right x hs
    have h := ((feasible_iff (c := endpoint)).mpr
      ⟨(show (-1:ℝ) ≤ 1 by norm_num).trans endpoint_gt_one.le, le_rfl⟩) _ _ hx hxy
    unfold L at he h
    have hn : first (x+s) x < 0 := by
      by_contra! hb
      linarith only [he, first_pos hx hxy.le, mul_nonneg hc.le hb]
    by_contra! hlt
    linarith only [he, h, mul_lt_mul_of_neg_right hlt hn]

/-- The first positive stationary slope on a compact rectangle gives the exact
    closed interval for both weak and strict likelihood-ratio comparison. -/
theorem classification {c : ℝ} :
    (Good c ↔ c ∈ Icc (-1) (sInf stationarySlopes)) ∧
    (Strong c ↔ c ∈ Icc (-1) (sInf stationarySlopes)) := by
  rw [stationary_endpoint.csInf_eq]
  exact ⟨good_iff, strong_iff⟩

#print axioms Contact
#print axioms stationarySlopes
#print axioms stationary_endpoint
#print axioms classification
end CriticalDirection
