import DirectionStationary

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CriticalDirection
open Set Filter Topology

def GoodClosed (c : ℝ) : Prop :=
  ∀ a b h : ℝ, 0 < a → a ≤ b → 0 < h → a + h ≤ b + c*h →
    MonotoneOn (fun t => density a b t / density (a+h) (b+c*h) t) (Ioi 0)

def StrongClosed (c : ℝ) : Prop :=
  ∀ a b h : ℝ, 0 < a → a ≤ b → 0 < h → a + h ≤ b + c*h →
    StrictMonoOn (fun t => density a b t / density (a+h) (b+c*h) t) (Ioi 0)

private theorem fp_pos {x : ℝ} (hx : 0 < x) : 0 < Fp x := by
  apply div_pos _ (pow_pos hx 2)
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos x)] at h
  linarith

private theorem f_increasing : StrictMonoOn F (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun _ hx => (F_deriv hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have h : 0 < x := interior_subset hx
  rw [(F_deriv h).deriv]
  exact fp_pos h

private theorem diagonal_strict {x u v : ℝ} (hx : 0 < x) (hxu : x < u)
    (huv : u ≤ v) : phi x x < phi u v := by
  have hu := hx.trans hxu
  have hv := hu.trans_le huv
  have fx := F_pos hx
  have fu := F_pos hu
  have fv := F_pos hv
  have hsum := add_pos fu fv
  have hfxu : F x < F u := f_increasing hx hu hxu
  have hfuv : F u ≤ F v := f_increasing.monotoneOn hu hv huv
  have he : phi x x = x - 1 / F x := by
    unfold phi
    field_simp
    ring
  have hl : u - 2 / (F u + F v) ≤ phi u v := by
    rw [phi, le_div_iff₀ hsum]
    have hh' := mul_nonneg (sub_nonneg.mpr huv) fu.le
    field_simp
    nlinarith only [hh']
  have hi : 2 / (F u + F v) < 1 / F x := by
    apply (div_lt_div_iff₀ hsum fx).mpr
    linarith
  rw [he]
  linarith

private theorem diagonal_ratio {a u v : ℝ} (ha : 0 < a) (hau : a < u)
    (huv : u ≤ v) :
    StrictMonoOn (fun t => density a a t / density u v t) (Ioi 0) := by
  have hu := ha.trans hau
  have hv := hu.trans_le huv
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun _ ht => (ratio_deriv ha ha hu hv ht).continuousAt.continuousWithinAt
  intro t ht
  have ht' : 0 < t := interior_subset ht
  rw [(ratio_deriv ha ha hu hv ht').deriv]
  exact mul_pos (div_pos (div_pos (density_pos ha ha ht') (density_pos hu hv ht')) ht')
    (sub_pos.mpr (diagonal_strict (mul_pos ha ht')
      (mul_lt_mul_of_pos_right hau ht') (mul_le_mul_of_nonneg_right huv ht'.le)))

private theorem extend_strong {c : ℝ} (hc : Strong c) : StrongClosed c := by
  intro a b h ha hab hh he
  rcases hab.eq_or_lt with rfl | hab'
  · exact diagonal_ratio ha (lt_add_of_pos_right a hh) he
  · exact hc a b h ha hab' hh he

private theorem restrict_good {c : ℝ} (hc : GoodClosed c) : Good c :=
  fun a b h ha hab hh he => hc a b h ha hab.le hh he

private theorem closed_strong_good {c : ℝ} (hc : StrongClosed c) : GoodClosed c :=
  fun a b h ha hab hh he => (hc a b h ha hab hh he).monotoneOn

theorem ordered_classification {c : ℝ} :
    (GoodClosed c ↔ c ∈ Icc (-1) (sInf stationarySlopes)) ∧
    (StrongClosed c ↔ c ∈ Icc (-1) (sInf stationarySlopes)) := by
  have hs : c ∈ Icc (-1) (sInf stationarySlopes) → StrongClosed c :=
    fun hc => extend_strong (classification.2.mpr hc)
  have hg : GoodClosed c → c ∈ Icc (-1) (sInf stationarySlopes) :=
    fun hc => classification.1.mp (restrict_good hc)
  exact ⟨⟨hg, fun hc => closed_strong_good (hs hc)⟩,
    ⟨fun hc => hg (closed_strong_good hc), hs⟩⟩

#print axioms GoodClosed
#print axioms StrongClosed
#print axioms ordered_classification
end CriticalDirection
