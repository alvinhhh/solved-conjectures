import PowersCore
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Monotone

set_option autoImplicit false
set_option warningAsError true

namespace PowerLaw

open Real Filter Set
open scoped Topology

private theorem local_chords {H : ℝ → ℝ} (ht : Modal (axis 1) H) (x : ℝ) :
    ∃ d : ℝ, 0 < d ∧
      (MonotoneOn (fun h => chord (axis 1) H x (x+h)) (Ioo 0 d) ∨
       AntitoneOn (fun h => chord (axis 1) H x (x+h)) (Ioo 0 d)) := by
  have hv := strict_axis (one_ne_zero : (1 : ℝ) ≠ 0)
  have inc (d : ℝ) (hc : ∀ b c, x < b → b < c → c < x+d →
      chord (axis 1) H x b ≤ chord (axis 1) H b c) :
      MonotoneOn (fun h => chord (axis 1) H x (x+h)) (Ioo 0 d) := by
    intro h hh k hk hle
    rcases hle.lt_or_eq with hlt | rfl
    · have ab := lt_add_of_pos_right x hh.1
      have bc := add_lt_add_right hlt x
      exact (split_chord hv ab bc).1.mpr (hc _ _ ab bc (add_lt_add_right hk.2 x))
    · exact le_rfl
  have dec (hc : ∀ b c, x < b → b < c → chord (axis 1) H b c ≤ chord (axis 1) H x b) :
      AntitoneOn (fun h => chord (axis 1) H x (x+h)) (Ioo 0 1) := by
    intro h hh k _ hle
    rcases hle.lt_or_eq with hlt | rfl
    · have ab := lt_add_of_pos_right x hh.1
      have bc := add_lt_add_right hlt x
      exact (split_chord hv ab bc).2.2.1.mpr (hc _ _ ab bc)
    · exact le_rfl
  rcases ht with h | h | ⟨m, hl, hr⟩
  · exact ⟨1, zero_lt_one, Or.inl (inc 1 fun b c ab bc _ => h x b c ab bc)⟩
  · exact ⟨1, zero_lt_one, Or.inr (dec (h x))⟩
  · rcases lt_or_ge x m with hx | hx
    · refine ⟨m-x, sub_pos.mpr hx, Or.inl (inc _ ?_)⟩
      intro b c ab bc hcm
      exact hl x b c ab bc (by simpa only [add_sub_cancel] using hcm.le)
    · exact ⟨1, zero_lt_one, Or.inr (dec fun b c ab bc => hr x b c ab bc hx)⟩

private theorem chord_upper {H : ℝ → ℝ} (hm : Monotone H) {C : ℝ}
    (hb : ∀ x h : ℝ, 0 < h → window H h x ≤ C*h) (x h : ℝ) (hh : 0 < h) :
    chord (axis 1) H x (x+h) ≤ C / axis 1 x := by
  have hx : 0 < axis 1 x := by simp [axis, exp_pos]
  have hn : 0 ≤ window H h x := sub_nonneg.mpr (hm (le_add_of_nonneg_right hh.le))
  have hd : axis 1 x * h ≤ axis 1 (x+h) - axis 1 x := by
    rw [scale, one_mul, le_sub_iff_add_le, mul_comm (axis 1 x), ← add_one_mul]
    exact mul_le_mul_of_nonneg_right (add_one_le_exp h) hx.le
  exact (div_le_div₀ (hn.trans (hb x h hh)) (hb x h hh) (mul_pos hx hh) hd).trans_eq
    (mul_div_mul_right _ _ hh.ne')

theorem right_limits {H : ℝ → ℝ} (hm : Monotone H)
    (hb : ∃ C : ℝ, ∀ x h : ℝ, 0 < h → window H h x ≤ C*h) (ht : Modal (axis 1) H) :
    ∃ g : ℝ → ℝ, ∀ x : ℝ, Tendsto (fun h : ℝ => window H h x / h) (𝓝[>] 0) (𝓝 (g x)) := by
  obtain ⟨C, hC⟩ := hb
  suffices pointwise : ∀ x : ℝ, ∃ l : ℝ,
      Tendsto (fun h : ℝ => window H h x / h) (𝓝[>] 0) (𝓝 l) from
    ⟨fun x => (pointwise x).choose, fun x => (pointwise x).choose_spec⟩
  intro x
  have hd (h : ℝ) (hh : 0 < h) : 0 < axis 1 (x+h) - axis 1 x :=
    sub_pos.mpr (strict_axis one_ne_zero (lt_add_of_pos_right x hh))
  have hlim : ∃ l : ℝ, Tendsto (fun h => chord (axis 1) H x (x+h)) (𝓝[>] 0) (𝓝 l) := by
    obtain ⟨d, hpos, hmono⟩ := local_chords ht x
    have hne : (Ioo 0 d).Nonempty := exists_between hpos
    rcases hmono with hi | ha
    · refine ⟨_, hi.tendsto_nhdsWithin_Ioo_right hne ⟨0, ?_⟩⟩
      rintro _ ⟨h, hh, rfl⟩
      exact div_nonneg (sub_nonneg.mpr (hm (le_add_of_nonneg_right hh.1.le))) (hd h hh.1).le
    · refine ⟨_, ha.tendsto_nhdsWithin_Ioo_right hne ⟨C / axis 1 x, ?_⟩⟩
      rintro _ ⟨h, hh, rfl⟩
      exact chord_upper hm hC x h hh.1
  obtain ⟨l, hl⟩ := hlim
  have he : Tendsto (fun h => (axis 1 (x+h) - axis 1 x) / h) (𝓝[>] 0) (𝓝 (exp x)) := by
    simpa only [axis, ite_eq_left zero_lt_one, one_mul, smul_eq_mul, div_eq_inv_mul] using
      (Real.hasDerivAt_exp x).tendsto_slope_zero_right
  refine ⟨l * exp x, (hl.mul he).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [chord, ← mul_div_assoc, div_mul_cancel₀ _ (hd h hh).ne', window]

end PowerLaw
