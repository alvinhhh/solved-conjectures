import GlueFrequency
import GlueScaleRegion
import ScaledWedge

/-!
Frequency for arbitrary additive submonoids of ℕ with at least one valid
gluing. Gaps and extreme atoms are measured on the original factors.
-/
open Finset Filter Topology
noncomputable section
namespace Gluing

def gridRate (g h : ℕ) (P : ℕ → ℕ → Prop) (N : ℕ) : ℝ :=
  count P N / scaledTotal g h (N-1)

variable {A B : AddSubmonoid ℕ} {g h a b c d D E K : ℕ}
  {P Q : ℕ → ℕ → Prop} {v : ℝ}

private theorem grid_transfer (hg : 0 < g) (hh : 0 < h) (hc : Nat.Coprime g h)
    (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ x ≥ K, ∀ y ≥ K, (c*x + K ≤ b*y ∨ b*y + K < c*x) →
      (a*y + K ≤ d*x ∨ d*x + K < a*y) → Nat.Coprime x y → (P x y ↔ Q x y))
    (hq : Tendsto (gridRate g h Q) atTop (𝓝 v)) : Tendsto (gridRate g h P) atTop (𝓝 v) := by
  let f := fun n => (#(primitive P n) : ℝ) - #(primitive Q n)
  have hf : Tendsto (fun n => f n / scaledTotal g h n) atTop (𝓝 0) := by
    apply scaled_ratio_of_discrepancy hg hh hc f 0 (6*(K:ℝ)+2)
    intro n hn
    rw [zero_mul, sub_zero]
    exact (perturb ha hb hw n).trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hn))))
  have sub : Tendsto (fun n => gridRate g h P n - gridRate g h Q n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, f, sub_div, gridRate, count] using
      hf.comp (tendsto_sub_atTop_nat 1)
  simpa using sub.add hq

private theorem grid_positive (hg : 0 < g) (hh : 0 < h) (hc : Nat.Coprime g h) :
    ∀ᶠ n : ℕ in atTop, 0 < scaledTotal g h (n-1) := by
  obtain ⟨C,hC,hb⟩ := scaledTotal_lower hg hh hc
  filter_upwards [eventually_ge_atTop 2, (tendsto_sub_atTop_nat 1).eventually hb] with n hn h
  have hp : 0 < ((n-1:ℕ) : ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  exact lt_of_lt_of_le (by positivity : 0 < ((n-1:ℕ) : ℝ)^2 / C) h

private theorem grid_all (hg : 0 < g) (hh : 0 < h) (hc : Nat.Coprime g h) :
    Tendsto (gridRate g h (scaled g h allPoints)) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [grid_positive hg hh hc] with n hn
  exact (div_self hn.ne').symm

private theorem grid_ratio (hg : 0 < g) (hh : 0 < h) (hc : Nat.Coprime g h)
    (hp : Tendsto (gridRate g h P) atTop (𝓝 v))
    (hq : Tendsto (gridRate g h Q) atTop (𝓝 1)) :
    Tendsto (fun n => count P n / count Q n) atTop (𝓝 v) := by
  have hdiv := hp.div hq (by norm_num)
  rw [div_one] at hdiv
  apply hdiv.congr'
  filter_upwards [grid_positive hg hh hc] with n hn
  exact div_div_div_cancel_right₀ hn.ne' _ _

private theorem grid_region (hg : 0 < g) (hh : 0 < h) (hc : Nat.Coprime g h)
    (ea : Extremes A a b) (eb : Extremes B c d) (D E : ℕ) :
    Tendsto (gridRate g h (scaled g h (Region A B D E a b c d))) atTop
      (𝓝 (proportion A B D E a b c d)) := by
  by_cases hz : max D E = 0
  · have eq : Region A B D E a b c d = allPoints := by
      funext x y
      simp only [Region, hz, true_or, allPoints]
    rw [eq, proportion, ite_eq_left hz]
    exact grid_all hg hh hc
  by_cases hw : Condition A B D E
  · have eq : Region A B D E a b c d = (fun x y => c*x ≤ b*y ∧ a*y ≤ d*x) := by
      funext x y
      simp [Region, hz, hw]
    rw [eq, proportion, ite_eq_right hz, ite_eq_left hw]
    exact scaled_gluing_wedge_frequency hg hh hc a b c d ea.1.1
      (ea.2.2 _ ea.2.1).1 (eb.2.2 _ eb.2.1).1
  · have eq : scaled g h (Region A B D E a b c d) = (fun _ _ => False) := by
      funext x y
      simp [scaled, Region, hz, hw]
    rw [eq, proportion, ite_eq_right hz, ite_eq_right hw]
    have he (n : ℕ) : lattice (fun _ _ => False) n = ∅ := by simp [lattice]
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall (fun n => by simp [gridRate, count, primitive, he])

theorem dilated_limits (hg : 0 < g) (hh : 0 < h) (hc : Nat.Coprime g h)
    (hA : Cof A) (hB : Cof B) (ea : Extremes A a b) (eb : Extremes B c d)
    (ha : Sharp A D) (hb : Sharp B E) :
    let U := dilate g A
    let V := dilate h B
    let p := proportion U V D E (g*a) (g*b) (h*c) (h*d)
    Tendsto (frequency U V Bland) atTop (𝓝 p) ∧
      Tendsto (frequency U V Tasty) atTop (𝓝 (1-p)) := by
  intro U V p
  have ea' := ea.dilate_ext hg
  have eb' := eb.dilate_ext hh
  have hv : Tendsto (gridRate g h (Valid U V)) atTop (𝓝 1) := by
    obtain ⟨T,ht⟩ := large_dilate_valid hg hh hA hB ea eb
    apply grid_transfer (K := T) (c := c) (d := d) hg hh hc ea.1.1 ea.2.1.1 _ (grid_all hg hh hc)
    intro x hx y hy _ _ hxy
    simpa only [scaled, allPoints, and_true] using ht x hx y hy hxy
  have hbl : Tendsto (gridRate g h (pairClass U V Bland)) atTop (𝓝 p) := by
    obtain ⟨T,ht⟩ := large_dilate_region hg hh hA hB ea eb ha hb
    exact grid_transfer hg hh hc ea'.1.1 ea'.2.1.1 ht (grid_region hg hh hc ea' eb' D E)
  have hta : Tendsto (gridRate g h (pairClass U V Tasty)) atTop (𝓝 (1-p)) := by
    have eq : pairClass U V Tasty = (fun x y => Valid U V x y ∧ ¬ Bland (glue U V x y)) := by
      funext x y
      apply propext
      exact and_congr_right fun hw => Valid.dilate_tasty hg hh hA hB hw
    apply (hv.sub hbl).congr'
    refine Eventually.of_forall ?_
    intro n
    rw [eq]
    change count (Valid U V) n / scaledTotal g h (n-1) -
      count (fun x y => Valid U V x y ∧ Bland (glue U V x y)) n / scaledTotal g h (n-1) =
      count (fun x y => Valid U V x y ∧ ¬ Bland (glue U V x y)) n / scaledTotal g h (n-1)
    rw [count_compl (Valid U V) (fun x y => Bland (glue U V x y)), sub_div]
  exact ⟨grid_ratio hg hh hc hbl hv, grid_ratio hg hh hc hta hv⟩

theorem valid_count_positive (hv : ∃ x y, Valid A B x y) :
    ∀ᶠ N : ℕ in atTop, 0 < count (Valid A B) N := by
  obtain ⟨x,y,h⟩ := hv
  filter_upwards [eventually_ge_atTop (x+y+1)] with N hn
  unfold count
  have hp : 0 < #(primitive (Valid A B) (N-1)) := by
    apply Finset.card_pos.mpr
    refine ⟨(x,y), ?_⟩
    exact mem_filter.mpr ⟨(mem_lattice ..).mpr ⟨⟨h.xp, by omega⟩, ⟨h.yp, by omega⟩, h⟩, h.cop⟩
  exact_mod_cast hp

/-- The only hypothesis is that at least one admissible gluing exists. -/
theorem gluing_frequency_all (hv : ∃ x y, Valid A B x y) :
    ∃ a b c d D E, Extremes A a b ∧ Extremes B c d ∧ Sharp A D ∧ Sharp B E ∧
      Tendsto (frequency A B Bland) atTop (𝓝 (proportion A B D E a b c d)) ∧
      Tendsto (frequency A B Tasty) atTop (𝓝 (1 - proportion A B D E a b c d)) := by
  obtain ⟨x,y,hxy⟩ := hv
  obtain ⟨g,U,hg,hU,rfl⟩ := normalize hxy.xm hxy.xp
  obtain ⟨h,V,hh,hV,rfl⟩ := normalize hxy.ym hxy.yp
  have hc : g.Coprime h := hxy.cop.of_dvd (dilate_dvd hxy.xm) (dilate_dvd hxy.ym)
  obtain ⟨a,b,ea⟩ := hU.extr
  obtain ⟨c,d,eb⟩ := hV.extr
  obtain ⟨D,ha⟩ := hU.sharp
  obtain ⟨E,hb⟩ := hV.sharp
  exact ⟨g*a, g*b, h*c, h*d, D, E, ea.dilate_ext hg, eb.dilate_ext hh,
    (dilate_sharp hg).mpr ha, (dilate_sharp hh).mpr hb,
    dilated_limits hg hh hc hU hV ea eb ha hb⟩

#print axioms Gluing.valid_count_positive
#print axioms Gluing.dilated_limits
#print axioms Gluing.gluing_frequency_all
end Gluing
end
