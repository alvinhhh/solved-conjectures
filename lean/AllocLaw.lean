import AllocScore
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SeriesAllocation
open Set Filter Topology CriticalDirection

/-- Failure CDF of the two-site series system at component failure probability x.
    Counts include the original component at each site. -/
def failure (a b : ℕ) (x : ℝ) := 1 - (1-x^a)*(1-x^b)
def pdf (a b : ℕ) := deriv (failure a b)
def Ordered (a b c d : ℕ) : Prop :=
  MonotoneOn (fun x => pdf c d x / pdf a b x) (Ioo 0 1)

theorem failure_diff (a b : ℕ) (x : ℝ) : HasDerivAt (failure a b) (pdf a b x) x := by
  have h : DifferentiableAt ℝ (failure a b) x := by unfold failure; fun_prop
  exact h.hasDerivAt

theorem change_density (a b : ℕ) (t : ℝ) :
    density a b t = pdf a b (Real.exp (-t)) * Real.exp (-t) := by
  have hf : ParallelRates.block a b 1 =
      fun s : ℝ => 1 - failure a b (Real.exp (-s)) := by
    funext s
    simp only [ParallelRates.block, failure, pow_one, sub_sub_cancel, ← Real.exp_nat_mul,
      mul_neg]
  have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-(Real.exp (-t))) t := by
    simpa using (hasDerivAt_id' t).neg.exp
  unfold density
  rw [hf]
  have hp := ((failure_diff a b (Real.exp (-t))).comp t he).const_sub 1
  simpa only [Function.comp_def, mul_neg, neg_neg] using hp.deriv

theorem pdf_positive {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {x : ℝ}
    (hx : x ∈ Ioo (0:ℝ) 1) : 0 < pdf a b x := by
  have h := density_pos (by exact_mod_cast ha : 0 < (a:ℝ)) (by exact_mod_cast hb : 0 < (b:ℝ))
    (neg_pos.mpr (Real.log_neg hx.1 hx.2))
  rw [change_density, neg_neg, Real.exp_log hx.1] at h
  exact pos_of_mul_pos_left h hx.1.le

theorem score_ordered {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Ordered a b c d ↔ ∀ t : ℝ, 0 < t → phi (a*t) (b*t) ≤ phi (c*t) (d*t) := by
  rw [← score_iff (by exact_mod_cast ha : (0:ℝ) < a) (by exact_mod_cast hb : (0:ℝ) < b)
    (by exact_mod_cast hc : (0:ℝ) < c) (by exact_mod_cast hd : (0:ℝ) < d)]
  have he (t : ℝ) (ht : 0 < t) : Real.exp (-t) ∈ Ioo (0:ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  have hdiv {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
      pdf c d x / pdf a b x ≤ pdf c d y / pdf a b y ↔
      pdf a b y / pdf c d y ≤ pdf a b x / pdf c d x := by
    rw [div_le_div_iff₀ (pdf_positive ha hb hx) (pdf_positive ha hb hy),
      div_le_div_iff₀ (pdf_positive hc hd hy) (pdf_positive hc hd hx), mul_comm (pdf a b y),
      mul_comm (pdf a b x)]
  have change (t : ℝ) : density a b t / density c d t =
      pdf a b (Real.exp (-t)) / pdf c d (Real.exp (-t)) := by
    rw [change_density, change_density, mul_div_mul_right _ _ (Real.exp_pos _).ne']
  constructor
  · intro h x hx y hy hxy
    simp only [change]
    exact (hdiv (he y hy) (he x hx)).mp (h (he y hy) (he x hx)
      (Real.exp_le_exp.mpr (neg_le_neg hxy)))
  · intro h x hx y hy hxy
    apply (hdiv hx hy).mpr
    have hh := h (mem_Ioi.mpr (neg_pos.mpr (Real.log_neg hy.1 hy.2)))
      (mem_Ioi.mpr (neg_pos.mpr (Real.log_neg hx.1 hx.2)))
      (neg_le_neg (Real.log_le_log hx.1 hxy))
    simpa only [change, neg_neg, Real.exp_log hy.1, Real.exp_log hx.1] using hh

#print axioms failure
#print axioms pdf
#print axioms Ordered
#print axioms failure_diff
#print axioms change_density
#print axioms pdf_positive
#print axioms score_ordered
end SeriesAllocation
