import HungCounting

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HungSample
open MeasureTheory Finset Set
open scoped Classical

variable {n i : ℕ} {Q : ℝ → ℝ}

/-- A strictly increasing coordinate change preserves the number of observations
below each sample value. This identity is needed only off the diagonals. -/
theorem rank_transform (hi : 1 ≤ i) (hn : i ≤ n) (hs : StrictMonoOn Q (Icc 0 1))
    (x : Fin n → ℝ) (hx : Function.Injective x) (hm : ∀ j, x j ∈ Icc (0:ℝ) 1) :
    rankVal (fun j => Q (x j)) i = Q (rankVal x i) := by
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨j, hj, _⟩ := unique_position (a := i - 1) (by omega : i - 1 ≤ k) x hx
    have hy : Function.Injective (fun j => Q (x j)) :=
      fun j l h => hx (hs.injOn (hm j) (hm l) h)
    have he : (Finset.univ.filter fun l => Q (x l) < Q (x j)) =
        (Finset.univ.filter fun l => x l < x j) :=
      Finset.filter_congr fun l _ => hs.lt_iff_lt (hm l) (hm j)
    rw [rank_eq x j hx (i := i) (by omega)]
    exact rank_eq _ j hy (by rw [he]; omega)

theorem integral_sample_map (hQ : Measurable Q)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) :
    (∫ x, g x ∂sample (Measure.map Q unitLaw) n) =
      ∫ x, g (fun j => Q (x j)) ∂sample unitLaw n := by
  have hm : Measurable (fun x : Fin n → ℝ => fun j => Q (x j)) :=
    measurable_pi_iff.2 fun j => hQ.comp (measurable_pi_apply j)
  rw [← sample_map n hQ, integral_map hm.aemeasurable hg.aestronglyMeasurable]

/-- Expectation at rank i under the product of the quantile law. -/
theorem marginal_law (hi : 1 ≤ i) (hn : i ≤ n) (hc : Continuous Q)
    (hs : StrictMonoOn Q (Icc 0 1)) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f (rankVal x i) ∂sample (Measure.map Q unitLaw) n) =
      (∫ t in (0:ℝ)..1, f (Q t) * (t ^ (i-1) * (1-t)^(n-i))) /
      (∫ t in (0:ℝ)..1, t ^ (i-1) * (1-t)^(n-i)) := by
  rw [integral_sample_map (g := fun x => f (rankVal x i)) hc.measurable
    (hf.measurable.comp (rank_measurable hi hn))]
  trans ∫ x, f (Q (rankVal x i)) ∂sample unitLaw n
  · apply integral_congr_ae
    filter_upwards [distinct_sample n, sample_support n] with x hx hm
    exact congrArg f (rank_transform hi hn hs x hx hm)
  cases i with
  | zero => omega
  | succ a =>
    cases n with
    | zero => omega
    | succ k =>
      rw [Nat.succ_sub_one, Nat.succ_sub_succ_eq_sub]
      exact (rank_normalized (k := k) (a := a) (by omega) (hf.comp hc)).2

/-- The two ranks are drawn from a single sample, so the integral is over the
triangle with the lower rank as the inner variable. -/
theorem adjacent_law (hi : 1 ≤ i) (hn : i < n) (hc : Continuous Q)
    (hs : StrictMonoOn Q (Icc 0 1)) {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    (∫ x, f (rankVal x i) (rankVal x (i+1)) ∂sample (Measure.map Q unitLaw) n) =
      (∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..t, f (Q u) (Q t) * (u ^ (i-1) * (1-t)^(n-i-1))) /
      (∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..t, u ^ (i-1) * (1-t)^(n-i-1)) := by
  have hm : Measurable (fun x : Fin n → ℝ => f (rankVal x i) (rankVal x (i+1))) :=
    hf.measurable.comp ((rank_measurable hi hn.le).prodMk
      (rank_measurable (i := i+1) (by omega) hn))
  rw [integral_sample_map hc.measurable hm]
  trans ∫ x, f (Q (rankVal x i)) (Q (rankVal x (i+1))) ∂sample unitLaw n
  · apply integral_congr_ae
    filter_upwards [distinct_sample n, sample_support n] with x hx hmem
    exact congrArg₂ f (rank_transform hi hn.le hs x hx hmem)
      (rank_transform (i := i+1) (by omega) hn hs x hx hmem)
  have hfQ : Continuous (Function.uncurry (fun u t => f (Q u) (Q t))) :=
    hf.comp ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
  cases i with
  | zero => omega
  | succ a =>
    match n with
    | 0 | 1 => omega
    | k+2 =>
      rw [Nat.succ_sub_one, show k + 2 - a.succ - 1 = k-a by omega]
      exact (adjacent_normalized (k := k) (a := a) (by omega)
        (f := fun u t => f (Q u) (Q t)) hfQ).2

end HungSample
