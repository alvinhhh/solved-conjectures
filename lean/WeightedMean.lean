import Mathlib.Analysis.MeanInequalities

namespace BinomialRows.Weighted

open Finset

private lemma mean_bound {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) {s : ℝ} (hs : ∑ i, x i ≤ s) :
    (Fintype.card ι : ℝ) ^ Fintype.card ι * (∏ i, x i) ≤ s ^ Fintype.card ι := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp : 0 ≤ ∏ i, x i := prod_nonneg fun i _ => hx i
  have hgm : (∏ i, x i) ^ (Fintype.card ι : ℝ)⁻¹ ≤ (∑ i, x i) / (Fintype.card ι : ℝ) := by
    simpa using Real.geom_mean_le_arith_mean univ (fun _ : ι => (1 : ℝ)) x
      (fun _ _ => zero_le_one) (by simpa using hn) (fun i _ => hx i)
  have h := ((le_div_iff₀ hn).mp hgm).trans hs
  have hg := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hp _) hn.le) h (Fintype.card ι)
  rw [mul_pow, Real.rpow_inv_natCast_pow hp Fintype.card_pos.ne', mul_comm] at hg
  exact hg

theorem cut_product {ι : Type*} [Fintype ι] [Nonempty ι] (D E m : ι → ℕ) (S : ℕ)
    (hd : ∀ i, 0 < D i) (he : ∀ i, 0 < E i) (hm : ∀ i, 0 < m i)
    (hs : (∑ i, (E i : ℝ) / ((m i : ℝ) * D i)) ≤ (S : ℝ)) :
    Fintype.card ι ^ Fintype.card ι * (∏ i, E i) ≤
      S ^ Fintype.card ι * (∏ i, m i) * (∏ i, D i) := by
  have hm' : 0 < ∏ i, (m i : ℝ) := prod_pos fun i _ => by exact_mod_cast hm i
  have hd' : 0 < ∏ i, (D i : ℝ) := prod_pos fun i _ => by exact_mod_cast hd i
  have h := mean_bound (fun i => (E i : ℝ) / ((m i : ℝ) * D i))
    (fun i => div_nonneg (by exact_mod_cast (he i).le) (by positivity)) hs
  rw [prod_div_distrib, prod_mul_distrib, ← mul_div_assoc] at h
  have h' := (div_le_iff₀ (mul_pos hm' hd')).mp h
  rw [← mul_assoc] at h'
  exact_mod_cast h'

end BinomialRows.Weighted
