import RecordKernel

/-! The scalar step in the log-concavity proof. No computation with
approximations of harmonic numbers or mode locations is involved. -/
noncomputable section
open Finset
namespace ForestPeak

def curv (K h p : ℝ) : ℝ :=
  h / K^2 + p*(2 + 2/K + 4*h + (K+1)*p*h^2)

theorem harm_large (k : ℕ) (hk : 9 ≤ k) :
    5 * harm k ≤ (k : ℝ)+1 ∧ 400 * (harm k)^2 ≤ 169 * k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [harm, sum_range_succ, d]
  | succ k hk ih =>
    have hq : (9 : ℝ) ≤ k := by exact_mod_cast hk
    have hu : d k ≤ 1/10 := by
      unfold d
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have e : ((k : ℝ)+2)*d k = 1 := by unfold d; field_simp
    have hstep : harm (k+1) = harm k + d k := sum_range_succ _ _
    rw [hstep, Nat.cast_succ]
    constructor
    · linarith [ih.1]
    linarith [ih.2, mul_le_mul_of_nonneg_right ih.1 (d_pos k).le,
      mul_le_mul_of_nonneg_right hu (d_pos k).le, d_pos k]

theorem harm_center {K h : ℝ} (hk : 9 ≤ K) (hh : 400*h^2 ≤ 169*K) :
    60*h ≤ 13*K := by
  by_contra! he
  linarith [mul_pos (sub_pos.mpr he) (show 0 < 60*h+13*K by linarith),
    mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ K by linarith)]

theorem harm_linear {K h : ℝ} (hk : 9 ≤ K) (hh : 400*h^2 ≤ 169*K) :
    8*(K-1)*h ≤ K*(K+5) := by
  have hq : 0 < K := by linarith
  have ht : 0 ≤ K-9 := by linarith
  have c : 0 < 25*K*(K+5)^2 - 676*(K-1)^2 := by
    have e : 25*K*(K+5)^2 - 676*(K-1)^2 =
        25*(K-9)^3 + 249*(K-9)^2 + 384*(K-9) + 836 := by ring
    rw [e]
    positivity
  by_contra! he
  have d₀ := mul_pos (sub_pos.mpr he)
    (show 0 < 8*(K-1)*h + K*(K+5) by
      have hp : 0 < K*(K+5) := by positivity
      linarith)
  linarith [mul_pos hq c, mul_le_mul_of_nonneg_right hh (sq_nonneg (K-1))]

theorem curv_base {K h p : ℝ} (hk : 9 ≤ K) (hh : 400*h^2 ≤ 169*K)
    (hh₀ : 0 ≤ h) (hp : 0 ≤ p) :
    (K-1)*curv K h p - 1 ≤
      -(3/4) + p*(2*K + 4*(K-1)*h) + p^2*K^2*h^2 := by
  have hq : 0 < K := by linarith
  have q₁ : (K-1)*(h/K^2) ≤ 1/4 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < K^2)]
    linarith [mul_le_mul_of_nonneg_right (harm_center hk hh) hq.le, sq_nonneg K]
  have q₂ : (K-1)*(2+2/K) ≤ 2*K := by
    field_simp
    linarith
  unfold curv
  linarith [mul_le_mul_of_nonneg_left q₂ hp, sq_nonneg (p*h)]

theorem curv_upper {K h p : ℝ} (hk : 9 ≤ K) (hh : 400*h^2 ≤ 169*K)
    (hh₀ : 0 ≤ h) (hp : 0 ≤ p) :
    (K-1)*curv K h p - 1 ≤ p*K^2*(1/2+6/5*(K*p)) := by
  have h₁ := curv_base hk hh hh₀ hp
  have h₂ := mul_le_mul_of_nonneg_left (harm_linear hk hh) hp
  have h₃ : h^2 + 27/4 ≤ 6/5*K := by linarith
  linarith [mul_le_mul_of_nonneg_left h₃ (sq_nonneg (p*K)), sq_nonneg (1-3*K*p)]

theorem curv_strict {K h p : ℝ} (hk : 9 ≤ K) (hh : 400*h^2 ≤ 169*K)
    (hh₀ : 0 ≤ h) (hp : 0 < p) (hpk : 0 ≤ 1-K*p) :
    (1-K*p)*(K-1)*curv K h p < 1-K*p + p*(K-h)^2 := by
  have hq : 0 < K := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (curv_upper hk hh hh₀ hp.le) hpk
  have h₂ : (1-K*p)*(1/2+6/5*(K*p)) ≤ 289/480 := by
    linarith [sq_nonneg (24*(K*p)-7)]
  have h₃ : 289/480*K^2 < (K-h)^2 := by
    have ht : 47/60*K ≤ K-h := by linarith [harm_center hk hh]
    linarith [mul_self_le_mul_self (by positivity : 0 ≤ 47/60*K) ht, pow_pos hq 2]
  linarith [mul_lt_mul_of_pos_left h₃ hp,
    mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ p*K^2)]

end ForestPeak
