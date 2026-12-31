import RecordDiagonal

/-! The weighted row uses only the original factors from coefficient
extraction. The exponent zero at the endpoint is treated separately. -/
noncomputable section
open Finset
namespace ForestPeak

/-- Coefficients of (1-pD)^m/(1-x), with D = x/2 + x²/3 + … . -/
def power (p : ℝ) : ℕ → Seq
  | 0 => fun _ => 1
  | m+1 => step p (power p m)

theorem coeff_zero (p : ℝ) : coeff p 0 = fun _ => 1 := by
  apply coeff_unique p 0 rfl
  intro j
  simp [conv, q]

theorem coeff_power (p : ℝ) (m : ℕ) :
    coeff p ((m : ℝ)*p) = power p m := by
  induction m with
  | zero => rw [Nat.cast_zero, zero_mul, coeff_zero, power]
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, coeff_step, ih, power]

theorem accum_one (j : ℕ) : accum (fun _ => 1) j = (j : ℝ)+1 := by
  simp [accum]

theorem norm_edge {p : ℝ} {k : ℕ} (hk : 1 ≤ k) (he : (k : ℝ)*p = 1) :
    normal p k = (k : ℝ)^2 := by
  have e₁ : coeff p 0 = step p (coeff p (-p)) := by
    rw [← coeff_step, neg_add_cancel]
  have e₂ := accum_step_eq p (coeff p (-p)) (k-1)
  rw [← e₁, coeff_zero, accum_one, Nat.cast_sub hk, Nat.cast_one, sub_add_cancel] at e₂
  unfold normal midVal
  rw [show 1-((k : ℝ)+1)*p = -p by linarith]
  have e₃ := congrArg (fun r : ℝ => (k : ℝ) * r) e₂
  linarith only [e₃, congrArg (fun r : ℝ => r * v (coeff p (-p)) (k-1)) he]

/-- The reduced coefficient in the Lagrange formula. At k=n the
factor n-D cancels the denominator 1-D/n and leaves n². -/
def extracted (n k : ℕ) : ℝ :=
  if k = n then (k : ℝ)^2 else
    midVal k (power (n : ℝ)⁻¹ (n-k-1))

theorem norm_extracted {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    normal (n : ℝ)⁻¹ k = extracted n k := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have en := mul_inv_cancel₀ hn.ne'
  unfold extracted
  split
  · next h => subst k; exact norm_edge hk en
  · next h =>
    have e : 1-((k : ℝ)+1)*(n : ℝ)⁻¹ = ((n-k-1 : ℕ) : ℝ)*(n : ℝ)⁻¹ := by
      rw [Nat.cast_sub (by omega : 1 ≤ n-k), Nat.cast_sub hkn, Nat.cast_one]
      linarith only [en]
    rw [normal, e, coeff_power]

def factor (p : ℝ) (k : ℕ) : ℝ := ∏ i ∈ range k, (1 - (i : ℝ)*p)

def weight (n k : ℕ) : ℝ := (n : ℝ)^n / (n : ℝ)^2 * factor (n : ℝ)⁻¹ k

def forestRow (n k : ℕ) : ℝ := weight n k * extracted n k

theorem weight_succ (n k : ℕ) :
    weight n (k+1) = weight n k * (1-(k : ℝ)*(n : ℝ)⁻¹) := by
  unfold weight factor
  rw [prod_range_succ, mul_assoc]

theorem weight_pos {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) : 0 < weight n k := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply mul_pos (by positivity)
  refine prod_pos fun i hi => sub_pos.mpr ?_
  rw [← div_eq_mul_inv, div_lt_iff₀ hn', one_mul]
  exact_mod_cast ((mem_range.mp hi).trans_le hk)

theorem row_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : 0 < forestRow n k := by
  refine mul_pos (weight_pos (by omega) hkn) ?_
  by_cases e : k = n
  · rw [extracted, ite_eq_left e]
    exact pow_pos (by exact_mod_cast (by omega : 0 < k)) _
  rw [← norm_extracted hk hkn]
  have hn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he : ((k : ℝ)+1)*(n : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hn, one_mul]
    exact_mod_cast (by omega : k+1 ≤ n)
  have H := coeff_kernel (k := k) (inv_pos.mpr hn).le (sub_nonneg.mpr he) (by ring)
  have hkp : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  exact lt_of_lt_of_le
    (mul_pos (by linarith [harm_half k] : 0 < (k : ℝ) - harm k) (H.acc_pos (k-1) (by omega)))
    H.value_range.1

theorem row_strict_of_reduced {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n)
    (hs : StrictAt (n : ℝ)⁻¹ k) :
    forestRow n (k-1)*forestRow n (k+1) < (forestRow n k)^2 := by
  have hw : weight n k = weight n (k-1)*(1-((k : ℝ)-1)*(n : ℝ)⁻¹) := by
    have e := weight_succ n (k-1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_one] at e
  have hf := mul_pos (weight_pos (n := n) (k := k-1) (by omega) (by omega))
    (weight_pos (n := n) (k := k) (by omega) (by omega))
  unfold forestRow
  rw [← norm_extracted (by omega : 1 ≤ k-1) (by omega : k-1 ≤ n),
      ← norm_extracted (by omega : 1 ≤ k+1) (by omega : k+1 ≤ n),
      ← norm_extracted (by omega : 1 ≤ k) hkn.le, weight_succ]
  unfold StrictAt at hs
  have h := mul_lt_mul_of_pos_left hs hf
  rw [hw] at h ⊢
  linarith only [h]

end ForestPeak
