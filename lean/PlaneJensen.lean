import PlaneBase

namespace SteinerTime
open Finset
universe u
variable {α : Type u} [Fintype α]

private theorem exp_cubic_error {z t : ℝ} (hz : |z| ≤ t) (ht : t ≤ 1) :
    |Real.exp z - (1 + z + z ^ 2 / 2)| ≤ 2 * t * z ^ 2 := by
  have h := Real.exp_bound (hz.trans ht) (n := 3) (by norm_num)
  have hs : (∑ m ∈ range 3, z ^ m / (m.factorial : ℝ)) = 1 + z + z ^ 2 / 2 := by
    norm_num [sum_range_succ, Nat.factorial]
  rw [hs] at h
  refine h.trans ?_
  calc
    _ ≤ |z| ^ 3 * 2 := mul_le_mul_of_nonneg_left (by norm_num [Nat.factorial]) (by positivity)
    _ = 2 * |z| * z ^ 2 := by rw [pow_succ, sq_abs]; ring
    _ ≤ 2 * t * z ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num)) (sq_nonneg z)

private theorem exp_shift_error {x z t : ℝ} (hx : |x| ≤ t) (hz : |z| ≤ t)
    (ht0 : 0 ≤ t) (ht : t ≤ 1) :
    |Real.exp (x + z) - Real.exp x - Real.exp x * z - z ^ 2 / 2| ≤ 10 * t * z ^ 2 := by
  have hd := (Real.abs_exp_sub_one_le (hx.trans ht)).trans
    (mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 2))
  have he : |Real.exp x| ≤ 3 := by
    rw [abs_of_pos (Real.exp_pos x)]
    linarith only [(le_abs_self _).trans hd, ht]
  rw [Real.exp_add, show Real.exp x * Real.exp z - Real.exp x - Real.exp x * z - z ^ 2 / 2 =
    Real.exp x * (Real.exp z - (1 + z + z ^ 2 / 2)) + (Real.exp x - 1) * (z ^ 2 / 2) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ z ^ 2 / 2 by positivity)]
  calc
    _ ≤ 3 * (2 * t * z ^ 2) + 2 * t * (z ^ 2 / 2) :=
      add_le_add (mul_le_mul he (exp_cubic_error hz ht) (abs_nonneg _) (by norm_num))
        (mul_le_mul_of_nonneg_right hd (by positivity))
    _ ≤ 10 * t * z ^ 2 := by linarith only [mul_nonneg ht0 (sq_nonneg z)]

private theorem slice_const {k : ℕ} (hk : k ≤ Fintype.card α) (c : ℝ) :
    avg k (fun _ : Finset α => c) = c := by
  have hn : 0 < ((Fintype.card α).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [avg, sum_const, nsmul_eq_mul, full, card_powersetCard, card_univ,
    mul_div_cancel_left₀ _ hn.ne']

private theorem slice_sub (k : ℕ) (f g : Finset α → ℝ) :
    avg k (fun E => f E - g E) = avg k f - avg k g := by
  simp only [avg, sum_sub_distrib, sub_div]

private theorem slice_scale (k : ℕ) (c : ℝ) (f : Finset α → ℝ) :
    avg k (fun E => c * f E) = c * avg k f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

private theorem slice_mono {k : ℕ} {f g : Finset α → ℝ}
    (h : ∀ E ∈ full α k, f E ≤ g E) : avg k f ≤ avg k g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

private theorem slice_abs {k : ℕ} {f g : Finset α → ℝ}
    (h : ∀ E ∈ full α k, |f E| ≤ g E) : |avg k f| ≤ avg k g := by
  unfold avg
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ ((Fintype.card α).choose k : ℝ))]
  exact div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum h)) (by positivity)

private theorem slice_variance {k : ℕ} (hk : k ≤ Fintype.card α) (f : Finset α → ℝ) :
    avg k (fun E => (f E - avg k f) ^ 2) = avg k (fun E => (f E) ^ 2) - (avg k f) ^ 2 := by
  have hid : (fun E => (f E - avg k f) ^ 2) =
      (fun E => (f E) ^ 2 - 2 * avg k f * f E - (-(avg k f ^ 2))) := by
    funext E
    ring
  rw [hid, slice_sub, slice_sub, slice_scale, slice_const hk]
  ring

theorem exp_avg_variance [DecidableEq α] (k : ℕ) (hk : k ≤ Fintype.card α) (f : Finset α → ℝ)
    (b a : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a*b ≤ 1)
    (hf : ∀ E ∈ full α k, 0 ≤ f E ∧ f E ≤ b) :
    let V := avg k (fun E => (f E)^2) - (avg k f)^2
    0 ≤ V ∧ |avg k (fun E => Real.exp (a * f E)) - Real.exp (a * avg k f) -
      a^2 / 2 * V| ≤ 10*a^3*b*V := by
  let μ := avg k f
  have hm : 0 ≤ μ := by
    rw [← slice_const hk 0]
    exact slice_mono (fun E hE => (hf E hE).1)
  have hmb : μ ≤ b := by
    rw [← slice_const hk b]
    exact slice_mono (fun E hE => (hf E hE).2)
  have hx : |a * μ| ≤ a * b := by
    rw [abs_of_nonneg (mul_nonneg ha hm)]
    exact mul_le_mul_of_nonneg_left hmb ha
  have herr : |avg k (fun E => Real.exp (a * f E) - Real.exp (a * μ) -
      (Real.exp (a * μ) * a) * (f E - μ) - a ^ 2 / 2 * (f E - μ) ^ 2)| ≤
      avg k (fun E => 10 * a ^ 3 * b * (f E - μ) ^ 2) := by
    apply slice_abs
    intro E hE
    obtain ⟨h0, h1⟩ := hf E hE
    have hz : |a * (f E - μ)| ≤ a * b := by
      rw [abs_mul, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) ha
    have h := exp_shift_error hx hz (mul_nonneg ha hb) hab
    rw [show a * μ + a * (f E - μ) = a * f E by ring] at h
    rw [show Real.exp (a * μ) * a * (f E - μ) = Real.exp (a * μ) * (a * (f E - μ)) by ring,
      show a ^ 2 / 2 * (f E - μ) ^ 2 = (a * (f E - μ)) ^ 2 / 2 by ring,
      show 10 * a ^ 3 * b * (f E - μ) ^ 2 = 10 * (a * b) * (a * (f E - μ)) ^ 2 by ring]
    exact h
  rw [slice_sub, slice_sub, slice_sub, slice_const hk, slice_scale, slice_sub,
    slice_const hk, slice_scale, slice_scale] at herr
  have hc : avg k f - μ = 0 := sub_self _
  rw [hc, mul_zero, sub_zero, slice_variance hk] at herr
  refine ⟨?_, herr⟩
  rw [← slice_variance hk, ← slice_const hk 0]
  exact slice_mono (fun E _ => sq_nonneg _)

end SteinerTime

#print axioms SteinerTime.exp_avg_variance
