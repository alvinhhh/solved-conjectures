import PlaneDeletion
import PlaneTrunc

/-! A uniform variance estimate for the incidence saving on a fixed slice. -/

namespace SteinerTime
open Finset
noncomputable section
universe u
variable {α : Type u} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
private theorem shift_variance (k : ℕ) (hk : k ≤ Fintype.card α)
    (f : Finset α → ℝ) (b : ℝ) :
    avg k (fun E => (f E)^2) - (avg k f)^2 =
      avg k (fun E => (b-f E)^2) - (avg k (fun E => b-f E))^2 := by
  have hc : (full α k).card = (Fintype.card α).choose k := by simp [full]
  have hpos : 0 < ((Fintype.card α).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have he (E : Finset α) : (b-f E)^2 = b^2 - 2*b*f E + (f E)^2 := by ring
  unfold avg
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    ← Finset.mul_sum, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hc]
  field_simp
  ring

variable (D : Family α) (s : ℕ) (hd : Steiner D s)
include hd

private theorem square_point (k : ℕ) (E : Finset α) (he : E.card = k) :
    |((k.choose 2 : ℝ) - saving D s E)^2 - (col D 3 E : ℝ)| ≤
      (if 1 < col D 3 E then (1:ℝ) else 0) * (1+(k:ℝ))^6 := by
  have hz := saving_z D s hd E
  rw [he] at hz
  obtain ⟨hz,hzc,hgood⟩ := hz
  split
  · rw [one_mul]
    have hC : (col D 3 E : ℝ) ≤ (1+(k:ℝ))^3 := by
      have h := col_le D s hd 3 (by decide) E
      rw [he] at h
      exact le_trans (by exact_mod_cast h) (choose_major k k 3 le_rfl)
    have hz2 := pow_le_pow_left₀ hz (hzc.trans hC) 2
    rw [← pow_mul] at hz2
    have hc6 := hC.trans (pow_le_pow_right₀ (show 1 ≤ 1+(k:ℝ) by simp)
      (by decide : 3 ≤ (6:ℕ)))
    rw [abs_le]
    constructor
    · linarith only [hc6,sq_nonneg ((k.choose 2 : ℝ) - saving D s E)]
    · exact (sub_le_self _ (Nat.cast_nonneg _)).trans hz2
  · rename_i hn
    have h := le_of_not_gt hn
    rw [hgood h, zero_mul]
    rcases (show col D 3 E = 0 ∨ col D 3 E = 1 by omega) with h' | h' <;> simp [h']

private theorem square_error (k : ℕ) (hk : 2*k ≤ Fintype.card α) :
    |avg k (fun E => ((k.choose 2 : ℝ) - saving D s E)^2) -
      avg k (fun E => (col D 3 E : ℝ))| ≤ 4 * (1+(k:ℝ))^12 / (rep α s)^2 := by
  let e := fun E => ((k.choose 2 : ℝ) - saving D s E)^2 - (col D 3 E : ℝ)
  let X := 1+(k:ℝ)
  have hpos : 0 < ((Fintype.card α).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k ≤ Fintype.card α by omega)
  unfold avg
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc
    _ ≤ ∑ E ∈ full α k, |e E| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ E ∈ full α k, (if 1 < col D 3 E then (1:ℝ) else 0) * X^6 :=
      sum_le_sum fun E hE => square_point D s hd k E (mem_powersetCard.mp hE).2
    _ = ((badSlice D k).card : ℝ) * X^6 := by
      unfold badSlice
      rw [← Finset.sum_mul, sum_boole]
    _ ≤ ((Fintype.card α).choose k : ℝ) * (4 * X^6 / (rep α s)^2) * X^6 :=
      mul_le_mul_of_nonneg_right (bad_mass D s hd k hk) (by unfold X; positivity)
    _ = _ := by unfold X; ring

private theorem square_mean (k : ℕ) (hk : k ≤ Fintype.card α) :
    (avg k (fun E => (k.choose 2 : ℝ) - saving D s E))^2 ≤
      (1+(k:ℝ))^6 / (rep α s)^2 := by
  let z := fun E => (k.choose 2 : ℝ) - saving D s E
  have hz (E : Finset α) (he : E ∈ full α k) :
      0 ≤ z E ∧ z E ≤ (col D 3 E : ℝ) := by
    have h := saving_z D s hd E
    rw [(mem_powersetCard.mp he).2] at h
    exact ⟨h.1,h.2.1⟩
  have hr := rep_pos D s hd
  have ht : 0 ≤ tau α s := (show 0 ≤ 1 / (2 * rep α s) by positivity).trans
    (tau_bounds D s hd).1
  have h0 : 0 ≤ avg k z :=
    div_nonneg (sum_nonneg fun E hE => (hz E hE).1) (Nat.cast_nonneg _)
  have hu : avg k z ≤ (1+(k:ℝ))^3 / rep α s := by
    calc
      _ ≤ avg k (fun E => (col D 3 E : ℝ)) :=
        div_le_div_of_nonneg_right (sum_le_sum fun E hE => (hz E hE).2) (Nat.cast_nonneg _)
      _ = (k.choose 3 : ℝ) * tau α s := avg_three D s hd k hk
      _ ≤ (1+(k:ℝ))^3 * (1 / rep α s) :=
        mul_le_mul (choose_major k k 3 le_rfl) (tau_bounds D s hd).2 ht (by positivity)
      _ = _ := by ring
  have h := pow_le_pow_left₀ h0 hu 2
  rw [div_pow, ← pow_mul] at h
  exact h

/-- The first nonconstant term of the saving on a uniform k-set is the
deficit relative to the pair count. Its square agrees with the number of
collinear triples whenever that count is zero or one. -/
theorem saving_variance (k : ℕ) (hk : 2*k ≤ Fintype.card α) :
    |avg k (fun E => (saving D s E)^2) - (avg k (saving D s))^2
        - (k.choose 3 : ℝ) * tau α s| ≤
      9 * (1+(k:ℝ))^12 / (rep α s)^2 := by
  have hk' : k ≤ Fintype.card α := by omega
  rw [shift_variance k hk' (saving D s) (k.choose 2), ← avg_three D s hd k hk',
    sub_right_comm]
  have h₁ := square_error D s hd k hk
  have h₂ := square_mean D s hd k hk'
  have hpow := pow_le_pow_right₀ (show 1 ≤ 1+(k:ℝ) by simp) (by decide : 6 ≤ (12:ℕ))
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg (avg k (fun E => (k.choose 2 : ℝ) - saving D s E)))]
  have h := h₂.trans (div_le_div_of_nonneg_right hpow (sq_nonneg (rep α s)))
  refine (add_le_add h₁ h).trans ?_
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [show 0 ≤ (1+(k:ℝ))^12 by positivity]

end
end SteinerTime

#print axioms SteinerTime.saving_variance
