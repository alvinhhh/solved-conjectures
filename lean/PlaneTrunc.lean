import PlaneIncidence

/-! Pointwise and slice estimates for truncated inclusion-exclusion. -/

namespace SteinerTime
open Finset
noncomputable section
universe u
variable {α : Type u} [Fintype α] [DecidableEq α]

/-- For positive orders, empty intersections contribute zero. -/
private def remainderSum (D : Family α) (E : Finset α) (h : ℕ) : ℝ :=
  ∑ L ∈ D, (((L ∩ E).card - 1).choose h : ℝ)

section
omit [Fintype α]

private theorem remainder_nonneg (D : Family α) (E : Finset α) (h : ℕ) :
    0 ≤ remainderSum D E h :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

private theorem remainder_step (D : Family α) (E : Finset α) (h : ℕ) (hh : 1 ≤ h) :
    remainderSum D E h + remainderSum D E (h+1) = (col D (h+1) E : ℝ) := by
  unfold remainderSum col
  rw [← sum_add_distrib, Nat.cast_sum]
  refine sum_congr rfl fun L _ => ?_
  cases (L ∩ E).card with
  | zero => simp [Nat.choose_eq_zero_of_lt (show 0 < h from hh)]
  | succ n => rw [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add]

private theorem remainder_le (D : Family α) (E : Finset α) (h : ℕ) (hh : 1 ≤ h) :
    remainderSum D E h ≤ (col D (h+1) E : ℝ) := by
  rw [← remainder_step D E h hh]
  exact le_add_of_nonneg_right (remainder_nonneg D E _)

private theorem triple_zero (n : ℕ) (hn : n.choose 3 ≤ 1) : (n - 1).choose 3 = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [Nat.succ_sub_one]
    apply Nat.choose_eq_zero_of_lt
    by_contra! hm
    have ha := Nat.choose_pos (show 2 ≤ m by omega)
    have hb := Nat.choose_pos hm
    change (m+1).choose (2+1) ≤ 1 at hn
    rw [Nat.choose_succ_succ] at hn
    change m.choose 2 + m.choose 3 ≤ 1 at hn
    omega

private theorem remainder_three (D : Family α) (E : Finset α) (hc : col D 3 E ≤ 1) :
    remainderSum D E 3 = 0 := by
  refine sum_eq_zero fun L hL => ?_
  have hl : (L ∩ E).card.choose 3 ≤ col D 3 E :=
    single_le_sum (f := fun B => (B ∩ E).card.choose 3) (fun _ _ => Nat.zero_le _) hL
  rw [triple_zero _ (hl.trans hc), Nat.cast_zero]

end

private theorem saving_eq_remainder (D : Family α) (s : ℕ) (hd : Steiner D s) (E : Finset α) :
    saving D s E = remainderSum D E 1 := by
  have hpoints : (col D 1 E : ℝ) = rep α s * (E.card : ℝ) := by
    rw [col_through, Nat.cast_sum]
    calc
      _ = ∑ _ ∈ E.powersetCard 1, rep α s := by
        refine sum_congr rfl fun T hT => ?_
        obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hT).2
        exact rep_through D s hd x
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, Nat.choose_one_right, mul_comm]
  have hhits : (hits D E : ℝ) = ∑ L ∈ D, if ¬ Disjoint L E then (1 : ℝ) else 0 := by
    rw [hits, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  unfold saving
  rw [← hpoints, hhits, col, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun L _ => ?_
  simp only [disjoint_iff_inter_eq_empty, ← card_eq_zero]
  cases (L ∩ E).card <;> simp

theorem saving_z (D : Family α) (s : ℕ) (hd : Steiner D s) (E : Finset α) :
    let z := (E.card.choose 2 : ℝ) - saving D s E
    0 ≤ z ∧ z ≤ (col D 3 E : ℝ) ∧ (col D 3 E ≤ 1 → z = (col D 3 E : ℝ)) := by
  have hz : (E.card.choose 2 : ℝ) - saving D s E = remainderSum D E 2 := by
    rw [saving_eq_remainder D s hd, ← col_two D s hd E, ← remainder_step D E 1 le_rfl,
      add_sub_cancel_left]
  dsimp only
  rw [hz]
  refine ⟨remainder_nonneg D E _, remainder_le D E 2 (by decide), fun hc => ?_⟩
  rw [← remainder_step D E 2 (by decide), remainder_three D E hc, add_zero]

theorem saving_bounds (D : Family α) (s : ℕ) (hd : Steiner D s) (E : Finset α) :
    0 ≤ saving D s E ∧ saving D s E ≤ (E.card.choose 2 : ℝ) := by
  rw [saving_eq_remainder D s hd, ← col_two D s hd E]
  exact ⟨remainder_nonneg D E _, remainder_le D E 1 le_rfl⟩

private theorem trunc_error (D : Family α) (s : ℕ) (hd : Steiner D s) (E : Finset α)
    (H : ℕ) (hH : 1 ≤ H) :
    saving D s E - truncSaving D H E = (-1 : ℝ)^(H+1) * remainderSum D E H := by
  induction H, hH using Nat.le_induction with
  | base =>
    rw [saving_eq_remainder D s hd]
    simp [truncSaving]
  | succ H hH ih =>
    have hI : Icc 2 (H+1) = insert (H+1) (Icc 2 H) := by
      ext h
      simp only [mem_Icc, mem_insert]
      omega
    have hU : truncSaving D (H+1) E =
        truncSaving D H E + (-1 : ℝ)^(H+1) * (col D (H+1) E : ℝ) := by
      unfold truncSaving
      rw [hI, sum_insert (by simp), add_comm]
    rw [hU, sub_add_eq_sub_sub, ih, ← remainder_step D E H hH, pow_succ (-1 : ℝ) (H+1)]
    ring

private theorem abs_trunc_error (D : Family α) (s : ℕ) (hd : Steiner D s) (E : Finset α)
    (H : ℕ) (hH : 1 ≤ H) :
    |saving D s E - truncSaving D H E| ≤ (col D (H+1) E : ℝ) := by
  rw [trunc_error D s hd E H hH, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (remainder_nonneg D E H)]
  exact remainder_le D E H hH

theorem trunc_L1 (D : Family α) (s : ℕ) (hd : Steiner D s) (k H : ℕ)
    (hk : k ≤ Fintype.card α) (hH : 2 ≤ H) (hn : H+1 ≤ Fintype.card α) :
    avg k (fun E => |saving D s E - truncSaving D H E|) ≤
      (k.choose (H+1) : ℝ) / (rep α s)^(H-1) := by
  obtain ⟨he, _, hu⟩ := avg_col D s hd k (H+1) hk (by omega) hn
  calc
    _ ≤ avg k (fun E => (col D (H+1) E : ℝ)) := by
      unfold avg
      exact div_le_div_of_nonneg_right
        (sum_le_sum fun E _ => abs_trunc_error D s hd E H (by omega)) (Nat.cast_nonneg _)
    _ = (k.choose (H+1) : ℝ) * density D s (H+1) := he
    _ ≤ (k.choose (H+1) : ℝ) * (1 / (rep α s)^(H+1-2)) :=
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
    _ = _ := by rw [show H+1-2 = H-1 by omega, ← mul_div_assoc, mul_one]

private theorem choose_bound (n h : ℕ) : n.choose h ≤ (1+n)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    calc
      _ ≤ n.choose (h+1) * (h+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = n.choose h * (n-h) := Nat.choose_succ_right_eq n h
      _ ≤ (1+n)^h * (1+n) := Nat.mul_le_mul ih (by omega)
      _ = _ := (pow_succ _ _).symm

theorem trunc_bound (D : Family α) (s : ℕ) (hd : Steiner D s) (H : ℕ) (E : Finset α) :
    |truncSaving D H E| ≤ (H : ℝ) * (1+(E.card : ℝ))^H := by
  unfold truncSaving
  calc
    _ ≤ ∑ h ∈ Icc 2 H, |(-1 : ℝ)^h * (col D h E : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Icc 2 H, (1+(E.card : ℝ))^H := by
      refine sum_le_sum fun h hh => ?_
      obtain ⟨hl, hu⟩ := mem_Icc.mp hh
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hc := (col_le D s hd h hl E).trans (choose_bound E.card h)
      exact_mod_cast hc.trans (Nat.pow_le_pow_right (by omega) hu)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show (Icc 2 H).card ≤ H by rw [Nat.card_Icc]; omega)

end


end SteinerTime

#print axioms SteinerTime.saving_z
#print axioms SteinerTime.saving_bounds
#print axioms SteinerTime.trunc_L1
#print axioms SteinerTime.trunc_bound
