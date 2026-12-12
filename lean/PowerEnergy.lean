import PowerBill

noncomputable section
namespace RationalPower.Balance

private theorem energy_self (p : ℕ) : energy p p = 0 := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have ha : pos ((p : ℝ) - p) = 0 := by simp only [sub_self, pos, max_self]
  have hb : pos ((p : ℝ) - 2 * p) = 0 :=
    max_eq_left (by linarith only [hp0])
  rw [energy, ha, hb]
  ring

theorem energy_bound {φ : ℝ} (hp : 1 < φ) (he : φ ^ 2 = φ + 1)
    {p v : ℕ} (hv : p ≤ v) :
    2 * energy p v ≤ (2 - φ) * ((v : ℝ) ^ 2 - (p : ℝ) ^ 2) := by
  have hφ := (golden_bounds hp he).2
  have hlam : (1 / 3 : ℝ) ≤ 2 - φ := by linarith only [hφ]
  have hlam0 : (0 : ℝ) ≤ 2 - φ := by linarith only [hlam]
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hv' : (p : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  by_cases hv2 : v ≤ 2 * p
  · have hv2' : (v : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hv2
    have hE : 2 * energy p v = ((v : ℝ) - p) ^ 2 := by
      rw [energy,
        show pos ((v : ℝ) - p) = (v : ℝ) - p from max_eq_right (sub_nonneg.mpr hv'),
        show pos ((v : ℝ) - 2 * p) = 0 from max_eq_left (by linarith only [hv2'])]
      ring
    have hdiff : 0 ≤ (v : ℝ) ^ 2 - (p : ℝ) ^ 2 := by nlinarith only [hv', hp0]
    have hs : ((v : ℝ) - p) ^ 2 ≤ ((v : ℝ) ^ 2 - (p : ℝ) ^ 2) / 3 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hv')
        (show (0 : ℝ) ≤ 2 * (p : ℝ) - (v : ℝ) by linarith only [hv2'])]
    rw [hE]
    calc
      ((v : ℝ) - p) ^ 2 ≤ ((v : ℝ) ^ 2 - (p : ℝ) ^ 2) / 3 := hs
      _ = (1 / 3 : ℝ) * ((v : ℝ) ^ 2 - (p : ℝ) ^ 2) := by ring
      _ ≤ (2 - φ) * ((v : ℝ) ^ 2 - (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hlam hdiff
  · have hv2' : 2 * (p : ℝ) ≤ (v : ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge hv2))
    have hE : energy p v = (p : ℝ) * (v : ℝ) - 3 / 2 * (p : ℝ) ^ 2 := by
      rw [energy,
        show pos ((v : ℝ) - p) = (v : ℝ) - p from max_eq_right (sub_nonneg.mpr hv'),
        show pos ((v : ℝ) - 2 * p) = (v : ℝ) - 2 * p from
          max_eq_right (by linarith only [hv2'])]
      ring
    have hkappa : (2 - φ) * (1 + φ) = 1 := by nlinarith only [he]
    have hid : (2 - φ) * ((v : ℝ) ^ 2 - (p : ℝ) ^ 2) - 2 * energy p v =
        (2 - φ) * ((v : ℝ) - (1 + φ) * (p : ℝ)) ^ 2 := by
      rw [hE]
      calc
        (2 - φ) * ((v : ℝ) ^ 2 - (p : ℝ) ^ 2) -
            2 * ((p : ℝ) * (v : ℝ) - 3 / 2 * (p : ℝ) ^ 2) =
            (2 - φ) * (v : ℝ) ^ 2 - 2 * (v : ℝ) * (p : ℝ) + (1 + φ) * (p : ℝ) ^ 2 := by ring
        _ = (2 - φ) * (v : ℝ) ^ 2 - 2 * ((2 - φ) * (1 + φ)) * (v : ℝ) * (p : ℝ) +
            ((2 - φ) * (1 + φ)) * (1 + φ) * (p : ℝ) ^ 2 := by rw [hkappa]; ring
        _ = (2 - φ) * ((v : ℝ) - (1 + φ) * (p : ℝ)) ^ 2 := by ring
    have hn : 0 ≤ (2 - φ) * ((v : ℝ) ^ 2 - (p : ℝ) ^ 2) - 2 * energy p v := by
      rw [hid]
      exact mul_nonneg hlam0 (sq_nonneg _)
    linarith only [hn]

def active (ps : List (ℕ × ℕ)) (j : ℕ) : ℝ := bill ps (fun _ _ => 1) j

private theorem weighted_active (ps : List (ℕ × ℕ)) (j : ℕ) :
    mid j * active ps j = bill ps (fun i _ => mid i) j := by
  unfold active
  induction ps with
  | nil => simp [bill]
  | cons z ps ih =>
    simp only [bill, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hz : z.1 ≤ j ∧ j < z.2
    · simp only [hz, and_self, ↓reduceIte]
      nlinarith only [ih]
    · simp only [hz, ↓reduceIte, zero_add]
      exact ih

private theorem isum_bill_cons (s X : ℕ) (z : ℕ × ℕ) (ps : List (ℕ × ℕ))
    (f : ℕ → ℕ → ℝ) :
    isum s X (bill (z :: ps) f) =
      isum s X (bill [z] f) + isum s X (bill ps f) := by
  simp only [isum, bill, List.map_cons, List.sum_cons, List.map_nil,
    List.sum_nil, add_zero, Finset.sum_add_distrib]

theorem weighted_charge {φ : ℝ} (hp : 1 < φ) (he : φ ^ 2 = φ + 1)
    (ps : List (ℕ × ℕ)) (N : ℕ) :
    isum 0 N (bill ps charge) ≤
      (2 - φ) * isum 0 N (fun j => mid j * active ps j) := by
  have hmain : isum 0 N (bill ps charge) ≤ (2 - φ) * isum 0 N (bill ps (fun j _ => mid j)) := by
    induction ps with
    | nil => simp [isum, bill]
    | cons z ps ih =>
      have hsingle : isum 0 N (bill [z] charge) ≤
          (2 - φ) * isum 0 N (bill [z] (fun j _ => mid j)) := by
        rcases z with ⟨p, v⟩
        rw [bill_single charge (Nat.zero_le p), bill_single (fun j _ => mid j) (Nat.zero_le p)]
        by_cases hv : p ≤ min v N
        · rw [sum_charge hv p, energy_self, sub_zero, sum_mid hv]
          have h := energy_bound hp he hv
          nlinarith only [h]
        · have hv' : min v N ≤ p := (lt_of_not_ge hv).le
          simp [isum, Finset.Ico_eq_empty_of_le hv']
      rw [isum_bill_cons 0 N z ps charge, isum_bill_cons 0 N z ps (fun j _ => mid j), mul_add]
      exact add_le_add hsingle ih
  have hw : isum 0 N (fun j => mid j * active ps j) = isum 0 N (bill ps (fun j _ => mid j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact weighted_active ps j
  rw [hw]
  exact hmain

end RationalPower.Balance
end
