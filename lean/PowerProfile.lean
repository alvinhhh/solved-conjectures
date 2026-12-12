import PowerActive

noncomputable section
namespace RationalPower.Balance

noncomputable def slope {α : Type*} [DecidableEq α] (w : ℕ → α) (n j : ℕ) : ℝ :=
  ((Fac w n (j + 1)).card : ℝ) - (Fac w n j).card

private theorem sum_slope {α : Type*} [DecidableEq α] (w : ℕ → α) (n : ℕ)
    {a b : ℕ} (hab : a ≤ b) :
    isum a b (slope w n) = ((Fac w n b).card : ℝ) - (Fac w n a).card := by
  induction b, hab using Nat.le_induction with
  | base => simp [isum]
  | succ b hab ih =>
    have hs : isum a (b + 1) (slope w n) = isum a b (slope w n) + slope w n b :=
      Finset.sum_Ico_succ_top hab _
    rw [hs, ih, slope]
    ring

private theorem sum_one {a b : ℕ} (hab : a ≤ b) :
    isum a b (fun _ => (1 : ℝ)) = (b : ℝ) - a := by
  simp [isum, Nat.cast_sub hab]

private theorem sum_payment {α : Type*} [DecidableEq α] (w : ℕ → α) (n : ℕ)
    {a b : ℕ} (hab : a ≤ b) :
    isum a b (fun j => 1 + slope w n j) =
      (b : ℝ) - a + ((Fac w n b).card : ℝ) - (Fac w n a).card := by
  have hs : isum a b (fun j => 1 + slope w n j) =
      isum a b (fun _ => (1 : ℝ)) + isum a b (slope w n) := by
    simp only [isum, Finset.sum_add_distrib]
  rw [hs, sum_one hab, sum_slope w n hab]
  ring

theorem profile {α : Type*} [DecidableEq α] (w : ℕ → α) (n H A D : ℕ)
    (ps : List (ℕ × ℕ)) (hH : H ≤ n) (hN : A + D = n + 1)
    (hD : D = (Fac w n H).card)
    (hb : ∀ j ∈ Finset.Ico 0 H, 1 ≤ slope w n j)
    (hk : ∀ j ∈ Finset.Ico 0 (n + 1), active ps j ≤ 1 + slope w n j)
    (hzero : ∀ i ∈ Finset.Ico H (n + 1), slope w n i < 0 →
      ∀ j ∈ Finset.Ico i (n + 1), active ps j = 0) :
    H ≤ A ∧ H ≤ D ∧ isum 0 H (fun j => slope w n j - 1) ≤ (D : ℝ) - H ∧
      ∀ j ∈ Finset.Icc H (n + 1), isum j (n + 1) (active ps) ≤ ((A - j : ℕ) : ℝ) := by
  have hDmax : D ≤ n + 1 - H := by
    rw [hD]
    exact (Finset.card_image_le (s := Finset.range (n + 1 - H))
      (f := fun i => block w i H)).trans_eq (Finset.card_range _)
  have hHA : H ≤ A := by omega
  have hC0 : (0 : ℝ) ≤ ((Fac w n 0).card : ℝ) := Nat.cast_nonneg _
  have hprefix : (H : ℝ) ≤ isum 0 H (slope w n) := by
    calc
      (H : ℝ) = isum 0 H (fun _ => (1 : ℝ)) := by simp [isum]
      _ ≤ isum 0 H (slope w n) := by apply Finset.sum_le_sum; exact hb
  rw [sum_slope w n (Nat.zero_le H), ← hD] at hprefix
  have hHD' : (H : ℝ) ≤ (D : ℝ) := by linarith only [hprefix, hC0]
  have hHD : H ≤ D := by exact_mod_cast hHD'
  refine ⟨hHA, hHD, ?_, ?_⟩
  · have hs : isum 0 H (fun j => slope w n j - 1) =
        isum 0 H (slope w n) - isum 0 H (fun _ => (1 : ℝ)) := by
      simp only [isum, Finset.sum_sub_distrib]
    rw [hs, sum_slope w n (Nat.zero_le H), sum_one (Nat.zero_le H), ← hD]
    norm_num
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    by_cases hneg : ∃ i, H ≤ i ∧ i < j ∧ slope w n i < 0
    · obtain ⟨i, hHi, hij, hi⟩ := hneg
      have ht : isum j (n + 1) (active ps) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk'
        have hk'' := Finset.mem_Ico.mp hk'
        exact hzero i (Finset.mem_Ico.mpr ⟨hHi, by omega⟩) hi k
          (Finset.mem_Ico.mpr ⟨by omega, hk''.2⟩)
      rw [ht]
      exact Nat.cast_nonneg _
    · have hs : 0 ≤ isum H j (slope w n) := by
        apply Finset.sum_nonneg
        intro i hi
        have hi' := Finset.mem_Ico.mp hi
        apply le_of_not_gt
        intro hni
        exact hneg ⟨i, hi'.1, hi'.2, hni⟩
      rw [sum_slope w n hj'.1, ← hD] at hs
      have hCj : (D : ℝ) ≤ ((Fac w n j).card : ℝ) := by linarith only [hs]
      have ht : isum j (n + 1) (active ps) ≤
          isum j (n + 1) (fun i => 1 + slope w n i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_Ico.mp hi
        exact hk i (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hi'.2⟩)
      rw [sum_payment w n hj'.2] at ht
      have hend : (Fac w n (n + 1)).card = 0 := by simp [Fac]
      rw [hend] at ht
      have hN' : (A : ℝ) + (D : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hN
      have htail : isum j (n + 1) (active ps) ≤ (A : ℝ) - j := by
        rw [Nat.cast_add, Nat.cast_one] at ht
        norm_num at ht
        linarith only [ht, hCj, hN']
      have hsub : (A : ℝ) - j ≤ ((A - j : ℕ) : ℝ) := by
        by_cases hjA : j ≤ A
        · rw [Nat.cast_sub hjA]
        · have hAj : A ≤ j := (lt_of_not_ge hjA).le
          rw [Nat.sub_eq_zero_of_le hAj, Nat.cast_zero]
          have hAj' : (A : ℝ) ≤ (j : ℝ) := by exact_mod_cast hAj
          linarith only [hAj']
      exact htail.trans hsub

end RationalPower.Balance
end
