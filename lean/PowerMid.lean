import PowerPotential
import Mathlib.Algebra.BigOperators.Intervals

noncomputable section
namespace RationalPower.Balance

private theorem isum_succ {a b : ℕ} (h : a ≤ b) (g : ℕ → ℝ) :
    isum a (b + 1) g = isum a b g + g b :=
  Finset.sum_Ico_succ_top h g

private theorem isum_diff {a b : ℕ} (h : a ≤ b) (F : ℕ → ℝ) :
    isum a b (fun j => F (j + 1) - F j) = F b - F a := by
  induction b, h using Nat.le_induction with
  | base => simp [isum]
  | succ b hab ih =>
    rw [isum_succ hab, ih]
    ring

private theorem charge_step (j p : ℕ) :
    charge j p = energy p (j + 1) - energy p j := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  by_cases hjp : j < p
  · have h : (j : ℝ) + 1 ≤ (p : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hjp)
    simp only [charge, energy, mid, pos, Nat.cast_add, Nat.cast_one]
    rw [max_eq_left (show (j : ℝ) + 1 / 2 - p ≤ 0 by linarith only [h]),
      min_eq_right hp0,
      max_eq_left (show (j : ℝ) + 1 - p ≤ 0 by linarith only [h]),
      max_eq_left (show (j : ℝ) + 1 - 2 * p ≤ 0 by linarith only [h, hp0]),
      max_eq_left (show (j : ℝ) - p ≤ 0 by linarith only [h]),
      max_eq_left (show (j : ℝ) - 2 * p ≤ 0 by linarith only [h, hp0])]
    ring
  · have hpj : (p : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_of_not_gt hjp)
    by_cases hj2p : j < 2 * p
    · have h : (j : ℝ) + 1 ≤ 2 * (p : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hj2p)
      simp only [charge, energy, mid, pos, Nat.cast_add, Nat.cast_one]
      rw [max_eq_right (show (0 : ℝ) ≤ (j : ℝ) + 1 / 2 - p by linarith only [hpj]),
        min_eq_right (show (j : ℝ) + 1 / 2 - p ≤ p by linarith only [h]),
        max_eq_right (show (0 : ℝ) ≤ (j : ℝ) + 1 - p by linarith only [hpj]),
        max_eq_left (show (j : ℝ) + 1 - 2 * p ≤ 0 by linarith only [h]),
        max_eq_right (show (0 : ℝ) ≤ (j : ℝ) - p by linarith only [hpj]),
        max_eq_left (show (j : ℝ) - 2 * p ≤ 0 by linarith only [h])]
      ring
    · have h : 2 * (p : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_of_not_gt hj2p)
      simp only [charge, energy, mid, pos, Nat.cast_add, Nat.cast_one]
      rw [max_eq_right (show (0 : ℝ) ≤ (j : ℝ) + 1 / 2 - p by linarith only [hpj]),
        min_eq_left (show (p : ℝ) ≤ (j : ℝ) + 1 / 2 - p by linarith only [h]),
        max_eq_right (show (0 : ℝ) ≤ (j : ℝ) + 1 - p by linarith only [hpj]),
        max_eq_right (show (0 : ℝ) ≤ (j : ℝ) + 1 - 2 * p by linarith only [h]),
        max_eq_right (show (0 : ℝ) ≤ (j : ℝ) - p by linarith only [hpj]),
        max_eq_right (show (0 : ℝ) ≤ (j : ℝ) - 2 * p by linarith only [h])]
      ring

theorem sum_charge {a b : ℕ} (h : a ≤ b) (p : ℕ) :
    isum a b (fun j => charge j p) = energy p b - energy p a := by
  calc
    isum a b (fun j => charge j p) =
        isum a b (fun j => energy p (j + 1) - energy p j) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact charge_step j p
    _ = energy p b - energy p a := isum_diff h (energy p)

theorem sum_mid {a b : ℕ} (h : a ≤ b) :
    isum a b mid = ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) / 2 := by
  calc
    isum a b mid = isum a b (fun j => (((j + 1 : ℕ) : ℝ) ^ 2) / 2 - (j : ℝ) ^ 2 / 2) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [mid, Nat.cast_add, Nat.cast_one]
      ring
    _ = (b : ℝ) ^ 2 / 2 - (a : ℝ) ^ 2 / 2 :=
      isum_diff h (fun j => (j : ℝ) ^ 2 / 2)
    _ = ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) / 2 := by ring

theorem isum_split {a v b : ℕ} (ha : a ≤ v) (hb : v ≤ b) (g : ℕ → ℝ) :
    isum a b g = isum a v g + isum v b g :=
  (Finset.sum_Ico_consecutive g ha hb).symm

theorem prefix_max {a b v : ℕ} (g : ℕ → ℝ) (ha : a ≤ v) (hb : v ≤ b)
    (hm : ∀ i ∈ Finset.Ico a b, ∀ j ∈ Finset.Ico a b, i ≤ j → g i ≤ g j) :
    isum a v g ≤ max 0 (isum a b g) := by
  by_cases hvb : v < b
  · have hv : v ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨ha, hvb⟩
    by_cases hgv : g v ≤ 0
    · have hs : isum a v g ≤ 0 := by
        apply Finset.sum_nonpos
        intro j hj
        have hj' := Finset.mem_Ico.mp hj
        have hjb : j ∈ Finset.Ico a b :=
          Finset.mem_Ico.mpr ⟨hj'.1, hj'.2.trans_le hb⟩
        exact (hm j hjb v hv hj'.2.le).trans hgv
      exact hs.trans (le_max_left _ _)
    · have hgv0 : 0 ≤ g v := (lt_of_not_ge hgv).le
      have hs : 0 ≤ isum v b g := by
        apply Finset.sum_nonneg
        intro j hj
        have hj' := Finset.mem_Ico.mp hj
        have hjb : j ∈ Finset.Ico a b :=
          Finset.mem_Ico.mpr ⟨ha.trans hj'.1, hj'.2⟩
        exact hgv0.trans (hm v hv j hjb hj'.1)
      calc
        isum a v g ≤ isum a v g + isum v b g := le_add_of_nonneg_right hs
        _ = isum a b g := (isum_split ha hb g).symm
        _ ≤ max 0 (isum a b g) := le_max_right _ _
  · have he : v = b := le_antisymm hb (le_of_not_gt hvb)
    subst v
    exact le_max_right _ _

end RationalPower.Balance
end
