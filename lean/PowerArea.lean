import PowerMid
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace RationalPower.Balance

private lemma prefix_area {H D : ℕ} (k b : ℕ → ℝ)
    (hk : ∀ j ∈ Finset.Ico 0 H, k j ≤ 1 + b j)
    (hb : ∀ j ∈ Finset.Ico 0 H, 1 ≤ b j)
    (hex : isum 0 H (fun j => b j - 1) ≤ (D : ℝ) - H) :
    isum 0 H (fun j => mid j * k j) ≤ (H : ℝ) * D := by
  have hstep : isum 0 H (fun j => mid j * k j) ≤
      isum 0 H (fun j => 2 * mid j + (H : ℝ) * (b j - 1)) := by
    apply Finset.sum_le_sum
    intro j hj
    have hmid : mid j ≤ (H : ℝ) := by
      have hj' : (j : ℝ) + 1 ≤ (H : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_Ico.mp hj).2
      unfold mid
      linarith only [hj']
    have h₁ := mul_le_mul_of_nonneg_left (hk j hj) (show 0 ≤ mid j by unfold mid; positivity)
    have h₂ := mul_le_mul_of_nonneg_right hmid (sub_nonneg.mpr (hb j hj))
    linarith only [h₁, h₂]
  have hsum := sum_mid (Nat.zero_le H)
  rw [Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hsum
  have he := mul_le_mul_of_nonneg_left hex (Nat.cast_nonneg H : (0 : ℝ) ≤ H)
  refine hstep.trans ?_
  unfold isum at he hsum ⊢
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
  linarith only [he]

private lemma trapezoid (A j : ℕ) :
    (((A - j : ℕ) : ℝ) + ((A - (j + 1) : ℕ) : ℝ)) / 2 =
      ((A - j : ℕ) : ℝ) ^ 2 / 2 - ((A - (j + 1) : ℕ) : ℝ) ^ 2 / 2 := by
  by_cases h : j < A
  · rw [show A - j = A - (j + 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
    ring
  · rw [show A - j = 0 by omega, show A - (j + 1) = 0 by omega]
    simp

private lemma telescope_area {a b : ℕ} (hab : a ≤ b) (g P : ℕ → ℝ)
    (hg : ∀ j ∈ Finset.Ico a b, g j ≤ P j - P (j + 1)) :
    isum a b g ≤ P a - P b := by
  induction b, hab using Nat.le_induction with
  | base => simp [isum]
  | succ b hab ih =>
    have hprev := ih fun j hj => by
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj
      exact hg j (Finset.mem_Ico.mpr ⟨hl, by omega⟩)
    have hlast := hg b (Finset.mem_Ico.mpr ⟨hab, Nat.lt_succ_self b⟩)
    rw [show isum a (b + 1) g = isum a b g + g b from Finset.sum_Ico_succ_top hab g]
    linarith only [hprev, hlast]

private lemma tail_area {H N A : ℕ} (hh : H ≤ A) (ha : A ≤ N) (k : ℕ → ℝ)
    (ht : ∀ j ∈ Finset.Icc H N, isum j N k ≤ ((A - j : ℕ) : ℝ)) :
    isum H N (fun j => mid j * k j) ≤
      (H : ℝ) * ((A : ℝ) - H) + ((A : ℝ) - H) ^ 2 / 2 := by
  let P (j : ℕ) := (j : ℝ) * isum j N k + ((A - j : ℕ) : ℝ) ^ 2 / 2
  have hn := hh.trans ha
  have h : isum H N (fun j => mid j * k j) ≤ P H - P N := by
    apply telescope_area hn
    intro j hj
    obtain ⟨hjH, hjN⟩ := Finset.mem_Ico.mp hj
    have h₁ := ht j (Finset.mem_Icc.mpr ⟨hjH, hjN.le⟩)
    have h₂ := ht (j + 1) (Finset.mem_Icc.mpr ⟨by omega, hjN⟩)
    have hs : isum j N k = k j + isum (j + 1) N k := by
      rw [isum_split (Nat.le_succ j) hjN]
      simp [isum, Nat.Ico_succ_singleton]
    unfold P mid
    rw [hs] at h₁ ⊢
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [h₁, h₂, trapezoid A j]
  have hN : P N = 0 := by simp [P, isum, Nat.sub_eq_zero_of_le ha]
  rw [hN, sub_zero] at h
  have htH := ht H (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
  unfold P at h
  rw [Nat.cast_sub hh] at h htH
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left htH (Nat.cast_nonneg H)) _)

theorem area {H N A D : ℕ} (hh : H ≤ A) (hN : A + D = N) (k b : ℕ → ℝ)
    (hk : ∀ j ∈ Finset.Ico 0 H, k j ≤ 1 + b j) (hb : ∀ j ∈ Finset.Ico 0 H, 1 ≤ b j)
    (hex : isum 0 H (fun j => b j - 1) ≤ (D : ℝ) - H)
    (ht : ∀ j ∈ Finset.Icc H N, isum j N k ≤ ((A - j : ℕ) : ℝ)) :
    isum 0 N (fun j => mid j * k j) ≤
      (H : ℝ) * ((N : ℝ) - H) + ((A : ℝ) - H) ^ 2 / 2 := by
  subst N
  have ha : A ≤ A + D := by omega
  rw [isum_split (Nat.zero_le H) (hh.trans ha), Nat.cast_add]
  linarith only [prefix_area k b hk hb hex, tail_area hh ha k ht]

end RationalPower.Balance
