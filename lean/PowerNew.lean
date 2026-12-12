import PowerMid
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace RationalPower.Balance

private lemma lower_sum {a b : ℕ} (hab : a ≤ b) {δ : ℕ → ℝ} {q : ℝ}
    (hd : ∀ j ∈ Finset.Ico a b, q * mid j ≤ δ j) :
    q * (((b : ℝ) ^ 2 - (a : ℝ) ^ 2) / 2) ≤ isum a b δ := by
  rw [← sum_mid hab]
  unfold isum
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hd

private lemma short_reserve {φ : ℝ} (hp : 1 < φ) (he : φ ^ 2 = φ + 1)
    {s y : ℕ} (hy : 5 * y ≤ s) :
    13 / 500 * (s : ℝ) ^ 2 ≤ R φ s y := by
  have hu := (golden_bounds hp he).2
  have hd : 1 / 10 ≤ d φ := by unfold d; linarith only [hu]
  have hk : kappa φ ≤ 3 := by unfold kappa; linarith only [hu]
  have hy' : 5 * (y : ℝ) ≤ s := by exact_mod_cast hy
  have hdiff : 2 / 5 * (s : ℝ) ≤ (s : ℝ) - kappa φ * y := by
    linarith only [hy', mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg y : (0 : ℝ) ≤ y)]
  have hd' : 0 ≤ d φ := by linarith only [hd]
  calc
    _ ≤ 1 / 10 * (s : ℝ) * (2 / 5 * (s : ℝ)) := by linarith only [sq_nonneg (s : ℝ)]
    _ ≤ L φ s y :=
      mul_le_mul (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg s)) hdiff
        (by positivity) (mul_nonneg hd' (Nat.cast_nonneg s))
    _ ≤ R φ s y := le_max_right _ _

private lemma long_gap {s X : ℕ} (hs : 2 ≤ s) (hx : 6 * s < 5 * X) (δ : ℕ → ℝ)
    (h0 : ∀ j ∈ Finset.Ico s X, 13 / 250 * mid j ≤ δ j)
    (h1 : ∀ j ∈ Finset.Ico s X, 5 * mid j ≤ 6 * (s : ℝ) → 43 / 250 * mid j ≤ δ j)
    (h2 : ∀ j ∈ Finset.Ico s X, 10 * mid j ≤ 13 * (s : ℝ) → 14 / 125 * mid j ≤ δ j) :
    13 / 500 * (X : ℝ) ^ 2 ≤ isum s X δ := by
  let I := (12 * s + 5) / 10
  have hsi : s ≤ I := by unfold I; omega
  have hix : I ≤ X := by unfold I; omega
  have hnear : ∀ j ∈ Finset.Ico s I, 43 / 250 * mid j ≤ δ j := by
    intro j hj
    obtain ⟨hjs, hji⟩ := Finset.mem_Ico.mp hj
    apply h1 j (Finset.mem_Ico.mpr ⟨hjs, hji.trans_le hix⟩)
    have hn : 10 * j + 5 ≤ 12 * s := by unfold I at hji; omega
    have hn' : 10 * (j : ℝ) + 5 ≤ 12 * (s : ℝ) := by exact_mod_cast hn
    unfold mid
    linarith only [hn']
  have htail (a : ℕ) (ha : s ≤ a) (hb : a ≤ X) :
      13 / 250 * (((X : ℝ) ^ 2 - (a : ℝ) ^ 2) / 2) ≤ isum a X δ := by
    apply lower_sum hb
    intro j hj
    obtain ⟨hja, hjX⟩ := Finset.mem_Ico.mp hj
    exact h0 j (Finset.mem_Ico.mpr ⟨ha.trans hja, hjX⟩)
  by_cases hi : 6 * s ≤ 5 * I
  · have h : 6 * (s : ℝ) ≤ 5 * (I : ℝ) := by exact_mod_cast hi
    have hsq := mul_self_le_mul_self (by positivity) h
    rw [isum_split hsi hix]
    linarith only [lower_sum hsi hnear, htail I hsi hix, hsq, sq_nonneg (s : ℝ)]
  · have hiX : I < X := by omega
    have hn : 10 * I + 5 ≤ 13 * s := by
      by_cases htwo : s = 2
      · subst s
        unfold I
        decide
      · omega
    have hn' : 10 * (I : ℝ) + 5 ≤ 13 * (s : ℝ) := by exact_mod_cast hn
    have hmid : 10 * mid I ≤ 13 * (s : ℝ) := by unfold mid; linarith only [hn']
    have hextra := h2 I (Finset.mem_Ico.mpr ⟨hsi, hiX⟩) hmid
    unfold mid at hextra
    have hround : 12 * s ≤ 10 * I + 5 := by unfold I; omega
    have h : 12 * (s : ℝ) ≤ 10 * (I : ℝ) + 5 := by exact_mod_cast hround
    have hsq := mul_self_le_mul_self (by positivity) h
    have hsi' : s ≤ I + 1 := by omega
    have ht := htail (I + 1) hsi' hiX
    rw [Nat.cast_add, Nat.cast_one] at ht
    rw [isum_split hsi' hiX, show isum s (I + 1) δ = isum s I δ + δ I from
      Finset.sum_Ico_succ_top hsi δ]
    linarith only [lower_sum hsi hnear, ht, hextra, hsq, sq_nonneg (s : ℝ)]

theorem new_transfer {φ : ℝ} (hp : 1 < φ) (he : φ ^ 2 = φ + 1) {s X y : ℕ}
    (hs : s = 0 ∨ 2 ≤ s) (hxy : s + y ≤ X) (δ : ℕ → ℝ)
    (h0 : ∀ j ∈ Finset.Ico s X, 13 / 250 * mid j ≤ δ j)
    (h1 : ∀ j ∈ Finset.Ico s X, 5 * mid j ≤ 6 * (s : ℝ) → 43 / 250 * mid j ≤ δ j)
    (h2 : ∀ j ∈ Finset.Ico s X, 10 * mid j ≤ 13 * (s : ℝ) → 14 / 125 * mid j ≤ δ j) :
    13 / 500 * (X : ℝ) ^ 2 ≤ R φ s y + isum s X δ := by
  have hr : 0 ≤ R φ s y := le_max_left _ _
  have hbase := lower_sum (show s ≤ X by omega) h0
  rcases hs with hs | hs
  · subst s
    apply le_trans _ (le_add_of_nonneg_left hr)
    rw [Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hbase
    exact le_trans (le_of_eq (by ring)) hbase
  by_cases hx : 5 * X ≤ 6 * s
  · have h := short_reserve hp he (show 5 * y ≤ s by omega)
    linarith only [hbase, h]
  · exact (long_gap hs (lt_of_not_ge hx) δ h0 h1 h2).trans (le_add_of_nonneg_left hr)

end RationalPower.Balance
