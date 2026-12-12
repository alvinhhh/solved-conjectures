import CubicBasic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

namespace BinomialRows.Cubic

open Finset

private theorem sum_four_eq {r a b c d : ℕ} {f g : ℕ → ℕ}
    (ha : a < r) (hb : b < r) (hc : c < r) (hd : d < r)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hrest : ∀ k, k ≠ a → k ≠ b → k ≠ c → k ≠ d → f k = g k)
    (hfour : f a + f b + f c + f d = g a + g b + g c + g d) :
    (∑ k ∈ range r, f k) = ∑ k ∈ range r, g k := by
  let t : Finset ℕ := {a, b, c, d}
  have ht : t ⊆ range r := by
    intro k hk
    simp only [t, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact mem_range.mpr ha
    · exact mem_range.mpr hb
    · exact mem_range.mpr hc
    · exact mem_range.mpr hd
  have htf : (∑ k ∈ t, f k) = ∑ k ∈ t, g k := by
    simpa [t, hab, hac, had, hbc, hbd, hcd, add_assoc] using hfour
  have hrem : (∑ k ∈ range r \ t, f k) = ∑ k ∈ range r \ t, g k := by
    apply sum_congr rfl
    intro k hk
    have hh : k ≠ a ∧ k ≠ b ∧ k ≠ c ∧ k ≠ d := by
      simpa [t] using (mem_sdiff.mp hk).2
    exact hrest k hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
  calc
    (∑ k ∈ range r, f k) = (∑ k ∈ range r \ t, f k) + ∑ k ∈ t, f k :=
      (sum_sdiff ht).symm
    _ = (∑ k ∈ range r \ t, g k) + ∑ k ∈ t, g k := by rw [hrem, htf]
    _ = ∑ k ∈ range r, g k := sum_sdiff ht

theorem perturb {r N : ℕ} {P : ℕ → ℕ} (hs : Spaced r N P)
    {i j e : ℕ} (he : 0 < e) (hij : i + e < j) (hj : j + e < r)
    (hgap : P (i + e) + P j = P i + P (j + e) + 2) :
    ∃ Q : ℕ → ℕ, Fits r N Q ∧ Moments r P Q ∧
      (∀ k, k < i → P k = Q k) ∧ P i < Q i := by
  have hi : i < r := by omega
  have hie : i + e < r := by omega
  have hjr : j < r := by omega
  have hab : i ≠ i + e := by omega
  have hac : i ≠ j := by omega
  have had : i ≠ j + e := by omega
  have hbc : i + e ≠ j := by omega
  have hbd : i + e ≠ j + e := by omega
  have hcd : j ≠ j + e := by omega
  let Q : ℕ → ℕ := fun k =>
    if k = i then P k + 1 else
    if k = i + e then P k - 1 else
    if k = j then P k - 1 else
    if k = j + e then P k + 1 else P k
  have hQa : Q i = P i + 1 := by simp only [Q, ↓reduceIte]
  have hQb : Q (i + e) = P (i + e) - 1 := by
    simp only [Q, Ne.symm hab, ↓reduceIte]
  have hQc : Q j = P j - 1 := by
    simp only [Q, Ne.symm hac, Ne.symm hbc, ↓reduceIte]
  have hQd : Q (j + e) = P (j + e) + 1 := by
    simp only [Q, Ne.symm had, Ne.symm hbd, Ne.symm hcd, ↓reduceIte]
  have hnear : ∀ k, Q k ≤ P k + 1 ∧ P k ≤ Q k + 1 := by
    intro k
    dsimp [Q]
    split_ifs <;> omega
  have hrest : ∀ k, k ≠ i → k ≠ i + e → k ≠ j → k ≠ j + e → P k = Q k := by
    intro k hki hkie hkj hkje
    simp [Q, hki, hkie, hkj, hkje]
  have hPb : 1 ≤ P (i + e) := (hs.1 _ hie).1
  have hPc : 1 ≤ P j := (hs.1 _ hjr).1
  have hQbAdd : Q (i + e) + 1 = P (i + e) := by omega
  have hQcAdd : Q j + 1 = P j := by omega
  have hfour : P i + P (i + e) + P j + P (j + e) =
      Q i + Q (i + e) + Q j + Q (j + e) := by
    rw [hQa, hQb, hQc, hQd]
    omega
  have hwfour : i * P i + (i + e) * P (i + e) + j * P j + (j + e) * P (j + e) =
      i * Q i + (i + e) * Q (i + e) + j * Q j + (j + e) * Q (j + e) := by
    rw [← hQbAdd, ← hQcAdd, hQa, hQd]
    ring
  have hsfour : P i ^ 2 + P (i + e) ^ 2 + P j ^ 2 + P (j + e) ^ 2 =
      Q i ^ 2 + Q (i + e) ^ 2 + Q j ^ 2 + Q (j + e) ^ 2 := by
    have hg : Q (i + e) + Q j = P i + P (j + e) := by omega
    rw [← hQbAdd, ← hQcAdd, hQa, hQd]
    nlinarith only [hg]
  refine ⟨Q, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro k hk
    have hp := (hs.1 k hk).2
    have hq := (hnear k).1
    omega
  · intro k hk
    have hp := hs.2 k hk
    have hq := (hnear k).1
    have hqn := (hnear (k + 1)).2
    omega
  · refine ⟨?_, ?_, ?_⟩
    · exact sum_four_eq hi hie hjr hj hab hac had hbc hbd hcd hrest hfour
    · apply sum_four_eq hi hie hjr hj hab hac had hbc hbd hcd
      · intro k hki hkie hkj hkje
        rw [hrest k hki hkie hkj hkje]
      · exact hwfour
    · apply sum_four_eq hi hie hjr hj hab hac had hbc hbd hcd
      · intro k hki hkie hkj hkje
        rw [hrest k hki hkie hkj hkje]
      · exact hsfour
  · intro k hk
    apply hrest k <;> omega
  · omega

end BinomialRows.Cubic
